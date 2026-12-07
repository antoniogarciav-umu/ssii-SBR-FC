/*
 * SBR-FC: Sistema Basado en Reglas con Factores de Certeza
 * Motor de inferencia con ENCADENAMIENTO HACIA ATRAS
 * (Practica 2, Sistemas Inteligentes, curso 2026/2027)
 *
 * Uso:    SBR-FC <fichero_BC> <fichero_BH>
 * Salida: fichero "Salida_<BC>_<BH>.txt" con la BC, la BH, el objetivo
 *         y el log del proceso de inferencia.
 *
 * Formato BC:                           Formato BH:
 *   <NumReglas>                           <NumHechos>
 *   R1: Si A y B Entonces C, FC=0.9       A, FC=0.5
 *   R2: Si C o D Entonces E, FC=-0.4      ...
 *   ...                                   Objetivo
 *                                         E
 *
 * Antecedentes: literales unidos por "y" (conjuncion) y/o "o" (disyuncion).
 * Tambien se aceptan AND / OR / && / ||. La conjuncion tiene mas prioridad
 * que la disyuncion.
 *
 * Calculo de FCs (Teoria de la Certidumbre, transparencias 20-21 de P2.1):
 *   CASO 1 (antecedentes): conjuncion -> min ; disyuncion -> max
 *   CASO 2 (misma hipotesis por varias reglas): acumulacion incremental
 *   CASO 3 (encadenamiento): FC(h,e) = FC(regla) * max{0, FC(e)}
 *
 * Un hecho sin FC en la BH y sin reglas que lo concluyan se considera
 * desconocido: FC = 0 (no aporta creencia ni incredulidad).
 */

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;


/* ======================================================================
 *  ESTRUCTURAS Y DATOS GLOBALES
 * ====================================================================== */

struct Regla {
    string id;                       // "R1", "R2", ...
    vector<vector<string>> ant;      // disyuncion de conjunciones de literales
    string textoAnt;                 // antecedente tal y como se escribio
    string cons;                     // consecuente (un literal)
    double fc;                       // FC de la regla
};

static vector<Regla> BC;             // Base de Conocimiento
static map<string, double> BH;       // Base de Hechos (iniciales + inferidos)
static set<string> enProceso;        // metas que se estan verificando (ciclos)
static string objetivo;              // hecho objetivo leido de la BH
static ofstream out;                 // fichero de salida (log)


/* ======================================================================
 *  UTILIDADES
 * ====================================================================== */

// Quita espacios (y el BOM de UTF-8) al principio y al final.
static string trim(const string& s) {
    size_t a = s.find_first_not_of(" \t\r\n\xEF\xBB\xBF");
    if (a == string::npos)
        return "";

    size_t b = s.find_last_not_of(" \t\r\n");
    return s.substr(a, b - a + 1);
}

// Pasa un texto a minusculas (para las palabras reservadas).
static string minus_(string s) {
    for (auto& c : s)
        c = (char)tolower((unsigned char)c);
    return s;
}

// Numero con hasta 4 decimales, sin ceros sobrantes (0.6600 -> 0.66).
static string fmt(double v) {
    ostringstream o;
    o.setf(ios::fixed);
    o.precision(4);
    o << v;

    string s = o.str();
    while (s.back() == '0')
        s.pop_back();
    if (s.back() == '.')
        s.pop_back();
    if (s == "-0")
        s = "0";
    return s;
}

// Nombre del fichero sin carpeta ni extension (para el nombre de la salida).
static string nombreBase(const string& ruta) {
    size_t p = ruta.find_last_of("/\\");
    string n = (p == string::npos) ? ruta : ruta.substr(p + 1);

    size_t d = n.find_last_of('.');
    if (d != string::npos && d > 0)
        n = n.substr(0, d);
    return n;
}

// Sangrado del log segun la profundidad de la recursion.
static string indent(int prof) {
    return string(prof * 4, ' ');
}

// Normaliza una linea de la BC o de la BH para aceptar pequenas variaciones
// de formato: tabuladores como espacios y espacios alrededor de '='
// ("FC = 0.5" -> "FC=0.5").
static string normalizar(const string& s) {
    string r;
    for (size_t i = 0; i < s.size(); i++) {
        char c = (s[i] == '\t') ? ' ' : s[i];
        if (c == '=') {
            while (!r.empty() && r.back() == ' ')
                r.pop_back();
            r += '=';
            while (i + 1 < s.size() && (s[i + 1] == ' ' || s[i + 1] == '\t'))
                i++;
        } else {
            r += c;
        }
    }
    return r;
}

// Lee "FC=numero" al final de un texto. Devuelve false si no esta
// o si el valor no esta en [-1, 1]. En pos deja donde empieza "FC=".
static bool leerFC(const string& txt, double& fc, size_t& pos) {
    string l = minus_(txt);
    pos = l.rfind("fc=");
    if (pos == string::npos)
        return false;

    try {
        string num = trim(txt.substr(pos + 3));
        replace(num.begin(), num.end(), ',', '.');   // admite coma decimal (0,5)
        fc = stod(num);
    } catch (...) {
        return false;
    }
    return fc >= -1.0 && fc <= 1.0;
}

// Primera linea no vacia del fichero, interpretada como numero.
// Devuelve -1 si no hay ninguna.
static int leerNumero(ifstream& f) {
    string linea;
    while (getline(f, linea)) {
        linea = trim(linea);
        if (!linea.empty())
            return atoi(linea.c_str());
    }
    return -1;
}

// Quita comas y espacios sobrantes al final de un nombre.
static void quitarComaFinal(string& s) {
    while (!s.empty() && (s.back() == ',' || s.back() == ' '))
        s.pop_back();
}


/* ======================================================================
 *  LECTURA DE LA BASE DE CONOCIMIENTO
 * ====================================================================== */

// Divide el antecedente en una disyuncion (OR) de conjunciones (AND).
// Un literal puede tener varias palabras.
static vector<vector<string>> parseAntecedente(const string& txt) {
    vector<vector<string>> res(1);
    istringstream is(txt);
    string tok, actual;

    auto cerrarLiteral = [&]() {
        if (!actual.empty())
            res.back().push_back(actual);
        actual.clear();
    };

    while (is >> tok) {
        string l = minus_(tok);

        if (l == "y" || l == "and" || l == "&&" || l == "&") {
            cerrarLiteral();
        } else if (l == "o" || l == "or" || l == "||" || l == "|") {
            cerrarLiteral();
            res.emplace_back();          // empieza una nueva conjuncion
        } else {
            actual += (actual.empty() ? "" : " ") + tok;
        }
    }
    cerrarLiteral();

    return res;
}

static bool leerBC(const string& fichero) {
    ifstream f(fichero);
    if (!f) {
        cerr << "Error: no se puede abrir la BC '" << fichero << "'\n";
        return false;
    }

    int n = leerNumero(f);
    if (n < 0) {
        cerr << "Error: BC sin numero de reglas\n";
        return false;
    }

    string linea;
    while ((int)BC.size() < n && getline(f, linea)) {
        linea = trim(linea);
        if (linea.empty())
            continue;

        // Ri: Si <antecedente> Entonces <consecuente>, FC=<n>
        linea = normalizar(linea);
        size_t dp = linea.find(':');
        if (dp != string::npos)
            linea.insert(dp + 1, " ");                 // admite "R1:Si ..." sin espacio
        string l  = minus_(linea);
        size_t si = l.find(" si ", dp == string::npos ? 0 : dp);
        size_t en = l.find(" entonces ");

        if (dp == string::npos || si == string::npos || en == string::npos) {
            cerr << "Error de formato en regla: " << linea << "\n";
            return false;
        }

        Regla r;
        r.id       = trim(linea.substr(0, dp));
        r.textoAnt = trim(linea.substr(si + 4, en - (si + 4)));

        string resto = linea.substr(en + 10);
        size_t pos;
        if (!leerFC(resto, r.fc, pos)) {
            cerr << "Error: FC invalido en regla " << r.id << "\n";
            return false;
        }

        r.cons = trim(resto.substr(0, pos));
        quitarComaFinal(r.cons);
        r.ant = parseAntecedente(r.textoAnt);

        BC.push_back(r);
    }

    if ((int)BC.size() != n) {
        cerr << "Error: la BC declara " << n << " reglas y contiene " << BC.size() << "\n";
        return false;
    }
    return true;
}


/* ======================================================================
 *  LECTURA DE LA BASE DE HECHOS
 * ====================================================================== */

static bool leerBH(const string& fichero) {
    ifstream f(fichero);
    if (!f) {
        cerr << "Error: no se puede abrir la BH '" << fichero << "'\n";
        return false;
    }

    int n = leerNumero(f);
    if (n < 0) {
        cerr << "Error: BH sin numero de hechos\n";
        return false;
    }

    // Hechos: "hecho, FC=n"
    string linea;
    int leidos = 0;
    while (leidos < n && getline(f, linea)) {
        linea = normalizar(trim(linea));
        if (linea.empty())
            continue;

        double fc;
        size_t pos;
        if (!leerFC(linea, fc, pos)) {
            cerr << "Error de formato en hecho: " << linea << "\n";
            return false;
        }

        string h = trim(linea.substr(0, pos));
        quitarComaFinal(h);
        BH[h] = fc;
        leidos++;
    }

    if (leidos != n) {
        cerr << "Error: la BH declara " << n << " hechos y contiene " << leidos << "\n";
        return false;
    }

    // Palabra reservada "Objetivo"
    while (getline(f, linea)) {
        linea = trim(linea);
        if (linea.empty())
            continue;
        if (minus_(linea) != "objetivo") {
            cerr << "Error: se esperaba 'Objetivo'\n";
            return false;
        }
        break;
    }

    // Hecho objetivo
    while (getline(f, linea)) {
        linea = trim(linea);
        if (!linea.empty()) {
            objetivo = linea;
            break;
        }
    }

    if (objetivo.empty()) {
        cerr << "Error: BH sin objetivo\n";
        return false;
    }
    return true;
}


/* ======================================================================
 *  COMBINACION DE FCs
 * ====================================================================== */

// CASO 2: acumulacion incremental de dos FCs sobre la misma hipotesis.
static double caso2(double a, double b) {
    if (a >= 0 && b >= 0)
        return a + b * (1 - a);
    if (a <= 0 && b <= 0)
        return a + b * (1 + a);

    // distinto signo
    double den = 1 - min(fabs(a), fabs(b));
    return den == 0 ? 0 : (a + b) / den;
}


/* ======================================================================
 *  MOTOR DE INFERENCIA (encadenamiento hacia atras)
 * ====================================================================== */

static double verificar(const string& meta, int prof);

// CASO 1: FC del antecedente de una regla. Cada literal se verifica
// como una nueva meta; min dentro de cada conjuncion y max entre ellas.
static double evaluarAntecedente(const Regla* r, int prof) {
    string ind = indent(prof);
    vector<double> fcConj;

    for (const auto& conj : r->ant) {
        vector<double> fl;
        string lista;

        for (const auto& lit : conj) {
            double v = verificar(lit, prof + 1);
            fl.push_back(v);
            lista += (lista.empty() ? "" : ", ") + string("FC(") + lit + ")=" + fmt(v);
        }

        double m = *min_element(fl.begin(), fl.end());
        if (conj.size() > 1)
            out << ind << "  Caso 1 (conjuncion, min): " << lista << " -> " << fmt(m) << "\n";
        fcConj.push_back(m);
    }

    double fcAnt = *max_element(fcConj.begin(), fcConj.end());
    if (fcConj.size() > 1) {
        string l;
        for (double v : fcConj)
            l += (l.empty() ? "" : ", ") + fmt(v);
        out << ind << "  Caso 1 (disyuncion, max): " << l << " -> " << fmt(fcAnt) << "\n";
    }

    return fcAnt;
}

// VERIFICAR(meta): devuelve el FC de la meta.
static double verificar(const string& meta, int prof) {
    string ind = indent(prof);

    // 1) La meta ya esta en la BH (dato de entrada o inferido antes)
    auto it = BH.find(meta);
    if (it != BH.end()) {
        out << ind << "Hecho en BH: " << meta << ", FC=" << fmt(it->second) << "\n";
        return it->second;
    }

    // 2) Conjunto conflicto: reglas cuyo consecuente es la meta
    vector<const Regla*> CC;
    for (const auto& r : BC)
        if (r.cons == meta)
            CC.push_back(&r);

    if (CC.empty()) {
        out << ind << "Hecho desconocido: " << meta << " (sin FC en BH ni reglas) -> FC=0\n";
        return 0.0;
    }

    if (enProceso.count(meta)) {
        out << ind << "Ciclo detectado en " << meta << " -> FC=0\n";
        return 0.0;
    }
    enProceso.insert(meta);
    out << ind << "Meta: " << meta << "\n";

    // 3) Se aplican TODAS las reglas del CC y se acumulan sus aportaciones
    bool hayAcum = false;
    double acum = 0.0;

    for (const Regla* r : CC) {
        out << ind << r->id << " (regla activada)  [Si " << r->textoAnt
            << " Entonces " << r->cons << ", FC=" << fmt(r->fc) << "]\n";

        double fcAnt = evaluarAntecedente(r, prof);

        // CASO 3: FC de la regla * max{0, FC del antecedente}
        double fcR = r->fc * max(0.0, fcAnt);
        out << ind << "  Caso 3: " << meta << ", FC=" << fmt(r->fc)
            << " * max{0," << fmt(fcAnt) << "} = " << fmt(fcR) << "\n";

        // CASO 2: acumulacion con lo obtenido por las reglas anteriores
        if (!hayAcum) {
            acum = fcR;
            hayAcum = true;
        } else {
            double prev = acum;
            acum = caso2(prev, fcR);
            out << ind << "  Caso 2: " << meta << ", acumulando " << fmt(prev)
                << " y " << fmt(fcR) << " -> FC=" << fmt(acum) << "\n";
        }
    }

    enProceso.erase(meta);

    // 4) El hecho inferido se anade a la BH con su FC
    BH[meta] = acum;
    out << ind << meta << ", FC=" << fmt(acum) << "\n";
    return acum;
}


/* ======================================================================
 *  PROGRAMA PRINCIPAL
 * ====================================================================== */

int main(int argc, char* argv[]) {
    if (argc != 3) {
        cerr << "Uso: " << argv[0] << " <fichero_BC> <fichero_BH>\n";
        return 1;
    }

    string fBC = argv[1];
    string fBH = argv[2];
    if (!leerBC(fBC) || !leerBH(fBH))
        return 1;

    string nombreSalida = "Salida_" + nombreBase(fBC) + "_" + nombreBase(fBH) + ".txt";
    out.open(nombreSalida);
    if (!out) {
        cerr << "Error: no se puede crear " << nombreSalida << "\n";
        return 1;
    }

    // Cabecera
    out << "Base de Conocimiento: " << fBC << "\n";
    out << "Base de Hechos: " << fBH << "\n";
    out << "Objetivo: " << objetivo << "\n\n";
    out << "--- Proceso de inferencia (encadenamiento hacia atras) ---\n";

    // Inferencia
    double fc = verificar(objetivo, 0);

    // Resultado
    out << "\n--- Resultado ---\n";
    out << "Objetivo, FC=" << fmt(fc) << "\n";
    out.close();

    cout << "Objetivo " << objetivo << ", FC=" << fmt(fc) << "\n";
    cout << "Salida en: " << nombreSalida << "\n";
    return 0;
}
