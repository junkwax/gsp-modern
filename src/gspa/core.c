/* gspa core: utilities, symbol table, expression evaluator.  GPL-2.0-or-later */
#include "gspa.h"

void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) { fprintf(stderr, ">> Out of memory, Aborting\n"); exit(2); } return p; }
void *xcalloc(size_t n, size_t m) { void *p = calloc(n ? n : 1, m ? m : 1); if (!p) { fprintf(stderr, ">> Out of memory, Aborting\n"); exit(2); } return p; }
void *xrealloc(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) { fprintf(stderr, ">> Out of memory, Aborting\n"); exit(2); } return p; }
char *xstrdup(const char *s) { size_t n = strlen(s); char *p = xmalloc(n + 1); memcpy(p, s, n + 1); return p; }
char *xstrndup(const char *s, size_t n) { char *p = xmalloc(n + 1); memcpy(p, s, n); p[n] = 0; return p; }

void st_init(Str *s) { s->s = NULL; s->n = s->cap = 0; }
static void st_grow(Str *s, int add) {
    if (s->n + add + 1 > s->cap) { s->cap = (s->n + add + 1) * 2; if (s->cap < 64) s->cap = 64; s->s = xrealloc(s->s, s->cap); }
}
void st_putc(Str *s, int c) { st_grow(s, 1); s->s[s->n++] = c; s->s[s->n] = 0; }
void st_putn(Str *s, const char *t, int n) { st_grow(s, n); memcpy(s->s + s->n, t, n); s->n += n; s->s[s->n] = 0; }
void st_puts(Str *s, const char *t) { st_putn(s, t, (int)strlen(t)); }
char *st_take(Str *s) { if (!s->s) return xstrdup(""); char *r = s->s; s->s = NULL; s->n = s->cap = 0; return r; }

/* ------------------------------------------------------------------ */
int g_errors, g_warnings;
int g_quiet_err;        /* suppress diagnostics (layout walks) */
extern int g_walk_emit;
int g_walk_emit_get(void) { return g_walk_emit; }
int g_quiet_err_get(void) { return g_quiet_err; }
void g_quiet_err_set(int v) { g_quiet_err = v; }
Stmt *cur_stmt;

static void diag(const char *kind, const char *msg) {
    if (g_quiet_err) return;
    if (cur_stmt) {
        printf("%s\n", cur_stmt->text ? cur_stmt->text : "");
        printf("\"%s\", line %d:  %s%s\n\n", cur_stmt->file, cur_stmt->line, kind, msg);
    } else printf("%s%s\n", kind, msg);
}
/* after an undefined-identifier error the original lists every unknown identifier of the statement */
static void mark_stmt_undefs(void) {
    if (!cur_stmt || !cur_stmt->args) return;
    const char *p = cur_stmt->args;
    while (*p) {
        if (isalpha((unsigned char)*p) || *p == '_' || *p == '$') {
            const char *q = p; while (isalnum((unsigned char)*q) || *q == '_' || *q == '$' || *q == '.' || *q == '?') q++;
            char nm[128]; int n = (int)(q - p); if (n > 127) n = 127; memcpy(nm, p, n); nm[n] = 0;
            int reg = (tolower((unsigned char)nm[0]) == 'a' || tolower((unsigned char)nm[0]) == 'b') && isdigit((unsigned char)nm[1]) && (!nm[2] || (isdigit((unsigned char)nm[2]) && !nm[3]));
            if (!reg && strcasecmp(nm, "sp")) { Sym *s = sym_get(nm); if (s && !s->is_def && !s->is_ref && !s->is_glob && s->kind != SY_EQU) s->undef_err = 1; }
            p = q;
        } else if (isdigit((unsigned char)*p)) { while (isalnum((unsigned char)*p)) p++; }
        else p++;
    }
}
static Stmt *last_err_stmt;
void err(const char *msg) { if (!g_quiet_err) { if (cur_stmt && cur_stmt == last_err_stmt) return; last_err_stmt = cur_stmt; g_errors++; } diag("", msg); }
void warn(const char *msg) { if (!g_quiet_err) g_warnings++; diag("", msg); }

/* ------------------------------------------------------------------ */
/* symbol table                                                        */
#define HSIZE 8209
static Sym *htab[HSIZE];
Sym **sym_order; int nsyms_total; static int cap_order;

static unsigned shash(const char *s) { unsigned h = 5381; while (*s) h = h * 33 + (unsigned char)*s++; return h % HSIZE; }
static int ord_ctr; extern int g_walk_id_get(void);
extern int g_probe;
static Sym *touch(Sym *s) { if (s && !g_probe && !s->oset && g_walk_id_get() == 1) { s->oset = 1; s->order = ord_ctr++; } return s; }
Sym *sym_find(const char *name) {
    for (Sym *s = htab[shash(name)]; s; s = s->hnext) if (!strcmp(s->name, name)) return s;
    return NULL;
}
Sym *sym_get(const char *name) {
    Sym *s = sym_find(name);
    if (s) return s;
    s = xcalloc(1, sizeof *s); s->name = xstrdup(name); s->sect = -1; s->order = (1 << 29) + nsyms_total; s->defidx = 1 << 30;
    unsigned h = shash(name); s->hnext = htab[h]; htab[h] = s;
    if (nsyms_total == cap_order) { cap_order = cap_order ? cap_order * 2 : 256; sym_order = xrealloc(sym_order, cap_order * sizeof *sym_order); }
    sym_order[nsyms_total++] = s;
    return s;
}
Sym *sym_decl(const char *name) { return touch(sym_get(name)); }   /* declaration/definition: fixes the symbol's place in the table */
int is_ident_start(int c) { return isalpha(c) || c == '_' || c == '$'; }
int is_ident_char(int c) { return isalnum(c) || c == '_' || c == '$'; }
int is_ident_cont(int c) { return isalnum(c) || c == '_' || c == '$' || c == '.' || c == '?'; }

/* ------------------------------------------------------------------ */
/* expressions                                                         */
int expr_undef_seen, expr_fwd_seen, expr_stale_seen; int g_walk_id_get(void);
extern u64 g_pc;                 /* current location (bits), set by walk */
extern int g_pc_sect;
extern int fn_isdefed(const char *name);

typedef struct { const char *p; int flags; int bad; } EP;

static void skipws(EP *e) { while (*e->p == ' ' || *e->p == '\t') e->p++; }
static Val vabs(i64 v) { Val r = { V_ABS, v, -1, NULL }; return r; }

static int parse_number(EP *e, i64 *out) {
    const char *s = e->p; const char *t = s;
    while (isalnum((unsigned char)*t)) t++;
    int n = (int)(t - s); if (n == 0) return 0;
    char last = (char)tolower((unsigned char)s[n - 1]);
    i64 v = 0; int ok = 1; int i;
    int radix = 10, len = n;
    if (last == 'h') { radix = 16; len = n - 1; }
    else if (last == 'q') { radix = 8; len = n - 1; }
    else if (last == 'b' && n > 1) {
        int allbin = 1; for (i = 0; i < n - 1; i++) if (s[i] != '0' && s[i] != '1') allbin = 0;
        if (allbin) { radix = 2; len = n - 1; }
    }
    if (radix == 10) for (i = 0; i < n; i++) if (!isdigit((unsigned char)s[i])) ok = 0;
    for (i = 0; ok && i < len; i++) {
        int c = tolower((unsigned char)s[i]), d;
        d = isdigit(c) ? c - '0' : (c >= 'a' && c <= 'f') ? c - 'a' + 10 : 99;
        if (d >= radix) ok = 0; else v = v * radix + d;
    }
    if (!ok) { e->bad = 1; return 0; }
    e->p = t; *out = v; return 1;
}

static Val parse_expr(EP *e, int prec);

int g_walk_emit_get(void); int g_cur_idx_get(void);
static int reg_symval(const char *n, i64 *v) {   /* predefined register names evaluate to their register numbers */
    if (!strcasecmp(n, "sp")) { *v = 15; return 1; }
    if (!strcasecmp(n, "status")) { *v = 12; return 1; }      /* predefined by the original */
    if ((n[0] == 'a' || n[0] == 'A' || n[0] == 'b' || n[0] == 'B') && isdigit((unsigned char)n[1]) && (!n[2] || (isdigit((unsigned char)n[2]) && !n[3]))) {
        int k = atoi(n + 1); if (k > 15) return 0;
        *v = ((n[0] | 32) == 'b' ? 16 : 0) + k; return 1;
    }
    return 0;
}
static Val sym_val(const char *name, EP *e) {
    Sym *s = sym_find(name);
    Val r = vabs(0);
    { i64 rv; if ((!s || (!s->is_def && s->kind != SY_EQU && !s->is_ref)) && reg_symval(name, &rv)) { r.v = rv; return r; } }
    if (!s) { s = sym_get(name); }
    if (s->kind == SY_LABEL && s->is_def) { if (s->stamp != g_walk_id_get()) expr_stale_seen = 1; r.k = V_REL; r.v = s->val; r.sect = s->sect; if (s->dotlabel && s->is_glob) r.sym = s; return r; }
    if (s->kind == SY_EQU) {
        if (g_cur_idx_get() >= 0 && g_cur_idx_get() < s->defidx) { expr_undef_seen = 1; }
        if (s->alias) { r.k = V_EXT; r.v = s->val; r.sym = s->alias; return r; }
        if (s->rel) { r.k = V_REL; r.v = s->val; r.sect = s->sect; } else r.v = s->val;
        return r;
    }
    if (s->is_ref || (s->is_glob && (g_walk_emit_get() || g_walk_id_get() >= 2))) { r.k = V_EXT; r.v = 0; r.sym = s; if (!g_quiet_err) s->undef_used = 1; return r; }
    expr_undef_seen = 1; expr_fwd_seen = 1;
    if (g_walk_emit_get()) { s->undef_used = 1; s->undef_err = 1; mark_stmt_undefs(); err("AN IDENTIFIER IN THE EXPRESSION IS INVALID"); r.k = V_EXT; r.v = 0; r.sym = s; return r; }
    if (e->flags & EV_NOUNDEF) e->bad = 2;
    /* undefined at this point: treat as external for now (resolved on a later walk) */
    r.k = V_ABS; r.v = 0; r.sym = s;
    return r;
}

static Val combine(int op, Val a, Val b, EP *e) {
    Val r = vabs(0);
    switch (op) {
    case '+':
        if (a.k == V_ABS) { r = b; r.v = a.v + b.v; return r; }
        if (b.k == V_ABS) { r = a; r.v = a.v + b.v; return r; }
        e->bad = 3; return r;
    case '-':
        if (b.k == V_ABS) { r = a; r.v = a.v - b.v; return r; }
        if (a.k == V_REL && b.k == V_REL && a.sect == b.sect) { r.v = a.v - b.v; return r; }
        e->bad = 3; return r;
    }
    if (a.k != V_ABS || b.k != V_ABS) { e->bad = 3; return r; }
    i64 x = a.v, y = b.v;
    switch (op) {
    case '*': r.v = x * y; break;
    case '/': if (!y) { e->bad = 4; r.v = 0; } else r.v = x / y; break;
    case '%': if (!y) { e->bad = 4; r.v = 0; } else r.v = x % y; break;
    case 'L': r.v = (y >= 64 || y < 0) ? 0 : (i64)((u64)x << y); break;
    case 'R': r.v = (y >= 64 || y < 0) ? 0 : (i64)((u64)x >> y); break;
    case '&': r.v = x & y; break;
    case '|': r.v = x | y; break;
    case '^': r.v = x ^ y; break;
    case '<': r.v = x < y; break;
    case '>': r.v = x > y; break;
    case 'l': r.v = x <= y; break;
    case 'g': r.v = x >= y; break;
    case '=': r.v = x == y; break;
    case '!': r.v = x != y; break;
    case 'A': r.v = x && y; break;
    case 'O': r.v = x || y; break;
    }
    return r;
}

static int peek_op(EP *e, int *len) {
    const char *p = e->p; *len = 1;
    switch (p[0]) {
    case '*': case '/': case '%': case '+': case '-': case '&': case '|': case '^': return p[0] == '&' && p[1] == '&' ? (*len = 2, 'A') : p[0] == '|' && p[1] == '|' ? (*len = 2, 'O') : p[0];
    case '<': if (p[1] == '<') { *len = 2; return 'L'; } if (p[1] == '=') { *len = 2; return 'l'; } return '<';
    case '>': if (p[1] == '>') { *len = 2; return 'R'; } if (p[1] == '=') { *len = 2; return 'g'; } return '>';
    case '=': if (p[1] == '=') { *len = 2; return '='; } *len = 1; return '=';
    case '!': if (p[1] == '=') { *len = 2; return '!'; } return 0;
    }
    return 0;
}
/* TI GSPA precedence (probed): * / % << >> | + - & | ^ (equal, left to right) | comparisons (equal) | && || */
static int op_prec(int op) {
    switch (op) {
    case '*': case '/': case '%': case 'L': case 'R': return 10;
    case '+': case '-': case '&': case '|': case '^': return 9;
    case '<': case '>': case 'l': case 'g': case '=': case '!': return 7;
    case 'A': return 2; case 'O': return 1;
    }
    return 0;
}

static Val parse_primary(EP *e) {
    skipws(e);
    Val r = vabs(0); const char *p = e->p;
    if (*p == '[') {
        e->p++; Val x = parse_expr(e, 1); skipws(e);
        if (*e->p != ',') { e->bad = 12; return r; }
        e->p++; Val y = parse_expr(e, 1); skipws(e);
        if (*e->p != ']') { e->bad = 12; return r; }
        e->p++;
        if (x.k != V_ABS || y.k != V_ABS) { e->bad = 3; return r; }
        return vabs((i64)(((u64)x.v & 0xffff) << 16 | ((u64)y.v & 0xffff)));   /* [y,x] */
    }
    if (*p == '(') {
        e->p++; r = parse_expr(e, 1); skipws(e);
        if (*e->p == ')') e->p++; else e->bad = 5;
        return r;
    }
    if (*p == '-') { e->p++; r = parse_primary(e); if (r.k != V_ABS) e->bad = 3; else r.v = -r.v; return r; }
    if (*p == '+') { e->p++; return parse_primary(e); }
    if (*p == '~') { e->p++; r = parse_primary(e); if (r.k != V_ABS) e->bad = 3; else r.v = ~r.v; return r; }
    if (*p == '!') { e->p++; r = parse_primary(e); if (r.k != V_ABS) e->bad = 3; else r.v = !r.v; return r; }
    if (*p == '\'' || *p == '"') {
        char q = *p++; i64 v = 0; int n = 0;
        while (*p && *p != q) {
            if (n < 4) { if (q == '"') v = (v << 8) | (unsigned char)*p; else v |= (i64)(unsigned char)*p << (8 * n); }   /* "AB" = 0x4142, 'AB' = 0x4241 */
            n++; p++;
        }
        if (*p != q) { e->bad = 6; return r; }
        e->p = p + 1; if (n > 4) e->bad = 7;
        return vabs(v);
    }
    if (*p == '$' && !is_ident_char((unsigned char)p[1])) {
        e->p++; r.k = V_REL; r.v = (i64)g_pc; r.sect = g_pc_sect; return r;
    }
    if (*p == '$' && isalpha((unsigned char)p[1])) {
        /* built-in functions: $isdefed("sym") $symlen("s") ... */
        const char *q = p + 1; while (isalnum((unsigned char)*q)) q++;
        char fn[32]; int fl = (int)(q - p - 1); if (fl > 31) fl = 31; memcpy(fn, p + 1, fl); fn[fl] = 0;
        for (char *c = fn; *c; c++) *c = (char)tolower((unsigned char)*c);
        if (*q == '(') {
            q++; while (*q == ' ') q++;
            char arg[256], arg2[256]; int an = 0, an2 = 0; char qc = 0;
            if (*q == '"' || *q == '\'') { qc = *q++; }
            while (*q && ((qc && *q != qc) || (!qc && *q != ')' && *q != ','))) { if (an < 255) arg[an++] = *q; q++; }
            if (qc && *q == qc) q++;
            arg[an] = 0; arg2[0] = 0;
            while (*q == ' ') q++;
            if (*q == ',') {
                q++; while (*q == ' ') q++; qc = 0;
                if (*q == '"' || *q == '\'') { qc = *q++; }
                while (*q && ((qc && *q != qc) || (!qc && *q != ')' && *q != ','))) { if (an2 < 255) arg2[an2++] = *q; q++; }
                if (qc && *q == qc) q++;
                arg2[an2] = 0;
            }
            if (strcmp(fn, "symcmp") && strcmp(fn, "isconst") && (arg2[0] || *q == ',')) {   /* single-argument functions: keep the whole text */
                size_t al = strlen(arg);
                if (arg2[0] && al < 254) { arg[al++] = ','; for (const char *z = arg2; *z && al < 255; z++) arg[al++] = *z; }
                const char *r = q; int dp = 0;
                while (*r && !(*r == ')' && !dp)) { if (*r == '(') dp++; else if (*r == ')') dp--; if (al < 255) arg[al++] = *r; r++; }
                arg[al] = 0; q = r;
            }
            while (*q && *q != ')') q++;
            if (*q == ')') q++;
            e->p = q;
            if (!strcmp(fn, "isdefed")) { Sym *s = sym_find(arg); return vabs(s && (s->is_def || s->kind == SY_EQU)); }
            if (!strcmp(fn, "symlen")) return vabs((i64)strlen(arg));
            if (!strcmp(fn, "symcmp")) { int r2 = strcmp(arg, arg2); return vabs(r2 < 0 ? -1 : r2 > 0 ? 1 : 0); }
            if (!strcmp(fn, "isconst")) { i64 v; return vabs(expr_abs(arg, &v)); }
            if (!strcmp(fn, "isreg") || !strcmp(fn, "ispreg") || !strcmp(fn, "isrreg")) {
                int ok = 0;
                if (!strcasecmp(arg, "sp")) ok = 1;
                else if ((arg[0] == 'a' || arg[0] == 'A' || arg[0] == 'b' || arg[0] == 'B') && isdigit((unsigned char)arg[1])) {
                    int n = atoi(arg + 1); ok = n <= 15 && (strlen(arg) == (n > 9 ? 3u : 2u));
                }
                return vabs(ok);
            }
            if (!strcmp(fn, "isname")) { int ok = arg[0] && is_ident_start((unsigned char)arg[0]); for (const char *z = arg; ok && *z; z++) if (!is_ident_cont((unsigned char)*z)) ok = 0; return vabs(ok); }
            if (!strcmp(fn, "firstch")) return vabs((unsigned char)arg[0]);
            if (!strcmp(fn, "lastch")) return vabs(an ? (unsigned char)arg[an - 1] : 0);
            e->bad = 8; return r;
        }
    }
    if (isdigit((unsigned char)*p)) {
        i64 v; if (!parse_number(e, &v)) { if (!e->bad) e->bad = 9; return r; }
        return vabs(v);
    }
    if (is_ident_start((unsigned char)*p)) {
        const char *q = p; while (is_ident_cont((unsigned char)*q)) q++;
        char *nm = xstrndup(p, q - p); e->p = q;
        r = sym_val(nm, e); free(nm); return r;
    }
    e->bad = 10; return r;
}

static Val parse_expr(EP *e, int minprec) {
    Val a = parse_primary(e);
    for (;;) {
        skipws(e);
        int len, op = peek_op(e, &len);
        if (!op) break;
        int pr = op_prec(op);
        if (pr < minprec) break;
        e->p += len;
        int undef = expr_undef_seen;
        Val b = parse_expr(e, pr + 1);
        if (op == '/' || op == '%') expr_undef_seen = undef;   /* as GSPA: a forward reference in the divisor does not make the result unknown */
        a = combine(op, a, b, e);
    }
    return a;
}

int expr_eval(const char *s, const char **end, Val *out, int flags) {
    EP e = { s, flags, 0 };
    skipws(&e);
    if (!*e.p) { e.bad = 11; *out = vabs(0); if (end) *end = e.p; return 0; }
    Val v = parse_expr(&e, 1);
    skipws(&e);
    if (end) *end = e.p;
    *out = v;
    if (e.bad == 4) { err("DIVIDE BY ZERO"); return 0; }
    if (e.bad == 7) { err("CHARACTER CONSTANT OVERFLOWS A WORD"); return 0; }
    if (e.bad == 2) return 0;
    if (e.bad) { if (e.bad != 3 || 1) err(e.bad == 3 ? "ILLEGAL OPERATION IN EXPRESSION" : e.bad == 5 ? "CLOSE (\")\") MISSING" : "EXPRESSION SYNTAX ERROR"); return 0; }
    return 1;
}

int expr_abs(const char *s, i64 *out) {
    const char *end; Val v;
    int sv = g_quiet_err_get();
    g_quiet_err_set(1);
    int ok = expr_eval(s, &end, &v, EV_NOUNDEF);
    g_quiet_err_set(sv);
    if (!ok || *end || v.k != V_ABS) return 0;
    *out = v.v; return 1;
}

int split_args(const char *s, char **out, int max) {
    int n = 0; const char *p = s;
    if (!*p) return 0;
    for (;;) {
        const char *st = p; int depth = 0; char q = 0;
        while (*p && (q || depth || *p != ',')) {
            if (q) { if (*p == q) q = 0; }
            else if (*p == '"' || *p == '\'') q = *p;
            else if (*p == '(' || *p == '[') depth++; else if (*p == ')' || *p == ']') depth--;
            p++;
        }
        const char *en = p;
        while (st < en && (*st == ' ' || *st == '\t')) st++;
        while (en > st && (en[-1] == ' ' || en[-1] == '\t')) en--;
        if (n < max) out[n] = xstrndup(st, en - st);
        n++;
        if (!*p) break;
        p++;
    }
    return n;
}
