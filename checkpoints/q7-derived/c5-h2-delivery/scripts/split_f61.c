#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>
#include <omp.h>

#define MAX_PHYS 128
#define MAX_BITS 5500

typedef struct {
    uint32_t is_root;
    uint32_t orig_id;
    uint32_t a, b, k;
    uint32_t off;
    uint16_t len;
    uint64_t hash;
} SNode;

typedef struct {
    uint32_t n;
    uint32_t sink;
    uint32_t n_roots;
    uint32_t n_steps;
    uint32_t lit_len;
    SNode *nodes;
    uint16_t *lits;
} SDag;

static inline int has_lit(const uint16_t *arr, uint16_t len, uint16_t x) {
    int lo = 0, hi = (int)len - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        uint16_t v = arr[mid];
        if (v == x) return 1;
        if (v < x) lo = mid + 1;
        else hi = mid - 1;
    }
    return 0;
}

static inline uint64_t hash_lits(const uint16_t *arr, uint16_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (uint16_t i = 0; i < len; i++) {
        h ^= (uint64_t)arr[i];
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct {
    uint32_t cap;
    uint32_t *slot;
} HMap;

static HMap hmap_new(uint32_t min_cap) {
    uint32_t cap = 64;
    while (cap < min_cap * 2) cap <<= 1;
    HMap hm;
    hm.cap = cap;
    hm.slot = (uint32_t*)malloc((size_t)cap * sizeof(uint32_t));
    memset(hm.slot, 0xFF, (size_t)cap * sizeof(uint32_t));
    return hm;
}

static inline uint32_t hmap_find_or_insert(HMap *hm, const SNode *nodes, const uint16_t *lits,
                                           uint32_t new_id, const uint16_t *buf, uint16_t len, uint64_t h) {
    uint32_t mask = hm->cap - 1;
    uint32_t idx = (uint32_t)(h & mask);
    while (1) {
        uint32_t cur = hm->slot[idx];
        if (cur == 0xFFFFFFFFU) {
            hm->slot[idx] = new_id;
            return new_id;
        }
        if (nodes[cur].hash == h && nodes[cur].len == len &&
            (len == 0 || memcmp(lits + nodes[cur].off, buf, (size_t)len * sizeof(uint16_t)) == 0)) {
            return cur;
        }
        idx = (idx + 1) & mask;
    }
}

static SDag restrict_sdag(const SDag *d, const uint8_t *pos_b, const uint8_t *all_neg_b, int count_only) {
    uint32_t n = d->n;
    int32_t *out_id = (int32_t*)malloc((size_t)n * sizeof(int32_t));
    SNode *tmp = (SNode*)malloc((size_t)n * sizeof(SNode));
    size_t lcap = (size_t)d->lit_len + 65536;
    uint16_t *tlits = (uint16_t*)malloc(lcap * sizeof(uint16_t));
    uint32_t tlit_n = 0;
    HMap hm = hmap_new(n);
    uint32_t nn = 0;
    uint16_t mbuf[5500];

    for (uint32_t i = 0; i < n; i++) {
        const SNode *nd = &d->nodes[i];
        if (nd->is_root) {
            const uint16_t *rl = d->lits + nd->off;
            int sat = 0;
            for (uint16_t j = 0; j < nd->len; j++) {
                if (pos_b[rl[j]]) { sat = 1; break; }
            }
            if (sat) {
                out_id[i] = -1;
            } else {
                uint32_t id = hmap_find_or_insert(&hm, tmp, tlits, nn, rl, nd->len, nd->hash);
                if (id == nn) {
                    if ((size_t)tlit_n + nd->len > lcap) {
                        lcap = lcap * 2 + nd->len;
                        tlits = (uint16_t*)realloc(tlits, lcap * sizeof(uint16_t));
                    }
                    memcpy(tlits + tlit_n, rl, (size_t)nd->len * sizeof(uint16_t));
                    tmp[nn] = *nd;
                    tmp[nn].off = tlit_n;
                    tlit_n += nd->len;
                    nn++;
                }
                out_id[i] = (int32_t)id;
            }
        } else {
            int32_t ra = out_id[nd->a];
            int32_t rb = out_id[nd->b];
            uint32_t k = nd->k;
            uint16_t pb = (uint16_t)(2 * k), nb = (uint16_t)(2 * k + 1);
            if (ra != -1 && !has_lit(tlits + tmp[ra].off, tmp[ra].len, pb)) {
                out_id[i] = ra;
            } else if (rb != -1 && !has_lit(tlits + tmp[rb].off, tmp[rb].len, nb)) {
                out_id[i] = rb;
            } else if (ra == -1) {
                out_id[i] = pos_b[pb] ? rb : -1;
            } else if (rb == -1) {
                out_id[i] = pos_b[nb] ? ra : -1;
            } else {
                const uint16_t *la = tlits + tmp[ra].off;
                uint16_t na = tmp[ra].len;
                const uint16_t *lb = tlits + tmp[rb].off;
                uint16_t nb_l = tmp[rb].len;
                uint16_t ia = 0, ib = 0, ml = 0;
                while (ia < na && ib < nb_l) {
                    uint16_t va = la[ia], vb = lb[ib];
                    if (va == pb) { ia++; continue; }
                    if (vb == nb) { ib++; continue; }
                    if (va < vb) { mbuf[ml++] = va; ia++; }
                    else if (vb < va) { mbuf[ml++] = vb; ib++; }
                    else { mbuf[ml++] = va; ia++; ib++; }
                }
                while (ia < na) { uint16_t va = la[ia++]; if (va != pb) mbuf[ml++] = va; }
                while (ib < nb_l) { uint16_t vb = lb[ib++]; if (vb != nb) mbuf[ml++] = vb; }

                uint64_t h = hash_lits(mbuf, ml);
                uint32_t id = hmap_find_or_insert(&hm, tmp, tlits, nn, mbuf, ml, h);
                if (id == nn) {
                    if ((size_t)tlit_n + ml > lcap) {
                        lcap = lcap * 2 + ml;
                        tlits = (uint16_t*)realloc(tlits, lcap * sizeof(uint16_t));
                    }
                    memcpy(tlits + tlit_n, mbuf, (size_t)ml * sizeof(uint16_t));
                    tmp[nn].is_root = 0;
                    tmp[nn].orig_id = 0;
                    tmp[nn].a = (uint32_t)ra;
                    tmp[nn].b = (uint32_t)rb;
                    tmp[nn].k = k;
                    tmp[nn].off = tlit_n;
                    tmp[nn].len = ml;
                    tmp[nn].hash = h;
                    tlit_n += ml;
                    nn++;
                }
                out_id[i] = (int32_t)id;
            }
        }
    }

    int32_t s = out_id[d->sink];
    assert(s >= 0);
    for (uint16_t j = 0; j < tmp[s].len; j++) {
        assert(all_neg_b[tlits[tmp[s].off + j]]);
    }
    free(hm.slot);
    free(out_id);

    size_t sz = (size_t)s + 1;
    uint8_t *lv = (uint8_t*)calloc(sz, 1);
    lv[s] = 1;
    uint32_t keep_n = 0, keep_r = 0, keep_lits = 0;
    for (int32_t i = s; i >= 0; i--) {
        if (lv[i]) {
            keep_n++;
            keep_lits += tmp[i].len;
            if (tmp[i].is_root) keep_r++;
            else {
                lv[tmp[i].a] = 1;
                lv[tmp[i].b] = 1;
            }
        }
    }

    SDag res = { keep_n, 0, keep_r, keep_n - keep_r, keep_lits, NULL, NULL };
    if (!count_only) {
        uint32_t *rm = (uint32_t*)malloc(sz * sizeof(uint32_t));
        res.nodes = (SNode*)malloc((size_t)keep_n * sizeof(SNode));
        res.lits = (uint16_t*)malloc((size_t)(keep_lits + 1) * sizeof(uint16_t));
        uint32_t pos_i = 0, loff = 0;
        for (int32_t i = 0; i <= s; i++) {
            if (lv[i]) {
                rm[i] = pos_i;
                res.nodes[pos_i] = tmp[i];
                res.nodes[pos_i].off = loff;
                if (tmp[i].len) memcpy(res.lits + loff, tlits + tmp[i].off, (size_t)tmp[i].len * sizeof(uint16_t));
                loff += tmp[i].len;
                if (!tmp[i].is_root) {
                    res.nodes[pos_i].a = rm[tmp[i].a];
                    res.nodes[pos_i].b = rm[tmp[i].b];
                }
                pos_i++;
            }
        }
        res.sink = rm[s];
        free(rm);
    }

    free(lv);
    free(tlits);
    free(tmp);
    return res;
}

static uint32_t MAX_STEPS = 22000;
static uint32_t MAX_TOTAL = 29000;
static uint32_t leaf_count = 0;
static uint32_t internal_count = 0;
static uint32_t max_depth = 0;
static uint32_t max_leaf_steps = 0;
static uint32_t max_leaf_roots = 0;
static uint64_t total_leaf_steps = 0;
static FILE *plan_fp = NULL;
static FILE *leaves_fp = NULL;

typedef struct { int var, val; } Assign;

static void build_tree(const SDag *d, Assign *path, int depth, const uint8_t *cur_neg, const char *node_id) {
    if (d->n_steps <= MAX_STEPS && d->n <= MAX_TOTAL) {
        leaf_count++;
        if ((uint32_t)depth > max_depth) max_depth = (uint32_t)depth;
        if (d->n_steps > max_leaf_steps) max_leaf_steps = d->n_steps;
        if (d->n_roots > max_leaf_roots) max_leaf_roots = d->n_roots;
        total_leaf_steps += d->n_steps;
        fprintf(plan_fp, "LEAF %s %u %u", node_id, d->n_roots, d->n_steps);
        for (int i = 0; i < depth; i++) fprintf(plan_fp, " %d=%d", path[i].var, path[i].val);
        fprintf(plan_fp, "\n");
        fflush(plan_fp);
        if (leaf_count % 50 == 0) {
            printf("  F61 progress: %u leaves, %u internal, max_depth=%u\n", leaf_count, internal_count, max_depth);
            fflush(stdout);
        }
        if (leaves_fp) {
            uint32_t id_len = (uint32_t)strlen(node_id);
            fwrite(&id_len, 4, 1, leaves_fp);
            fwrite(node_id, 1, id_len, leaves_fp);
            uint32_t dp = (uint32_t)depth;
            fwrite(&dp, 4, 1, leaves_fp);
            for (int i = 0; i < depth; i++) {
                int32_t vv[2] = { path[i].var, path[i].val };
                fwrite(vv, 4, 2, leaves_fp);
            }
            fwrite(&d->n, 4, 1, leaves_fp);
            fwrite(&d->sink, 4, 1, leaves_fp);
            fwrite(&d->lit_len, 4, 1, leaves_fp);
            fwrite(d->nodes, sizeof(SNode), d->n, leaves_fp);
            fwrite(d->lits, sizeof(uint16_t), d->lit_len, leaves_fp);
        }
        return;
    }

    uint32_t freq[MAX_PHYS + 1];
    memset(freq, 0, sizeof(freq));
    uint8_t used[MAX_PHYS + 1];
    memset(used, 0, sizeof(used));
    for (int i = 0; i < depth; i++) used[path[i].var] = 1;
    for (uint32_t i = 0; i < d->n; i++) {
        if (!d->nodes[i].is_root) {
            uint32_t k = d->nodes[i].k;
            if (k >= 1 && k <= MAX_PHYS && !used[k]) freq[k]++;
        }
    }

    int max_cands = (depth < 2) ? 6 : 4;
    int cands[8], nc = 0;
    for (int c = 0; c < max_cands; c++) {
        int bv = -1; uint32_t bf = 0;
        for (int v = 1; v <= MAX_PHYS; v++) {
            if (freq[v] > bf) { bf = freq[v]; bv = v; }
        }
        if (bv == -1) break;
        cands[nc++] = bv;
        freq[bv] = 0;
    }
    assert(nc > 0);

    uint32_t res_max[8], res_sum[8];
    #pragma omp parallel for schedule(dynamic)
    for (int c = 0; c < nc; c++) {
        int v = cands[c];
        uint8_t posT[MAX_BITS] = {0}, negT[MAX_BITS], posF[MAX_BITS] = {0}, negF[MAX_BITS];
        memcpy(negT, cur_neg, MAX_BITS);
        memcpy(negF, cur_neg, MAX_BITS);
        posT[2 * v] = 1; negT[2 * v + 1] = 1;
        posF[2 * v + 1] = 1; negF[2 * v] = 1;
        SDag dT = restrict_sdag(d, posT, negT, 1);
        SDag dF = restrict_sdag(d, posF, negF, 1);
        res_max[c] = dT.n_steps > dF.n_steps ? dT.n_steps : dF.n_steps;
        res_sum[c] = dT.n_steps + dF.n_steps;
    }

    int best_c = 0;
    for (int c = 1; c < nc; c++) {
        if (res_max[c] < res_max[best_c] || (res_max[c] == res_max[best_c] && res_sum[c] < res_sum[best_c])) {
            best_c = c;
        }
    }
    int best_v = cands[best_c];

    internal_count++;
    fprintf(plan_fp, "SPLIT %s %d %u %u\n", node_id, best_v, d->n_steps, res_max[best_c]);
    fflush(plan_fp);

    uint8_t posT[MAX_BITS] = {0}, negT[MAX_BITS], posF[MAX_BITS] = {0}, negF[MAX_BITS];
    memcpy(negT, cur_neg, MAX_BITS);
    memcpy(negF, cur_neg, MAX_BITS);
    posT[2 * best_v] = 1; negT[2 * best_v + 1] = 1;
    posF[2 * best_v + 1] = 1; negF[2 * best_v] = 1;

    SDag dT, dF;
    #pragma omp parallel sections
    {
        #pragma omp section
        { dT = restrict_sdag(d, posT, negT, 0); }
        #pragma omp section
        { dF = restrict_sdag(d, posF, negF, 0); }
    }

    char child_id[512];
    path[depth].var = best_v; path[depth].val = 1;
    snprintf(child_id, sizeof(child_id), "%s.R1.H1", node_id);
    build_tree(&dT, path, depth + 1, negT, child_id);
    free(dT.nodes); free(dT.lits);

    path[depth].var = best_v; path[depth].val = 0;
    snprintf(child_id, sizeof(child_id), "%s.R1.H2", node_id);
    build_tree(&dF, path, depth + 1, negF, child_id);
    free(dF.nodes); free(dF.lits);
}

int main(int argc, char **argv) {
    if (argc > 1) MAX_STEPS = (uint32_t)atoi(argv[1]);
    FILE *f = fopen("/workspace/snake-in-the-box-q7/c5_h2_h1_work/f61_dag_sparse.bin", "rb");
    assert(f);
    uint32_t n_base, N, sink;
    assert(fread(&n_base, 4, 1, f) == 1);
    assert(fread(&N, 4, 1, f) == 1);
    assert(fread(&sink, 4, 1, f) == 1);

    SNode *nodes = (SNode*)malloc((size_t)N * sizeof(SNode));
    size_t lcap = (size_t)N * 24;
    uint16_t *lits = (uint16_t*)malloc(lcap * sizeof(uint16_t));
    uint32_t lit_n = 0, nr = 0;
    for (uint32_t i = 0; i < N; i++) {
        uint32_t hdr[6];
        assert(fread(hdr, 4, 6, f) == 6);
        nodes[i].is_root = hdr[0];
        nodes[i].orig_id = hdr[1];
        nodes[i].a = hdr[2];
        nodes[i].b = hdr[3];
        nodes[i].k = hdr[4];
        uint16_t len = (uint16_t)hdr[5];
        nodes[i].len = len;
        nodes[i].off = lit_n;
        if ((size_t)lit_n + len > lcap) {
            lcap = lcap * 2 + len;
            lits = (uint16_t*)realloc(lits, lcap * sizeof(uint16_t));
        }
        if (len) assert(fread(lits + lit_n, 2, len, f) == len);
        nodes[i].hash = hash_lits(lits + lit_n, len);
        lit_n += len;
        if (nodes[i].is_root) nr++;
    }
    fclose(f);

    SDag root = { N, sink, nr, N - nr, lit_n, nodes, lits };
    printf("Loaded F61 sparse DAG: N=%u (roots=%u, steps=%u, lits=%u), MAX_STEPS=%u, threads=%d\n",
           N, nr, N - nr, lit_n, MAX_STEPS, omp_get_max_threads());
    fflush(stdout);

    plan_fp = fopen("/workspace/snake-in-the-box-q7/c5_h2_h1_work/f61_plan.txt", "w");
    leaves_fp = fopen("/workspace/snake-in-the-box-q7/c5_h2_h1_work/f61_leaves.bin", "wb");
    Assign path[64];
    uint8_t empty_neg[MAX_BITS] = {0};
    build_tree(&root, path, 0, empty_neg, "H1");
    fclose(plan_fp);
    fclose(leaves_fp);
    free(nodes); free(lits);

    printf("DONE F61! internal=%u, leaves=%u, max_depth=%u, max_leaf_roots=%u, max_leaf_steps=%u, total_leaf_steps=%llu\n",
           internal_count, leaf_count, max_depth, max_leaf_roots, max_leaf_steps, (unsigned long long)total_leaf_steps);
    return 0;
}
