#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>
#include <omp.h>

#ifndef W
#define W 9
#endif
#define MAX_PHYS 128

typedef struct {
    uint64_t w[W];
} Mask;

typedef struct {
    uint32_t is_root;
    uint32_t orig_id;
    uint32_t a, b, k;
    Mask m;
} Node;

typedef struct {
    uint32_t n;
    uint32_t sink;
    uint32_t n_roots;
    uint32_t n_steps;
    Node *nodes;
} Dag;

static inline int mask_test(const Mask *m, int bit) {
    return (int)((m->w[bit >> 6] >> (bit & 63)) & 1ULL);
}
static inline void mask_set(Mask *m, int bit) {
    m->w[bit >> 6] |= (1ULL << (bit & 63));
}
static inline int mask_and_nz(const Mask *a, const Mask *b) {
    for (int i = 0; i < W; i++) if (a->w[i] & b->w[i]) return 1;
    return 0;
}
static inline int mask_sub(const Mask *a, const Mask *b) {
    for (int i = 0; i < W; i++) if (a->w[i] & ~b->w[i]) return 0;
    return 1;
}
static inline uint64_t mask_hash(const Mask *m) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < W; i++) {
        h ^= m->w[i];
        h *= 1099511628211ULL;
    }
    return h;
}
static inline int mask_eq(const Mask *a, const Mask *b) {
    return memcmp(a->w, b->w, sizeof(a->w)) == 0;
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

static inline uint32_t hmap_get_or_insert(HMap *hm, const Node *arr, uint32_t new_id, const Mask *m) {
    uint32_t mask = hm->cap - 1;
    uint32_t idx = (uint32_t)(mask_hash(m) & mask);
    while (1) {
        uint32_t cur = hm->slot[idx];
        if (cur == 0xFFFFFFFFU) {
            hm->slot[idx] = new_id;
            return new_id;
        }
        if (mask_eq(&arr[cur].m, m)) return cur;
        idx = (idx + 1) & mask;
    }
}

static Dag restrict_dag(const Dag *d, const Mask *pos, const Mask *all_neg, int count_only) {
    uint32_t n = d->n;
    int32_t *out_id = (int32_t*)malloc((size_t)n * sizeof(int32_t));
    Node *tmp = (Node*)malloc((size_t)n * sizeof(Node));
    HMap hm = hmap_new(n);
    uint32_t nn = 0;

    for (uint32_t i = 0; i < n; i++) {
        const Node *nd = &d->nodes[i];
        if (nd->is_root) {
            if (mask_and_nz(&nd->m, pos)) {
                out_id[i] = -1;
            } else {
                uint32_t id = hmap_get_or_insert(&hm, tmp, nn, &nd->m);
                if (id == nn) {
                    tmp[nn] = *nd;
                    nn++;
                }
                out_id[i] = (int32_t)id;
            }
        } else {
            int32_t ra = out_id[nd->a];
            int32_t rb = out_id[nd->b];
            uint32_t k = nd->k;
            int pb = 2 * (int)k, nb = 2 * (int)k + 1;
            if (ra != -1 && !mask_test(&tmp[ra].m, pb)) {
                out_id[i] = ra;
            } else if (rb != -1 && !mask_test(&tmp[rb].m, nb)) {
                out_id[i] = rb;
            } else if (ra == -1) {
                out_id[i] = mask_test(pos, pb) ? rb : -1;
            } else if (rb == -1) {
                out_id[i] = mask_test(pos, nb) ? ra : -1;
            } else {
                Mask u;
                for (int w = 0; w < W; w++) u.w[w] = tmp[ra].m.w[w] | tmp[rb].m.w[w];
                u.w[pb >> 6] &= ~(1ULL << (pb & 63));
                u.w[nb >> 6] &= ~(1ULL << (nb & 63));
                uint32_t id = hmap_get_or_insert(&hm, tmp, nn, &u);
                if (id == nn) {
                    tmp[nn].is_root = 0;
                    tmp[nn].orig_id = 0;
                    tmp[nn].a = (uint32_t)ra;
                    tmp[nn].b = (uint32_t)rb;
                    tmp[nn].k = k;
                    tmp[nn].m = u;
                    nn++;
                }
                out_id[i] = (int32_t)id;
            }
        }
    }

    int32_t s = out_id[d->sink];
    assert(s >= 0);
    assert(mask_sub(&tmp[s].m, all_neg));
    free(hm.slot);
    free(out_id);

    size_t sz = (size_t)s + 1;
    uint8_t *lv = (uint8_t*)calloc(sz, 1);
    lv[s] = 1;
    uint32_t keep_n = 0, keep_r = 0;
    for (int32_t i = s; i >= 0; i--) {
        if (lv[i]) {
            keep_n++;
            if (tmp[i].is_root) keep_r++;
            else {
                lv[tmp[i].a] = 1;
                lv[tmp[i].b] = 1;
            }
        }
    }

    Dag res;
    res.n = keep_n;
    res.n_roots = keep_r;
    res.n_steps = keep_n - keep_r;
    res.nodes = NULL;
    res.sink = 0;

    if (!count_only) {
        uint32_t *rm = (uint32_t*)malloc(sz * sizeof(uint32_t));
        res.nodes = (Node*)malloc((size_t)keep_n * sizeof(Node));
        uint32_t pos_i = 0;
        for (int32_t i = 0; i <= s; i++) {
            if (lv[i]) {
                rm[i] = pos_i;
                res.nodes[pos_i] = tmp[i];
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
    free(tmp);
    return res;
}

static uint32_t MAX_STEPS = 20000;
static uint32_t MAX_TOTAL = 28000;
static uint32_t leaf_count = 0;
static uint32_t internal_count = 0;
static uint32_t max_depth = 0;
static uint32_t max_leaf_steps = 0;
static uint32_t max_leaf_roots = 0;
static uint64_t total_leaf_steps = 0;
static FILE *plan_fp = NULL;
static FILE *leaves_fp = NULL;

typedef struct {
    int var;
    int val;
} Assign;

static void build_tree(const Dag *d, Assign *path, int depth, const Mask *cur_neg, const char *node_id) {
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
        if (leaf_count % 25 == 0) {
            printf("  progress: %u leaves, %u internal, max_depth=%u\n", leaf_count, internal_count, max_depth);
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
            fwrite(d->nodes, sizeof(Node), d->n, leaves_fp);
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

    int max_cands = (depth < 3) ? 6 : 4;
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
        Mask posT = {{0}}, negT = *cur_neg, posF = {{0}}, negF = *cur_neg;
        mask_set(&posT, 2 * v); mask_set(&negT, 2 * v + 1);
        mask_set(&posF, 2 * v + 1); mask_set(&negF, 2 * v);
        Dag dT = restrict_dag(d, &posT, &negT, 1);
        Dag dF = restrict_dag(d, &posF, &negF, 1);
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

    Mask posT = {{0}}, negT = *cur_neg, posF = {{0}}, negF = *cur_neg;
    mask_set(&posT, 2 * best_v); mask_set(&negT, 2 * best_v + 1);
    mask_set(&posF, 2 * best_v + 1); mask_set(&negF, 2 * best_v);
    Dag dT, dF;
    #pragma omp parallel sections
    {
        #pragma omp section
        { dT = restrict_dag(d, &posT, &negT, 0); }
        #pragma omp section
        { dF = restrict_dag(d, &posF, &negF, 0); }
    }

    char child_id[512];
    path[depth].var = best_v; path[depth].val = 1;
    snprintf(child_id, sizeof(child_id), "%s.R1.H1", node_id);
    build_tree(&dT, path, depth + 1, &negT, child_id);
    free(dT.nodes);

    path[depth].var = best_v; path[depth].val = 0;
    snprintf(child_id, sizeof(child_id), "%s.R1.H2", node_id);
    build_tree(&dF, path, depth + 1, &negF, child_id);
    free(dF.nodes);
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "Usage: %s <dag.bin> <plan.txt> <leaves.bin> <root_id> [max_steps]\n", argv[0]); return 1; }
    const char *dag_path = argv[1], *plan_path = argv[2], *leaves_path = argv[3], *root_id = argv[4];
    if (argc > 5) MAX_STEPS = (uint32_t)atoi(argv[5]);
    FILE *f = fopen(dag_path, "rb");
    assert(f);
    uint32_t n_base, N, sink;
    assert(fread(&n_base, 4, 1, f) == 1);
    assert(fread(&N, 4, 1, f) == 1);
    assert(fread(&sink, 4, 1, f) == 1);
    Node *nodes = (Node*)malloc((size_t)N * sizeof(Node));
    for (uint32_t i = 0; i < N; i++) {
        uint32_t hdr[5];
        assert(fread(hdr, 4, 5, f) == 5);
        nodes[i].is_root = hdr[0];
        nodes[i].orig_id = hdr[1];
        nodes[i].a = hdr[2];
        nodes[i].b = hdr[3];
        nodes[i].k = hdr[4];
        assert(fread(nodes[i].m.w, 8, W, f) == W);
    }
    fclose(f);

    uint32_t nr = 0;
    for (uint32_t i = 0; i < N; i++) if (nodes[i].is_root) nr++;
    Dag root = { N, sink, nr, N - nr, nodes };
    printf("Loaded root DAG: N=%u (roots=%u, steps=%u), MAX_STEPS=%u, threads=%d\n",
           N, nr, N - nr, MAX_STEPS, omp_get_max_threads());
    fflush(stdout);

    plan_fp = fopen(plan_path, "w");
    leaves_fp = fopen(leaves_path, "wb");
    Assign path[64];
    Mask empty_neg = {{0}};
    build_tree(&root, path, 0, &empty_neg, root_id);
    fclose(plan_fp);
    fclose(leaves_fp);
    free(nodes);

    printf("DONE! internal=%u, leaves=%u, max_depth=%u, max_leaf_roots=%u, max_leaf_steps=%u, total_leaf_steps=%llu\n",
           internal_count, leaf_count, max_depth, max_leaf_roots, max_leaf_steps, (unsigned long long)total_leaf_steps);
    return 0;
}
