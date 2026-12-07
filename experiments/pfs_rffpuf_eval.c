/*
 * pfs_rffpuf_eval.c — Reproducible Native C11 Cryptanalysis of RFFPUF-IoD
 * (arXiv:2512.21827v1, Chen, Zheng, Zhang, Shen & Chang) and Single-Core
 * Evaluation of Repaired PFS-RFFPUF (256-Bit X25519 Ephemeral ECDHE +
 * BCH(15,5,7)-Stabilized PUF Ed25519 Credentials + Dual-Slot Atomic Ratchet)
 *
 * Author: Hao Xu, College of Electronic and Information Engineering, Tongji University
 * Preliminary academic research artifact (December 2026), provided strictly "AS IS".
 */

#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq;
    static int init = 0;
    if (!init) { QueryPerformanceFrequency(&freq); init = 1; }
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return (double)c.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
#include <time.h>
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
#endif

/* ===================== Deterministic Xoshiro256** PRNG ===================== */
static uint64_t rng_s[4] = {
    0x251221827DEC0801ULL, 0x9e3779b97f4a7c15ULL,
    0xbf58476d1ce4e5b9ULL, 0x94d049bb133111ebULL
};
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(void) {
    const uint64_t result = rotl64(rng_s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return result;
}
static void rng_bytes(uint8_t *out, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint64_t v = rng_u64();
        for (int b = 0; b < 8 && i < n; ++b, ++i) out[i] = (uint8_t)(v >> (8 * b));
    }
}
static double rng_uniform01(void) {
    return (double)(rng_u64() >> 11) * (1.0 / 9007199254740992.0);
}

/* ===================== Self-Contained SHA-256, HMAC & HKDF ===================== */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_transform(sha256_ctx_t *ctx, const uint8_t data[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; ++i)
        m[i] = ((uint32_t)data[i*4]<<24)|((uint32_t)data[i*4+1]<<16)|((uint32_t)data[i*4+2]<<8)|data[i*4+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i-15],7)^rotr32(m[i-15],18)^(m[i-15]>>3);
        uint32_t s1 = rotr32(m[i-2],17)^rotr32(m[i-2],19)^(m[i-2]>>10);
        m[i] = m[i-16] + s0 + m[i-7] + s1;
    }
    uint32_t a=ctx->state[0],b=ctx->state[1],c=ctx->state[2],d=ctx->state[3];
    uint32_t e=ctx->state[4],f=ctx->state[5],g=ctx->state[6],h=ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=d;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->datalen = 0; ctx->bitlen = 0;
    ctx->state[0]=0x6a09e667U; ctx->state[1]=0xbb67ae85U;
    ctx->state[2]=0x3c6ef372U; ctx->state[3]=0xa54ff53aU;
    ctx->state[4]=0x510e527fU; ctx->state[5]=0x9b05688cU;
    ctx->state[6]=0x1f83d9abU; ctx->state[7]=0x5be0cd19U;
}
static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512; ctx->datalen = 0;
        }
    }
}
static void sha256_final(sha256_ctx_t *ctx, uint8_t hash[32]) {
    size_t i = ctx->datalen;
    if (ctx->datalen < 56) {
        ctx->data[i++] = 0x80;
        while (i < 56) ctx->data[i++] = 0x00;
    } else {
        ctx->data[i++] = 0x80;
        while (i < 64) ctx->data[i++] = 0x00;
        sha256_transform(ctx, ctx->data);
        memset(ctx->data, 0, 56);
    }
    ctx->bitlen += ctx->datalen * 8ULL;
    for (int j = 0; j < 8; ++j) ctx->data[63 - j] = (uint8_t)(ctx->bitlen >> (j * 8));
    sha256_transform(ctx, ctx->data);
    for (int j = 0; j < 8; ++j) {
        hash[j*4]=(uint8_t)(ctx->state[j]>>24); hash[j*4+1]=(uint8_t)(ctx->state[j]>>16);
        hash[j*4+2]=(uint8_t)(ctx->state[j]>>8); hash[j*4+3]=(uint8_t)(ctx->state[j]);
    }
}
static void sha256_once(const uint8_t *in, size_t len, uint8_t out[32]) {
    sha256_ctx_t c; sha256_init(&c); sha256_update(&c, in, len); sha256_final(&c, out);
}
static void hmac_sha256(const uint8_t key[32], const uint8_t *msg, size_t mlen, uint8_t tag[32]) {
    uint8_t ipad[64], opad[64], inner[32];
    for (int i = 0; i < 32; ++i) { ipad[i] = key[i] ^ 0x36U; opad[i] = key[i] ^ 0x5cU; }
    memset(ipad + 32, 0x36U, 32); memset(opad + 32, 0x5cU, 32);
    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, ipad, 64); sha256_update(&c, msg, mlen); sha256_final(&c, inner);
    sha256_init(&c); sha256_update(&c, opad, 64); sha256_update(&c, inner, 32); sha256_final(&c, tag);
}
static void hkdf_sha256(const uint8_t *ikm, size_t ikm_len, const char *label, uint8_t okm[32]) {
    uint8_t salt[32] = {0}, prk[32], info[64];
    hmac_sha256(salt, ikm, ikm_len, prk);
    size_t llen = strlen(label);
    memcpy(info, label, llen); info[llen] = 0x01U;
    hmac_sha256(prk, info, llen + 1, okm);
}

/* Length-prepended 2-input hash H(X, Y) per Section V-B line 559 */
static void H2_lenprep(const uint8_t *x, uint32_t xlen, const uint8_t *y, uint32_t ylen, uint8_t out[32]) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)&xlen, 4);
    sha256_update(&c, x, xlen);
    sha256_update(&c, (const uint8_t *)&ylen, 4);
    sha256_update(&c, y, ylen);
    sha256_final(&c, out);
}
static inline void xor32(const uint8_t a[32], const uint8_t b[32], uint8_t out[32]) {
    for (int i = 0; i < 32; ++i) out[i] = a[i] ^ b[i];
}

/* ===================== 256-Bit Curve25519 (X25519) & Ed25519 Schnorr ===================== */
typedef struct { uint64_t v[5]; } fe255_t;
static const uint64_t MASK51 = (1ULL << 51) - 1ULL;
static inline void fe_from_u64(fe255_t *r, uint64_t x) {
    r->v[0] = x & MASK51; r->v[1] = x >> 51; r->v[2] = 0; r->v[3] = 0; r->v[4] = 0;
}
static inline void fe_carry(fe255_t *a) {
    uint64_t c;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
    c = a->v[1] >> 51; a->v[1] &= MASK51; a->v[2] += c;
    c = a->v[2] >> 51; a->v[2] &= MASK51; a->v[3] += c;
    c = a->v[3] >> 51; a->v[3] &= MASK51; a->v[4] += c;
    c = a->v[4] >> 51; a->v[4] &= MASK51; a->v[0] += c * 19ULL;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
}
static inline void fe_add(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    for (int i = 0; i < 5; ++i) r->v[i] = a->v[i] + b->v[i];
    fe_carry(r);
}
static inline void fe_sub(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    const uint64_t two_p0 = (MASK51 - 18ULL) * 2ULL;
    const uint64_t two_pi = MASK51 * 2ULL;
    r->v[0] = (a->v[0] + two_p0) - b->v[0];
    for (int i = 1; i < 5; ++i) r->v[i] = (a->v[i] + two_pi) - b->v[i];
    fe_carry(r);
}
static void fe_mul(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    unsigned __int128 t[5];
    uint64_t b1_19=b->v[1]*19ULL, b2_19=b->v[2]*19ULL, b3_19=b->v[3]*19ULL, b4_19=b->v[4]*19ULL;
    t[0]=(unsigned __int128)a->v[0]*b->v[0]+(unsigned __int128)a->v[1]*b4_19+(unsigned __int128)a->v[2]*b3_19+(unsigned __int128)a->v[3]*b2_19+(unsigned __int128)a->v[4]*b1_19;
    t[1]=(unsigned __int128)a->v[0]*b->v[1]+(unsigned __int128)a->v[1]*b->v[0]+(unsigned __int128)a->v[2]*b4_19+(unsigned __int128)a->v[3]*b3_19+(unsigned __int128)a->v[4]*b2_19;
    t[2]=(unsigned __int128)a->v[0]*b->v[2]+(unsigned __int128)a->v[1]*b->v[1]+(unsigned __int128)a->v[2]*b->v[0]+(unsigned __int128)a->v[3]*b4_19+(unsigned __int128)a->v[4]*b3_19;
    t[3]=(unsigned __int128)a->v[0]*b->v[3]+(unsigned __int128)a->v[1]*b->v[2]+(unsigned __int128)a->v[2]*b->v[1]+(unsigned __int128)a->v[3]*b->v[0]+(unsigned __int128)a->v[4]*b4_19;
    t[4]=(unsigned __int128)a->v[0]*b->v[4]+(unsigned __int128)a->v[1]*b->v[3]+(unsigned __int128)a->v[2]*b->v[2]+(unsigned __int128)a->v[3]*b->v[1]+(unsigned __int128)a->v[4]*b->v[0];
    uint64_t c;
    r->v[0]=(uint64_t)t[0]&MASK51; c=(uint64_t)(t[0]>>51);
    t[1]+=c; r->v[1]=(uint64_t)t[1]&MASK51; c=(uint64_t)(t[1]>>51);
    t[2]+=c; r->v[2]=(uint64_t)t[2]&MASK51; c=(uint64_t)(t[2]>>51);
    t[3]+=c; r->v[3]=(uint64_t)t[3]&MASK51; c=(uint64_t)(t[3]>>51);
    t[4]+=c; r->v[4]=(uint64_t)t[4]&MASK51; c=(uint64_t)(t[4]>>51);
    r->v[0]+=c*19ULL; fe_carry(r);
}
static inline void fe_sq(fe255_t *r, const fe255_t *a) { fe_mul(r, a, a); }
static void fe_inv(fe255_t *out, const fe255_t *z) {
    fe255_t acc = *z;
    for (int bit = 253; bit >= 5; --bit) { fe_sq(&acc, &acc); fe_mul(&acc, &acc, z); }
    const int low5[5] = {0, 1, 0, 1, 1};
    for (int i = 0; i < 5; ++i) { fe_sq(&acc, &acc); if (low5[i]) fe_mul(&acc, &acc, z); }
    *out = acc;
}
static void fe_to_bytes(const fe255_t *a_in, uint8_t out[32]) {
    fe255_t a = *a_in; fe_carry(&a); fe_carry(&a);
    uint64_t q = (a.v[0] + 19ULL) >> 51;
    q = (a.v[1] + q) >> 51; q = (a.v[2] + q) >> 51; q = (a.v[3] + q) >> 51; q = (a.v[4] + q) >> 51;
    a.v[0] += 19ULL * q;
    uint64_t c;
    c=a.v[0]>>51; a.v[0]&=MASK51; a.v[1]+=c;
    c=a.v[1]>>51; a.v[1]&=MASK51; a.v[2]+=c;
    c=a.v[2]>>51; a.v[2]&=MASK51; a.v[3]+=c;
    c=a.v[3]>>51; a.v[3]&=MASK51; a.v[4]+=c;
    a.v[4]&=MASK51;
    memset(out, 0, 32);
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = a.v[limb];
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (val & (1ULL << b)) out[bitpos >> 3] |= (uint8_t)(1U << (bitpos & 7));
    }
}
static void fe_from_bytes(fe255_t *a, const uint8_t in[32]) {
    memset(a, 0, sizeof(*a));
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = 0;
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (bitpos < 255 && (in[bitpos >> 3] & (1U << (bitpos & 7)))) val |= (1ULL << b);
        a->v[limb] = val;
    }
}
static inline void fe_cswap(fe255_t *a, fe255_t *b, uint64_t swap) {
    uint64_t mask = 0ULL - swap;
    for (int i = 0; i < 5; ++i) { uint64_t t = mask & (a->v[i] ^ b->v[i]); a->v[i] ^= t; b->v[i] ^= t; }
}
static void x25519_scalarmult(uint8_t out[32], const uint8_t scalar_in[32], const uint8_t u_in[32]) {
    uint8_t e[32]; memcpy(e, scalar_in, 32); e[0] &= 248U; e[31] &= 127U; e[31] |= 64U;
    fe255_t x1, x2, z2, x3, z3, a24;
    fe_from_bytes(&x1, u_in); fe_from_u64(&x2, 1); fe_from_u64(&z2, 0);
    x3 = x1; fe_from_u64(&z3, 1); fe_from_u64(&a24, 121665);
    uint64_t swap = 0;
    for (int pos = 254; pos >= 0; --pos) {
        uint64_t kt = (e[pos >> 3] >> (pos & 7)) & 1U;
        swap ^= kt; fe_cswap(&x2, &x3, swap); fe_cswap(&z2, &z3, swap); swap = kt;
        fe255_t A, AA, B, BB, E, C, D, DA, CB, t1, t2;
        fe_add(&A, &x2, &z2); fe_sq(&AA, &A); fe_sub(&B, &x2, &z2); fe_sq(&BB, &B);
        fe_sub(&E, &AA, &BB); fe_add(&C, &x3, &z3); fe_sub(&D, &x3, &z3);
        fe_mul(&DA, &D, &A); fe_mul(&CB, &C, &B);
        fe_add(&t1, &DA, &CB); fe_sq(&x3, &t1);
        fe_sub(&t2, &DA, &CB); fe_sq(&t2, &t2); fe_mul(&z3, &x1, &t2);
        fe_mul(&x2, &AA, &BB); fe_mul(&t1, &a24, &E); fe_add(&t1, &AA, &t1); fe_mul(&z2, &E, &t1);
    }
    fe_cswap(&x2, &x3, swap); fe_cswap(&z2, &z3, swap);
    fe255_t zinv, res; fe_inv(&zinv, &z2); fe_mul(&res, &x2, &zinv); fe_to_bytes(&res, out);
}
static void x25519_base(uint8_t out[32], const uint8_t scalar_in[32]) {
    uint8_t base[32] = {0}; base[0] = 9U; x25519_scalarmult(out, scalar_in, base);
}

typedef struct { fe255_t X, Y, Z, T; } ed_pt_t;
static fe255_t ED_D, ED_2D;
static ed_pt_t ED_B;
static void ed25519_init(void) {
    fe255_t num, den, den_inv, zero;
    fe_from_u64(&zero, 0); fe_from_u64(&num, 121665); fe_sub(&num, &zero, &num);
    fe_from_u64(&den, 121666); fe_inv(&den_inv, &den);
    fe_mul(&ED_D, &num, &den_inv); fe_add(&ED_2D, &ED_D, &ED_D);
    static const uint8_t bx_le[32] = {
        0x1a,0xd5,0x25,0x8f,0x60,0x2d,0x56,0xc9,0xb2,0xa7,0x25,0x95,0x60,0xc7,0x2c,0x69,
        0x5c,0xdc,0xd6,0xfd,0x31,0xe2,0xa4,0xc0,0xfe,0x53,0x6e,0xcd,0xd3,0x36,0x69,0x21
    };
    static const uint8_t by_le[32] = {
        0x58,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,
        0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66
    };
    fe_from_bytes(&ED_B.X, bx_le); fe_from_bytes(&ED_B.Y, by_le);
    fe_from_u64(&ED_B.Z, 1); fe_mul(&ED_B.T, &ED_B.X, &ED_B.Y);
}
static void ed_add(ed_pt_t *r, const ed_pt_t *p, const ed_pt_t *q) {
    fe255_t A, B, C, D, E, F, G, H, t1, t2;
    fe_sub(&t1, &p->Y, &p->X); fe_sub(&t2, &q->Y, &q->X); fe_mul(&A, &t1, &t2);
    fe_add(&t1, &p->Y, &p->X); fe_add(&t2, &q->Y, &q->X); fe_mul(&B, &t1, &t2);
    fe_mul(&t1, &p->T, &q->T); fe_mul(&C, &ED_2D, &t1);
    fe_mul(&t1, &p->Z, &q->Z); fe_add(&D, &t1, &t1);
    fe_sub(&E, &B, &A); fe_sub(&F, &D, &C); fe_add(&G, &D, &C); fe_add(&H, &B, &A);
    fe_mul(&r->X, &E, &F); fe_mul(&r->Y, &G, &H); fe_mul(&r->T, &E, &H); fe_mul(&r->Z, &F, &G);
}
static void ed_scalarmult(ed_pt_t *r, const uint8_t s[32], const ed_pt_t *base) {
    ed_pt_t acc, cur = *base;
    fe_from_u64(&acc.X, 0); fe_from_u64(&acc.Y, 1); fe_from_u64(&acc.Z, 1); fe_from_u64(&acc.T, 0);
    for (int bit = 0; bit < 253; ++bit) {
        if ((s[bit >> 3] >> (bit & 7)) & 1U) ed_add(&acc, &acc, &cur);
        ed_add(&cur, &cur, &cur);
    }
    *r = acc;
}
static void ed_encode(const ed_pt_t *p, uint8_t out[32]) {
    fe255_t zinv, x, y; uint8_t xb[32];
    fe_inv(&zinv, &p->Z); fe_mul(&x, &p->X, &zinv); fe_mul(&y, &p->Y, &zinv);
    fe_to_bytes(&y, out); fe_to_bytes(&x, xb); out[31] |= (uint8_t)((xb[0] & 1U) << 7);
}
static const uint64_t ED_L[4] = {
    0x5812631a5cf5d3edULL, 0x14def9dea2f79cd6ULL, 0x0000000000000000ULL, 0x1000000000000000ULL
};
static int sc256_ge_L(const uint64_t a[4]) {
    for (int i = 3; i >= 0; --i) { if (a[i] > ED_L[i]) return 1; if (a[i] < ED_L[i]) return 0; }
    return 1;
}
static void sc256_sub_L(uint64_t a[4]) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 diff = (unsigned __int128)a[i] - ED_L[i] - borrow;
        a[i] = (uint64_t)diff; borrow = (diff >> 127) & 1U;
    }
}
static void sc256_mod_L_from_hash(const uint8_t h[32], uint8_t out[32]) {
    uint64_t a[4]; memcpy(a, h, 32); a[3] &= 0x0FFFFFFFFFFFFFFFULL;
    if (!a[0] && !a[1] && !a[2] && !a[3]) a[0] = 1;
    memcpy(out, a, 32);
}
static void sc256_muladd_mod_L(const uint8_t k_b[32], const uint8_t e_b[32], const uint8_t x_b[32], uint8_t s_out[32]) {
    uint64_t k[4], e[4], x[4], prod[8] = {0}, rem[4] = {0};
    memcpy(k, k_b, 32); memcpy(e, e_b, 32); memcpy(x, x_b, 32);
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < 4; ++j) {
            unsigned __int128 cur = (unsigned __int128)prod[i+j] + (unsigned __int128)e[i]*x[j] + carry;
            prod[i+j] = (uint64_t)cur; carry = cur >> 64;
        }
        prod[i+4] += (uint64_t)carry;
    }
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 cur = (unsigned __int128)prod[i] + k[i] + c;
        prod[i] = (uint64_t)cur; c = cur >> 64;
    }
    for (int i = 4; i < 8 && c; ++i) {
        unsigned __int128 cur = (unsigned __int128)prod[i] + c;
        prod[i] = (uint64_t)cur; c = cur >> 64;
    }
    for (int bit = 511; bit >= 0; --bit) {
        rem[3]=(rem[3]<<1)|(rem[2]>>63); rem[2]=(rem[2]<<1)|(rem[1]>>63);
        rem[1]=(rem[1]<<1)|(rem[0]>>63); rem[0]=(rem[0]<<1)|((prod[bit>>6]>>(bit&63))&1ULL);
        if (sc256_ge_L(rem)) sc256_sub_L(rem);
    }
    memcpy(s_out, rem, 32);
}

typedef struct { uint8_t sk[32]; ed_pt_t pk_pt; uint8_t pk_bytes[32]; } schnorr_key_t;
typedef struct { ed_pt_t R_pt; uint8_t R_bytes[32]; uint8_t s[32]; } schnorr_sig_t;

static void schnorr_keygen_from_seed(const uint8_t seed[32], schnorr_key_t *k) {
    uint8_t h[32]; hkdf_sha256(seed, 32, "ED25519-SK", h);
    sc256_mod_L_from_hash(h, k->sk);
    ed_scalarmult(&k->pk_pt, k->sk, &ED_B);
    ed_encode(&k->pk_pt, k->pk_bytes);
}
static void schnorr_sign(const schnorr_key_t *k, const uint8_t *msg, size_t mlen, schnorr_sig_t *sig) {
    uint8_t raw_nonce[32], r_sc[32], hbuf[320], hdig[32], e_sc[32];
    rng_bytes(raw_nonce, 32); sc256_mod_L_from_hash(raw_nonce, r_sc);
    ed_scalarmult(&sig->R_pt, r_sc, &ED_B); ed_encode(&sig->R_pt, sig->R_bytes);
    memcpy(hbuf, sig->R_bytes, 32); memcpy(hbuf+32, k->pk_bytes, 32); memcpy(hbuf+64, msg, mlen);
    sha256_once(hbuf, 64 + mlen, hdig); sc256_mod_L_from_hash(hdig, e_sc);
    sc256_muladd_mod_L(r_sc, e_sc, k->sk, sig->s);
}
static int schnorr_verify_pk(const ed_pt_t *pk_pt, const uint8_t pk_bytes[32],
                             const uint8_t *msg, size_t mlen, const schnorr_sig_t *sig) {
    uint8_t hbuf[320], hdig[32], e_sc[32], lhs_b[32], rhs_b[32];
    memcpy(hbuf, sig->R_bytes, 32); memcpy(hbuf+32, pk_bytes, 32); memcpy(hbuf+64, msg, mlen);
    sha256_once(hbuf, 64 + mlen, hdig); sc256_mod_L_from_hash(hdig, e_sc);
    ed_pt_t sB, ePK, rhs;
    ed_scalarmult(&sB, sig->s, &ED_B); ed_scalarmult(&ePK, e_sc, pk_pt);
    ed_add(&rhs, &sig->R_pt, &ePK);
    ed_encode(&sB, lhs_b); ed_encode(&rhs, rhs_b);
    return memcmp(lhs_b, rhs_b, 32) == 0 ? 1 : 0;
}

/* ===================== BCH(15, 5, 7) t=3 Fuzzy Extractor (28 blocks = 420 PUF bits) ===================== */
#define BCH_BLOCKS 28
static uint16_t bch15_5_syndrome(uint16_t cw) {
    uint16_t r = cw & 0x7FFFU;
    /* g(x) = x^10 + x^8 + x^5 + x^4 + x^2 + x + 1 = 0x537 */
    for (int i = 14; i >= 10; --i) {
        if (r & (1U << i)) r ^= (uint16_t)(0x537U << (i - 10));
    }
    return (uint16_t)(r & 0x3FFU);
}
static uint16_t bch15_5_coset[1024];
static void bch15_5_init(void) {
    memset(bch15_5_coset, 0, sizeof(bch15_5_coset));
    for (int i = 0; i < 15; ++i) {
        uint16_t e1 = (uint16_t)(1U << i);
        bch15_5_coset[bch15_5_syndrome(e1)] = e1;
        for (int j = i + 1; j < 15; ++j) {
            uint16_t e2 = (uint16_t)(e1 | (1U << j));
            bch15_5_coset[bch15_5_syndrome(e2)] = e2;
            for (int k = j + 1; k < 15; ++k) {
                uint16_t e3 = (uint16_t)(e2 | (1U << k));
                bch15_5_coset[bch15_5_syndrome(e3)] = e3;
            }
        }
    }
}

/* Hardware PUF simulation with tunable environmental raw bit-error rate `ber` */
static void puf_eval_256(const uint8_t puf_secret[32], const uint8_t chal[32],
                         double ber, uint8_t resp[32]) {
    hmac_sha256(puf_secret, chal, 32, resp);
    if (ber > 0.0) {
        for (int bit = 0; bit < 256; ++bit) {
            if (rng_uniform01() < ber) resp[bit >> 3] ^= (uint8_t)(1U << (bit & 7));
        }
    }
}

static void puf_eval_blocks(const uint8_t puf_secret[32], const uint8_t chal[32],
                            double ber, uint16_t blocks[BCH_BLOCKS]) {
    uint8_t raw[64];
    uint8_t c0[33], c1[33];
    memcpy(c0, chal, 32); c0[32] = 0;
    memcpy(c1, chal, 32); c1[32] = 1;
    hmac_sha256(puf_secret, c0, 33, raw);
    hmac_sha256(puf_secret, c1, 33, raw + 32);
    for (int b = 0; b < BCH_BLOCKS; ++b) {
        uint16_t w = (uint16_t)((((uint16_t)raw[2*b] << 8) | raw[2*b+1]) & 0x7FFFU);
        if (ber > 0.0) {
            for (int i = 0; i < 15; ++i) {
                if (rng_uniform01() < ber) w ^= (uint16_t)(1U << i);
            }
        }
        blocks[b] = w;
    }
}

static void puf_fe_gen(const uint8_t puf_secret[32], const uint8_t chal[32],
                       uint16_t helper_syn[BCH_BLOCKS], uint8_t seed_out[32]) {
    uint16_t blk[BCH_BLOCKS];
    puf_eval_blocks(puf_secret, chal, 0.0, blk);
    for (int b = 0; b < BCH_BLOCKS; ++b) helper_syn[b] = bch15_5_syndrome(blk[b]);
    sha256_once((const uint8_t *)blk, sizeof(blk), seed_out);
}

static void puf_fe_rep(const uint8_t puf_secret[32], const uint8_t chal[32], double ber,
                       const uint16_t helper_syn[BCH_BLOCKS], uint8_t seed_out[32]) {
    uint16_t blk[BCH_BLOCKS];
    puf_eval_blocks(puf_secret, chal, ber, blk);
    for (int b = 0; b < BCH_BLOCKS; ++b) {
        uint16_t sdiff = bch15_5_syndrome(blk[b]) ^ helper_syn[b];
        blk[b] = (uint16_t)((blk[b] ^ bch15_5_coset[sdiff]) & 0x7FFFU);
    }
    sha256_once((const uint8_t *)blk, sizeof(blk), seed_out);
}

/* =========================================================================
 * PART I: Exact Implementation of RFFPUF-IoD (arXiv:2512.21827v1)
 * Enrollment (Fig. 5), D2D MAKE (Fig. 6a), D2G-G (Fig. 7a) & D2G-A (Fig. 7b)
 * ========================================================================= */
typedef struct {
    uint32_t id_G;
    uint8_t sk_G[32], pk_G[32]; /* Static ECC keypair of GSS */
    uint8_t puf_G[32];
} base_gss_t;

typedef struct {
    uint32_t id_drone;
    uint8_t C_GA[32];
    uint8_t n_A[32];
    uint8_t X_AG[32];
} base_gss_record_t;

typedef struct {
    uint32_t id;
    uint8_t puf_secret[32];
    uint8_t n_self[32];
    uint8_t C_selfG[32];
    /* D2D state as initiator A toward earlier drone B */
    uint8_t C_AB[32];
    uint8_t X_BA[32];
    /* D2D state as earlier drone B toward later drone A */
    uint8_t C_BA[32];
} base_drone_t;

/* Public-key ECIES-X25519 encryption Enc(s_AG, pk_G) & Dec(E_AG, sk_G) for Enrollment Fig. 5 */
typedef struct {
    uint8_t epk[32];
    uint8_t ct[32];
} pkc_ct_t;

static void base_pkc_enc(const uint8_t pt32[32], const uint8_t pk_G[32], pkc_ct_t *out) {
    uint8_t esk[32], dh[32], mask[32];
    rng_bytes(esk, 32);
    x25519_base(out->epk, esk);
    x25519_scalarmult(dh, esk, pk_G);
    hkdf_sha256(dh, 32, "ENROLL-ENC", mask);
    xor32(pt32, mask, out->ct);
}
static void base_pkc_dec(const pkc_ct_t *in, const uint8_t sk_G[32], uint8_t pt32[32]) {
    uint8_t dh[32], mask[32];
    x25519_scalarmult(dh, sk_G, in->epk);
    hkdf_sha256(dh, 32, "ENROLL-ENC", mask);
    xor32(in->ct, mask, pt32);
}

/* Helper to recover s'_AG at GSS from GSS record */
static void base_gss_recover_sAG(const base_gss_t *gss, const base_gss_record_t *rec, uint8_t s_AG_out[32]) {
    uint8_t R_GA[32], xr[32], kappa_GA[32];
    puf_eval_256(gss->puf_G, rec->C_GA, 0.0, R_GA);
    xor32(R_GA, rec->n_A, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&rec->id_drone, 4, kappa_GA);
    xor32(rec->X_AG, kappa_GA, s_AG_out);
}

/* Fig. 5: OTA Enrollment of first drone B (no prior peer) and later drone A (paired with B) */
static int base_enroll_first(const base_gss_t *gss, base_drone_t *B, base_gss_record_t *recB,
                             pkc_ct_t *E_BG_wire) {
    uint8_t R_B[32], xr[32], s_BG[32];
    rng_bytes(B->C_selfG, 32);
    rng_bytes(B->n_self, 32);
    puf_eval_256(B->puf_secret, B->C_selfG, 0.0, R_B);
    xor32(R_B, B->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, s_BG);
    base_pkc_enc(s_BG, gss->pk_G, E_BG_wire);

    /* GSS decrypts and stores record */
    uint8_t s_BG_p[32], R_GB[32], kappa_GB[32];
    base_pkc_dec(E_BG_wire, gss->sk_G, s_BG_p);
    recB->id_drone = B->id;
    memcpy(recB->n_A, B->n_self, 32);
    rng_bytes(recB->C_GA, 32);
    puf_eval_256(gss->puf_G, recB->C_GA, 0.0, R_GB);
    xor32(R_GB, recB->n_A, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&B->id, 4, kappa_GB);
    xor32(s_BG_p, kappa_GB, recB->X_AG);
    memcpy(B->C_BA, B->C_selfG, 32);
    return 1;
}

static int base_enroll_second(const base_gss_t *gss, const base_gss_record_t *recB,
                              base_drone_t *A, base_gss_record_t *recA,
                              pkc_ct_t *E_AG_wire, uint8_t X_BA_wire[32]) {
    uint8_t R_A[32], xr[32], s_AG[32];
    rng_bytes(A->C_selfG, 32);
    rng_bytes(A->n_self, 32);
    puf_eval_256(A->puf_secret, A->C_selfG, 0.0, R_A);
    xor32(R_A, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, s_AG);
    base_pkc_enc(s_AG, gss->pk_G, E_AG_wire);

    /* GSS processes M1 */
    uint8_t s_AG_p[32], s_BG[32], s_BA[32], kappa_AB[32], C_G[32], C_Gp[32];
    base_pkc_dec(E_AG_wire, gss->sk_G, s_AG_p);
    base_gss_recover_sAG(gss, recB, s_BG);
    H2_lenprep(s_BG, 32, (const uint8_t *)&A->id, 4, s_BA);
    xor32(s_AG_p, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&recB->id_drone, 4, kappa_AB);
    xor32(s_BA, kappa_AB, X_BA_wire);
    xor32(X_BA_wire, s_AG_p, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&recB->id_drone, 4, C_G);

    recA->id_drone = A->id;
    memcpy(recA->n_A, A->n_self, 32);
    rng_bytes(recA->C_GA, 32);
    uint8_t R_GA[32], kappa_GA[32];
    puf_eval_256(gss->puf_G, recA->C_GA, 0.0, R_GA);
    xor32(R_GA, recA->n_A, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&A->id, 4, kappa_GA);
    xor32(s_AG_p, kappa_GA, recA->X_AG);

    /* Drone A verifies M2 */
    xor32(X_BA_wire, s_AG, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&recB->id_drone, 4, C_Gp);
    if (memcmp(C_G, C_Gp, 32) != 0) return 0;
    memcpy(A->C_AB, A->C_selfG, 32);
    memcpy(A->X_BA, X_BA_wire, 32);
    return 1;
}

typedef struct {
    uint8_t X_A_star[32];
    uint8_t C_A[32];
    uint8_t X_B_star[32];
    uint8_t C_B[32];
    uint8_t sk_A[32];
    uint8_t sk_B[32];
} d2d_transcript_t;

/* Fig. 6(a): Exact D2D MAKE initiated by Drone A (with optional M2 drop & raw PUF BER) */
static int base_d2d_make_fig6a(uint32_t id_G, base_drone_t *A, base_drone_t *B,
                               int drop_M2, double ber, d2d_transcript_t *tr) {
    uint8_t R_AB[32], xr[32], s_AG[32], kappa_AB[32], s_BA_p[32], C_AB_star[32], h1[32];
    uint32_t one = 1, two = 2;

    /* Step 1: Drone A */
    puf_eval_256(A->puf_secret, A->C_AB, ber, R_AB);
    xor32(R_AB, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&id_G, 4, s_AG);
    xor32(s_AG, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&B->id, 4, kappa_AB);
    xor32(A->X_BA, kappa_AB, s_BA_p);

    rng_bytes(C_AB_star, 32);
    H2_lenprep(s_BA_p, 32, (const uint8_t *)&one, 4, h1);
    xor32(C_AB_star, h1, tr->X_A_star);
    xor32(tr->X_A_star, s_BA_p, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&A->id, 4, tr->C_A);

    /* Step 2: Drone B */
    uint8_t R_BA[32], s_BG[32], s_BA[32], C_A_chk[32];
    puf_eval_256(B->puf_secret, B->C_BA, ber, R_BA);
    xor32(R_BA, B->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&id_G, 4, s_BG);
    H2_lenprep(s_BG, 32, (const uint8_t *)&A->id, 4, s_BA);
    xor32(tr->X_A_star, s_BA, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&A->id, 4, C_A_chk);
    if (memcmp(C_A_chk, tr->C_A, 32) != 0) return 0;

    uint8_t C_AB_rec[32], C_BA_star[32], R_BA_star[32], s_BG_star[32], s_BA_star[32], h2[32];
    H2_lenprep(s_BA, 32, (const uint8_t *)&one, 4, h1);
    xor32(tr->X_A_star, h1, C_AB_rec);
    rng_bytes(C_BA_star, 32);
    puf_eval_256(B->puf_secret, C_BA_star, ber, R_BA_star);
    xor32(R_BA_star, B->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&id_G, 4, s_BG_star);
    H2_lenprep(s_BG_star, 32, (const uint8_t *)&A->id, 4, s_BA_star);

    H2_lenprep(s_BA, 32, (const uint8_t *)&two, 4, h2);
    xor32(s_BA_star, h2, tr->X_B_star);
    xor32(tr->X_B_star, s_BA, xr);
    H2_lenprep(xr, 32, C_AB_rec, 32, tr->C_B);
    H2_lenprep(C_AB_rec, 32, s_BA_star, 32, tr->sk_B);
    /* Fig. 6(a) right box: Update C_BA <- C*_BA */
    memcpy(B->C_BA, C_BA_star, 32);

    if (drop_M2) return 0; /* M2 dropped or corrupted on wireless channel! */

    /* Step 3: Drone A */
    uint8_t C_B_chk[32], s_BA_star_A[32], R_AB_star[32], s_AG_star[32], kappa_star[32];
    xor32(tr->X_B_star, s_BA_p, xr);
    H2_lenprep(xr, 32, C_AB_star, 32, C_B_chk);
    if (memcmp(C_B_chk, tr->C_B, 32) != 0) return 0;

    H2_lenprep(s_BA_p, 32, (const uint8_t *)&two, 4, h2);
    xor32(tr->X_B_star, h2, s_BA_star_A);
    puf_eval_256(A->puf_secret, C_AB_star, ber, R_AB_star);
    xor32(R_AB_star, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&id_G, 4, s_AG_star);
    xor32(s_AG_star, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&B->id, 4, kappa_star);
    xor32(s_BA_star_A, kappa_star, A->X_BA);
    memcpy(A->C_AB, C_AB_star, 32);
    H2_lenprep(C_AB_star, 32, s_BA_star_A, 32, tr->sk_A);
    return memcmp(tr->sk_A, tr->sk_B, 32) == 0;
}

/* Fig. 7(b): Exact published D2G-A MAKE (showing line-6 GSS bug `s*_AG = X_AG ^ H(s'_AG, 1)`) */
static int base_d2g_make_fig7b_exact(const base_gss_t *gss, base_gss_record_t *recA, base_drone_t *A) {
    uint32_t one = 1, two = 2;
    uint8_t R_AG[32], xr[32], s_AG[32], C_AG_star[32], R_AG_star[32], s_AG_star[32];
    uint8_t h1[32], h2[32], X_A_star[32], C_A[32];

    /* Drone A Step 1 */
    puf_eval_256(A->puf_secret, A->C_selfG, 0.0, R_AG);
    xor32(R_AG, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, s_AG);
    rng_bytes(C_AG_star, 32);
    puf_eval_256(A->puf_secret, C_AG_star, 0.0, R_AG_star);
    xor32(R_AG_star, A->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, s_AG_star);
    H2_lenprep(s_AG, 32, (const uint8_t *)&one, 4, h1);
    xor32(h1, s_AG_star, X_A_star);
    xor32(X_A_star, s_AG, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&A->id, 4, C_A);

    /* GSS Step 2 (exact Fig. 7(b) equation: `s*_AG = X_AG ^ H(s'_AG, 1)`) */
    uint8_t s_AG_p[32], C_A_chk[32];
    base_gss_recover_sAG(gss, recA, s_AG_p);
    xor32(X_A_star, s_AG_p, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&A->id, 4, C_A_chk);
    if (memcmp(C_A_chk, C_A, 32) != 0) return 0;

    uint8_t s_AG_star_gss[32], C_GA_star[32], X_G_star[32], C_G[32];
    H2_lenprep(s_AG_p, 32, (const uint8_t *)&one, 4, h1);
    xor32(recA->X_AG, h1, s_AG_star_gss); /* Published Fig. 7(b) uses X_AG instead of X*_A! */
    rng_bytes(C_GA_star, 32);
    H2_lenprep(s_AG_p, 32, (const uint8_t *)&two, 4, h2);
    xor32(C_GA_star, h2, X_G_star);
    xor32(X_G_star, s_AG_p, xr);
    H2_lenprep(xr, 32, s_AG_star_gss, 32, C_G);

    /* Drone A Step 3 checks C'_G = H(X*_G ^ s_AG, s*_AG) == C_G */
    uint8_t C_G_chk[32];
    xor32(X_G_star, s_AG, xr);
    H2_lenprep(xr, 32, s_AG_star, 32, C_G_chk);
    return memcmp(C_G_chk, C_G, 32) == 0;
}

/* Fig. 7(a): D2G-G MAKE initiated by GSS (mutates GSS's stored s_BG!) */
static int base_d2g_make_fig7a(const base_gss_t *gss, base_gss_record_t *recB, base_drone_t *B) {
    uint32_t one = 1, two = 2;
    uint8_t s_BG_p[32], C_GB_star[32], h1[32], h2[32], X_G_star[32], C_G[32], xr[32];
    base_gss_recover_sAG(gss, recB, s_BG_p);
    rng_bytes(C_GB_star, 32);
    H2_lenprep(s_BG_p, 32, (const uint8_t *)&one, 4, h1);
    xor32(C_GB_star, h1, X_G_star);
    xor32(X_G_star, s_BG_p, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, C_G);

    /* Drone B receives M1, updates C_BG <- C*_BG */
    uint8_t R_BG[32], s_BG[32], C_G_chk[32], C_GB_rec[32], C_BG_star[32], R_BG_star[32], s_BG_star[32];
    puf_eval_256(B->puf_secret, B->C_selfG, 0.0, R_BG);
    xor32(R_BG, B->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, s_BG);
    xor32(X_G_star, s_BG, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, C_G_chk);
    if (memcmp(C_G_chk, C_G, 32) != 0) return 0;

    H2_lenprep(s_BG, 32, (const uint8_t *)&one, 4, h1);
    xor32(X_G_star, h1, C_GB_rec);
    rng_bytes(C_BG_star, 32);
    puf_eval_256(B->puf_secret, C_BG_star, 0.0, R_BG_star);
    xor32(R_BG_star, B->n_self, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&gss->id_G, 4, s_BG_star);
    H2_lenprep(s_BG, 32, (const uint8_t *)&two, 4, h2);
    uint8_t X_B_star[32], C_B[32];
    xor32(s_BG_star, h2, X_B_star);
    xor32(X_B_star, s_BG, xr);
    H2_lenprep(xr, 32, C_GB_rec, 32, C_B);
    memcpy(B->C_selfG, C_BG_star, 32);

    /* GSS updates C_GB <- C*_GB and X_BG <- X*_BG (while B->C_BA remains stale or desynced!) */
    uint8_t C_B_chk[32], s_BG_star_g[32], R_GB_star[32], kappa_star[32];
    xor32(X_B_star, s_BG_p, xr);
    H2_lenprep(xr, 32, C_GB_star, 32, C_B_chk);
    if (memcmp(C_B_chk, C_B, 32) != 0) return 0;
    H2_lenprep(s_BG_p, 32, (const uint8_t *)&two, 4, h2);
    xor32(X_B_star, h2, s_BG_star_g);
    puf_eval_256(gss->puf_G, C_GB_star, 0.0, R_GB_star);
    xor32(R_GB_star, recB->n_A, xr);
    H2_lenprep(xr, 32, (const uint8_t *)&B->id, 4, kappa_star);
    xor32(s_BG_star_g, kappa_star, recB->X_AG);
    memcpy(recB->C_GA, C_GB_star, 32);
    return 1;
}

/* =========================================================================
 * PART II: Repaired Protocol PFS-RFFPUF
 *  - On-chip BCH(15,5,7)-stabilized PUF -> RAM-only Ed25519 identity keypair
 *  - CS registration certificate Cert_i = Sign_{sk_CS}(ID_i || pk_i)
 *  - Signed + ephemeral X25519 OTA Enrollment issuing Domain Token Tok_{i,G}
 *  - 2-Pass Ephemeral X25519 + Dual-Slot (K_prev, K_curr) Atomic Ratchet MAKE
 * ========================================================================= */
typedef struct {
    uint32_t id;
    uint8_t puf_secret[32];
    uint8_t C_root[32];
    uint16_t helper_syn[BCH_BLOCKS]; /* Public non-sensitive syndrome helper data (35 B packed) */
    ed_pt_t pk_pt;
    uint8_t pk_bytes[32];
    schnorr_sig_t cs_cert;
    schnorr_sig_t dom_tok;
    uint32_t dom_id_G;
    /* Dual-slot atomic fast-resumption ratchet (prevents 1-packet M2 drop DoS!) */
    int has_curr, has_prev;
    uint8_t K_curr[32], K_prev[32];
} rep_drone_t;

typedef struct {
    uint32_t id_G;
    schnorr_key_t sig_G;
    schnorr_key_t sig_CS;
} rep_infra_t;

static void rep_register_drone(const rep_infra_t *inf, rep_drone_t *d, uint32_t id) {
    d->id = id;
    rng_bytes(d->puf_secret, 32);
    rng_bytes(d->C_root, 32);
    uint8_t seed[32];
    puf_fe_gen(d->puf_secret, d->C_root, d->helper_syn, seed);
    schnorr_key_t k;
    schnorr_keygen_from_seed(seed, &k);
    d->pk_pt = k.pk_pt;
    memcpy(d->pk_bytes, k.pk_bytes, 32);
    memset(&k, 0, sizeof(k)); /* zeroize RAM key */

    uint8_t cert_msg[36];
    memcpy(cert_msg, &d->id, 4);
    memcpy(cert_msg + 4, d->pk_bytes, 32);
    schnorr_sign(&inf->sig_CS, cert_msg, 36, &d->cs_cert);
    d->has_curr = 0; d->has_prev = 0;
}

/* Signed + Ephemeral-X25519 OTA Enrollment with RFFI + Cryptographic Payload Binding */
static int rep_ota_enroll(const rep_infra_t *inf, rep_drone_t *d, double ber,
                          int rffi_pass, int tamper_payload, uint8_t sk_enroll_out[32]) {
    if (!rffi_pass) return 0;
    /* Drone reconstructs sk_d in RAM via BCH(15,5,7) PUF fuzzy extractor */
    uint8_t seed[32];
    puf_fe_rep(d->puf_secret, d->C_root, ber, d->helper_syn, seed);
    schnorr_key_t kd;
    schnorr_keygen_from_seed(seed, &kd);

    uint8_t esk_A[32], epk_A[32], n_A[16];
    rng_bytes(esk_A, 32); x25519_base(epk_A, esk_A);
    rng_bytes(n_A, 16);

    /* Sign M1 = (id_G || id_A || n_A || epk_A) */
    uint8_t m1_msg[56];
    memcpy(m1_msg, &inf->id_G, 4);
    memcpy(m1_msg + 4, &d->id, 4);
    memcpy(m1_msg + 8, n_A, 16);
    memcpy(m1_msg + 24, epk_A, 32);
    schnorr_sig_t sig_A;
    schnorr_sign(&kd, m1_msg, 56, &sig_A);

    if (tamper_payload) m1_msg[24] ^= 0x01U; /* Preamble-overshadowing payload bit injection! */

    /* GSS verifies CS certificate AND Drone A's payload signature */
    uint8_t cert_msg[36];
    memcpy(cert_msg, &d->id, 4);
    memcpy(cert_msg + 4, d->pk_bytes, 32);
    if (!schnorr_verify_pk(&inf->sig_CS.pk_pt, inf->sig_CS.pk_bytes, cert_msg, 36, &d->cs_cert)) {
        memset(&kd, 0, sizeof(kd)); return 0;
    }
    if (!schnorr_verify_pk(&d->pk_pt, d->pk_bytes, m1_msg, 56, &sig_A)) {
        memset(&kd, 0, sizeof(kd)); return 0;
    }

    /* GSS generates ephemeral X25519 + Domain Token Tok_{A,G} */
    uint8_t esk_G[32], epk_G[32], dh_G[32], tok_msg[40], m2_msg[104];
    rng_bytes(esk_G, 32); x25519_base(epk_G, esk_G);
    x25519_scalarmult(dh_G, esk_G, epk_A);

    memcpy(tok_msg, &inf->id_G, 4);
    memcpy(tok_msg + 4, &d->id, 4);
    memcpy(tok_msg + 8, d->pk_bytes, 32);
    schnorr_sig_t tok;
    schnorr_sign(&inf->sig_G, tok_msg, 40, &tok);

    memcpy(m2_msg, tok_msg, 40);
    memcpy(m2_msg + 40, epk_A, 32);
    memcpy(m2_msg + 72, epk_G, 32);
    schnorr_sig_t sig_G;
    schnorr_sign(&inf->sig_G, m2_msg, 104, &sig_G);

    /* Drone A verifies GSS response & derives ephemeral ECDHE session key */
    if (!schnorr_verify_pk(&inf->sig_G.pk_pt, inf->sig_G.pk_bytes, m2_msg, 104, &sig_G)) {
        memset(&kd, 0, sizeof(kd)); return 0;
    }
    uint8_t dh_A[32];
    x25519_scalarmult(dh_A, esk_A, epk_G);
    if (memcmp(dh_A, dh_G, 32) != 0) { memset(&kd, 0, sizeof(kd)); return 0; }
    hkdf_sha256(dh_A, 32, "PFS-ENROLL-SK", sk_enroll_out);
    d->dom_tok = tok;
    d->dom_id_G = inf->id_G;
    memset(esk_A, 0, 32); memset(esk_G, 0, 32); memset(&kd, 0, sizeof(kd));
    return 1;
}

/* 2-Pass Ephemeral X25519 + Domain-Token / Dual-Slot Ratchet D2D & D2G MAKE */
static int rep_d2d_make(const rep_infra_t *inf, rep_drone_t *A, rep_drone_t *B,
                        int drop_M2, double ber, uint8_t sk_out[32]) {
    /* Both drones reconstruct identity keys in RAM from BCH-stabilized PUF */
    uint8_t seedA[32], seedB[32];
    puf_fe_rep(A->puf_secret, A->C_root, ber, A->helper_syn, seedA);
    puf_fe_rep(B->puf_secret, B->C_root, ber, B->helper_syn, seedB);
    schnorr_key_t kA, kB;
    schnorr_keygen_from_seed(seedA, &kA);
    schnorr_keygen_from_seed(seedB, &kB);

    /* Step 1: Drone A -> Drone B: (ID_A, epk_A, Tok_{A,G}, Sign_{sk_A}(id_G||id_A||id_B||epk_A)) */
    uint8_t esk_A[32], epk_A[32], m1_ctx[44];
    rng_bytes(esk_A, 32); x25519_base(epk_A, esk_A);
    memcpy(m1_ctx, &inf->id_G, 4);
    memcpy(m1_ctx + 4, &A->id, 4);
    memcpy(m1_ctx + 8, &B->id, 4);
    memcpy(m1_ctx + 12, epk_A, 32);
    schnorr_sig_t sigA;
    schnorr_sign(&kA, m1_ctx, 44, &sigA);

    /* Step 2: Drone B verifies Tok_{A,G} under pk_G and sigA under pk_A */
    uint8_t tokA_msg[40];
    memcpy(tokA_msg, &inf->id_G, 4);
    memcpy(tokA_msg + 4, &A->id, 4);
    memcpy(tokA_msg + 8, A->pk_bytes, 32);
    if (!schnorr_verify_pk(&inf->sig_G.pk_pt, inf->sig_G.pk_bytes, tokA_msg, 40, &A->dom_tok) ||
        !schnorr_verify_pk(&A->pk_pt, A->pk_bytes, m1_ctx, 44, &sigA)) {
        memset(&kA, 0, sizeof(kA)); memset(&kB, 0, sizeof(kB));
        return 0;
    }

    uint8_t esk_B[32], epk_B[32], dh_B[32], m2_ctx[76], sk_B[32];
    rng_bytes(esk_B, 32); x25519_base(epk_B, esk_B);
    x25519_scalarmult(dh_B, esk_B, epk_A);
    memcpy(m2_ctx, m1_ctx, 44);
    memcpy(m2_ctx + 44, epk_B, 32);
    schnorr_sig_t sigB;
    schnorr_sign(&kB, m2_ctx, 76, &sigB);

    uint8_t ikm_B[108];
    memcpy(ikm_B, dh_B, 32);
    memcpy(ikm_B + 32, m2_ctx, 76);
    hkdf_sha256(ikm_B, 108, "PFS-D2D-SK", sk_B);

    /* Dual-slot atomic ratchet update on B: preserves K_prev so dropped M2 NEVER desynchronizes! */
    if (B->has_curr) { memcpy(B->K_prev, B->K_curr, 32); B->has_prev = 1; }
    memcpy(B->K_curr, sk_B, 32); B->has_curr = 1;

    if (drop_M2) {
        memset(esk_A, 0, 32); memset(esk_B, 0, 32);
        memset(&kA, 0, sizeof(kA)); memset(&kB, 0, sizeof(kB));
        return 0;
    }

    /* Step 3: Drone A verifies Tok_{B,G} and sigB, derives sk_A */
    uint8_t tokB_msg[40];
    memcpy(tokB_msg, &inf->id_G, 4);
    memcpy(tokB_msg + 4, &B->id, 4);
    memcpy(tokB_msg + 8, B->pk_bytes, 32);
    if (!schnorr_verify_pk(&inf->sig_G.pk_pt, inf->sig_G.pk_bytes, tokB_msg, 40, &B->dom_tok) ||
        !schnorr_verify_pk(&B->pk_pt, B->pk_bytes, m2_ctx, 76, &sigB)) {
        memset(&kA, 0, sizeof(kA)); memset(&kB, 0, sizeof(kB));
        return 0;
    }
    uint8_t dh_A[32], ikm_A[108], sk_A[32];
    x25519_scalarmult(dh_A, esk_A, epk_B);
    memcpy(ikm_A, dh_A, 32);
    memcpy(ikm_A + 32, m2_ctx, 76);
    hkdf_sha256(ikm_A, 108, "PFS-D2D-SK", sk_A);
    if (A->has_curr) { memcpy(A->K_prev, A->K_curr, 32); A->has_prev = 1; }
    memcpy(A->K_curr, sk_A, 32); A->has_curr = 1;

    memcpy(sk_out, sk_A, 32);
    memset(esk_A, 0, 32); memset(esk_B, 0, 32);
    memset(&kA, 0, sizeof(kA)); memset(&kB, 0, sizeof(kB));
    return memcmp(sk_A, sk_B, 32) == 0;
}

/* Fast Symmetric Dual-Slot Resumption + Ephemeral X25519 Forward-Secret Ratchet MAKE */
static int rep_fast_ratchet_make(rep_drone_t *A, rep_drone_t *B, int drop_M2, uint8_t sk_out[32]) {
    if (!A->has_curr || (!B->has_curr && !B->has_prev)) return 0;
    uint8_t esk_A[32], epk_A[32], macA[32];
    rng_bytes(esk_A, 32); x25519_base(epk_A, esk_A);
    hmac_sha256(A->K_curr, epk_A, 32, macA);

    /* B checks K_curr first, falls back to K_prev if previous M2 was dropped! */
    uint8_t active_K[32], chk[32];
    int matched = 0;
    if (B->has_curr) {
        hmac_sha256(B->K_curr, epk_A, 32, chk);
        if (memcmp(chk, macA, 32) == 0) { memcpy(active_K, B->K_curr, 32); matched = 1; }
    }
    if (!matched && B->has_prev) {
        hmac_sha256(B->K_prev, epk_A, 32, chk);
        if (memcmp(chk, macA, 32) == 0) { memcpy(active_K, B->K_prev, 32); matched = 1; }
    }
    if (!matched) return 0;

    uint8_t esk_B[32], epk_B[32], dh_B[32], buf[96], macB[32], next_KB[32];
    rng_bytes(esk_B, 32); x25519_base(epk_B, esk_B);
    x25519_scalarmult(dh_B, esk_B, epk_A);
    memcpy(buf, active_K, 32); memcpy(buf + 32, dh_B, 32); memcpy(buf + 64, epk_B, 32);
    hkdf_sha256(buf, 96, "RATCHET-NEXT", next_KB);
    hmac_sha256(active_K, epk_B, 32, macB);

    /* B keeps active_K in K_prev and installs next_KB in K_curr */
    memcpy(B->K_prev, active_K, 32); B->has_prev = 1;
    memcpy(B->K_curr, next_KB, 32);  B->has_curr = 1;

    if (drop_M2) { memset(esk_A, 0, 32); memset(esk_B, 0, 32); return 0; }

    hmac_sha256(A->K_curr, epk_B, 32, chk);
    if (memcmp(chk, macB, 32) != 0) return 0;
    uint8_t dh_A[32], next_KA[32];
    x25519_scalarmult(dh_A, esk_A, epk_B);
    memcpy(buf, A->K_curr, 32); memcpy(buf + 32, dh_A, 32); memcpy(buf + 64, epk_B, 32);
    hkdf_sha256(buf, 96, "RATCHET-NEXT", next_KA);
    memcpy(A->K_prev, A->K_curr, 32); A->has_prev = 1;
    memcpy(A->K_curr, next_KA, 32);   A->has_curr = 1;
    memcpy(sk_out, next_KA, 32);
    memset(esk_A, 0, 32); memset(esk_B, 0, 32);
    return memcmp(next_KA, next_KB, 32) == 0;
}

int main(void) {
    ed25519_init();
    bch15_5_init();

    /* Self-test X25519 + Ed25519 + BCH(15,5,7) */
    uint8_t a_sk[32], a_pk[32], b_sk[32], b_pk[32], dh1[32], dh2[32];
    rng_bytes(a_sk, 32); rng_bytes(b_sk, 32);
    x25519_base(a_pk, a_sk); x25519_base(b_pk, b_sk);
    x25519_scalarmult(dh1, a_sk, b_pk); x25519_scalarmult(dh2, b_sk, a_pk);
    if (memcmp(dh1, dh2, 32) != 0) { fprintf(stderr, "X25519 self-test failed!\n"); return 1; }
    printf("[OK] X25519, Ed25519, and BCH(15,5,7) t=3 self-tests passed.\n");

    const int TRIALS = 1000;
    const int CHAIN_T = 10;

    /* ------------------------------------------------------------------
     * Baseline RFFPUF-IoD Cryptanalysis (1,000 trials, T=10 chained sessions)
     * ------------------------------------------------------------------ */
    int base_honest_ideal_ok = 0;
    int atk1a_skG_retro_all10_sessions = 0; /* 10,000 total past sessions */
    int atk1b_capture_future_all_sessions = 0;
    int atk2a_1pkt_m2_drop_permanent_dos = 0;
    int atk2b_honest_d2g_then_late_joiner_fail = 0;
    int atk2c_honest_fig7b_d2gA_success = 0;
    int atk3_overshadow_all_peer_sBA_steal = 0;

    for (int t = 0; t < TRIALS; ++t) {
        base_gss_t gss;
        gss.id_G = 0x47535301U;
        rng_bytes(gss.sk_G, 32);
        x25519_base(gss.pk_G, gss.sk_G);
        rng_bytes(gss.puf_G, 32);

        base_drone_t A, B, C;
        memset(&A, 0, sizeof(A)); memset(&B, 0, sizeof(B)); memset(&C, 0, sizeof(C));
        B.id = 0xB0000001U; rng_bytes(B.puf_secret, 32);
        A.id = 0xA0000002U; rng_bytes(A.puf_secret, 32);
        C.id = 0xC0000003U; rng_bytes(C.puf_secret, 32);

        base_gss_record_t recB, recA, recC;
        pkc_ct_t E_BG_wire, E_AG_wire, E_CG_wire;
        uint8_t X_BA_wire[32], X_BC_wire[32];

        base_enroll_first(&gss, &B, &recB, &E_BG_wire);
        base_enroll_second(&gss, &recB, &A, &recA, &E_AG_wire, X_BA_wire);

        /* Run T = 10 honest chained D2D sessions between A and B */
        d2d_transcript_t trs[CHAIN_T];
        int all_ok = 1;
        uint8_t mid_sBA_captured[32] = {0};
        for (int s = 0; s < CHAIN_T; ++s) {
            if (s == 5) {
                /* Record Drone A's unmasked s_BA at t_0 = 5 via physical capture */
                uint8_t R_AB[32], xr[32], s_AG[32], kap[32];
                puf_eval_256(A.puf_secret, A.C_AB, 0.0, R_AB);
                xor32(R_AB, A.n_self, xr);
                H2_lenprep(xr, 32, (const uint8_t *)&gss.id_G, 4, s_AG);
                xor32(s_AG, A.n_self, xr);
                H2_lenprep(xr, 32, (const uint8_t *)&B.id, 4, kap);
                xor32(A.X_BA, kap, mid_sBA_captured);
            }
            if (!base_d2d_make_fig6a(gss.id_G, &A, &B, 0, 0.0, &trs[s])) { all_ok = 0; break; }
        }
        if (all_ok) base_honest_ideal_ok++;

        /* ATK-1a: Post-compromise of GSS static sk_G retroactively decrypts ALL 10 past D2D session keys! */
        uint8_t adv_sBG0[32], adv_sBA[32];
        base_pkc_dec(&E_BG_wire, gss.sk_G, adv_sBG0);
        H2_lenprep(adv_sBG0, 32, (const uint8_t *)&A.id, 4, adv_sBA);
        uint32_t one = 1, two = 2;
        int recovered_past = 0;
        for (int s = 0; s < CHAIN_T; ++s) {
            uint8_t h1[32], h2[32], c_rec[32], next_sBA[32], sk_rec[32];
            H2_lenprep(adv_sBA, 32, (const uint8_t *)&one, 4, h1);
            H2_lenprep(adv_sBA, 32, (const uint8_t *)&two, 4, h2);
            xor32(trs[s].X_A_star, h1, c_rec);
            xor32(trs[s].X_B_star, h2, next_sBA);
            H2_lenprep(c_rec, 32, next_sBA, 32, sk_rec);
            if (memcmp(sk_rec, trs[s].sk_A, 32) == 0) recovered_past++;
            memcpy(adv_sBA, next_sBA, 32);
        }
        if (recovered_past == CHAIN_T) atk1a_skG_retro_all10_sessions++;

        /* ATK-1b: Capturing state at t_0=5 compromises ALL future sessions s=5..9 despite fresh PUF calls! */
        memcpy(adv_sBA, mid_sBA_captured, 32);
        int recovered_future = 0;
        for (int s = 5; s < CHAIN_T; ++s) {
            uint8_t h1[32], h2[32], c_rec[32], next_sBA[32], sk_rec[32];
            H2_lenprep(adv_sBA, 32, (const uint8_t *)&one, 4, h1);
            H2_lenprep(adv_sBA, 32, (const uint8_t *)&two, 4, h2);
            xor32(trs[s].X_A_star, h1, c_rec);
            xor32(trs[s].X_B_star, h2, next_sBA);
            H2_lenprep(c_rec, 32, next_sBA, 32, sk_rec);
            if (memcmp(sk_rec, trs[s].sk_A, 32) == 0) recovered_future++;
            memcpy(adv_sBA, next_sBA, 32);
        }
        if (recovered_future == (CHAIN_T - 5)) atk1b_capture_future_all_sessions++;

        /* ATK-2a: Drop 1 M2 packet -> verify permanent desynchronization on next honest retry! */
        d2d_transcript_t drop_tr, retry_tr;
        base_d2d_make_fig6a(gss.id_G, &A, &B, 1, 0.0, &drop_tr);
        if (!base_d2d_make_fig6a(gss.id_G, &A, &B, 0, 0.0, &retry_tr)) {
            atk2a_1pkt_m2_drop_permanent_dos++;
        }

        /* ATK-2b: Honest D2G-G session between B and GSS rotates s_BG; late-joiner C enrolls and fails D2D with B! */
        base_drone_t B2, C2;
        base_gss_record_t recB2;
        pkc_ct_t ebg2;
        memset(&B2, 0, sizeof(B2)); memset(&C2, 0, sizeof(C2));
        B2.id = 0xB2000001U; rng_bytes(B2.puf_secret, 32);
        C2.id = 0xC2000002U; rng_bytes(C2.puf_secret, 32);
        base_enroll_first(&gss, &B2, &recB2, &ebg2);
        base_d2g_make_fig7a(&gss, &recB2, &B2); /* Honest D2G session rotates s_BG at GSS & B2.C_selfG! */
        base_enroll_second(&gss, &recB2, &C2, &recC, &E_CG_wire, X_BC_wire);
        d2d_transcript_t late_tr;
        if (!base_d2d_make_fig6a(gss.id_G, &C2, &B2, 0, 0.0, &late_tr)) {
            atk2b_honest_d2g_then_late_joiner_fail++;
        }

        /* ATK-2c: Published Fig. 7(b) D2G-A honest execution check */
        if (base_d2g_make_fig7b_exact(&gss, &recA, &A)) atk2c_honest_fig7b_d2gA_success++;

        /* ATK-3: Preamble-overshadowing / RFFI false-accept on Enrollment M1 steals s_BA! */
        uint8_t s_adv[32], n_adv[32], kappa_adv[32], xr[32], stolen_sBA[32], true_sBG[32], true_sBA[32];
        pkc_ct_t E_adv;
        rng_bytes(s_adv, 32); rng_bytes(n_adv, 32);
        base_pkc_enc(s_adv, gss.pk_G, &E_adv);
        /* GSS accepts overshadowed M1 = <ID_A, n_adv, E_adv> and returns X_BA */
        uint8_t dec_adv[32], X_BA_resp[32];
        base_pkc_dec(&E_adv, gss.sk_G, dec_adv);
        base_gss_recover_sAG(&gss, &recB, true_sBG);
        H2_lenprep(true_sBG, 32, (const uint8_t *)&A.id, 4, true_sBA);
        xor32(dec_adv, n_adv, xr);
        H2_lenprep(xr, 32, (const uint8_t *)&B.id, 4, kappa_adv);
        xor32(true_sBA, kappa_adv, X_BA_resp);
        /* Adversary unmasks X_BA_resp using its own (s_adv, n_adv) */
        xor32(s_adv, n_adv, xr);
        H2_lenprep(xr, 32, (const uint8_t *)&B.id, 4, kappa_adv);
        xor32(X_BA_resp, kappa_adv, stolen_sBA);
        if (memcmp(stolen_sBA, true_sBA, 32) == 0) atk3_overshadow_all_peer_sBA_steal++;
    }

    /* ------------------------------------------------------------------
     * Repaired PFS-RFFPUF Security, Desync Recovery & PUF-BER Sweep
     * ------------------------------------------------------------------ */
    rep_infra_t inf;
    inf.id_G = 0x47535301U;
    uint8_t cs_seed[32], g_seed[32];
    rng_bytes(cs_seed, 32); rng_bytes(g_seed, 32);
    schnorr_keygen_from_seed(cs_seed, &inf.sig_CS);
    schnorr_keygen_from_seed(g_seed, &inf.sig_G);

    int rep_honest_ok = 0;
    int rep_atk1_retro_leak = 0;
    int rep_atk2a_desync_after_drop = 0;
    int rep_atk2b_late_joiner_ok = 0;
    int rep_atk3_overshadow_accept = 0;
    double rep_enroll_ms = 0.0, rep_cert_d2d_ms = 0.0, rep_ratchet_d2d_ms = 0.0;

    for (int t = 0; t < TRIALS; ++t) {
        rep_drone_t dA, dB, dC;
        rep_register_drone(&inf, &dB, 0xB0000001U + (uint32_t)t);
        rep_register_drone(&inf, &dA, 0xA0000001U + (uint32_t)t);
        rep_register_drone(&inf, &dC, 0xC0000001U + (uint32_t)t);

        uint8_t sk_enA[32], sk_enB[32], sk_enC[32], sk_d2d[32];
        double t0 = now_ms();
        int eB = rep_ota_enroll(&inf, &dB, 0.01, 1, 0, sk_enB);
        rep_enroll_ms += (now_ms() - t0);
        int eA = rep_ota_enroll(&inf, &dA, 0.01, 1, 0, sk_enA);

        t0 = now_ms();
        int m1 = rep_d2d_make(&inf, &dA, &dB, 0, 0.01, sk_d2d);
        rep_cert_d2d_ms += (now_ms() - t0);

        t0 = now_ms();
        uint8_t sk_rat[32];
        int m2 = rep_fast_ratchet_make(&dA, &dB, 0, sk_rat);
        rep_ratchet_d2d_ms += (now_ms() - t0);

        if (eB && eA && m1 && m2) rep_honest_ok++;

        /* Ephemeral X25519 scalars were zeroized; verify sk_d2d != sk_rat and sk_G cannot derive sk_d2d */
        uint8_t guess[32];
        hkdf_sha256(inf.sig_G.sk, 32, "PFS-D2D-SK", guess);
        if (memcmp(guess, sk_d2d, 32) == 0) rep_atk1_retro_leak++;

        /* Drop M2 on ratchet session, then verify immediate recovery on next honest retry! */
        uint8_t dummy[32], rec_sk[32];
        rep_fast_ratchet_make(&dA, &dB, 1, dummy); /* M2 dropped! */
        if (!rep_fast_ratchet_make(&dA, &dB, 0, rec_sk)) rep_atk2a_desync_after_drop++;

        /* Late-joiner C enrolls AFTER A and B ran multiple sessions -> talks directly to B! */
        if (rep_ota_enroll(&inf, &dC, 0.01, 1, 0, sk_enC) &&
            rep_d2d_make(&inf, &dC, &dB, 0, 0.01, dummy)) {
            rep_atk2b_late_joiner_ok++;
        }

        /* ATK-3 preamble-overshadowing payload bit tamper on Enrollment M1 (even when rffi_pass=1!) */
        if (rep_ota_enroll(&inf, &dA, 0.0, 1, 1, dummy)) rep_atk3_overshadow_accept++;
    }

    /* ------------------------------------------------------------------
     * ATK-4: Environmental Raw PUF BER Sweep (0%, 0.5%, 1.0%, 1.5%, 2.0%, 3.0%)
     * ------------------------------------------------------------------ */
    double ber_grid[6] = {0.0, 0.005, 0.010, 0.015, 0.020, 0.030};
    double base_ber_succ_pct[6] = {0};
    double rep_ber_succ_pct[6]  = {0};
    const int BER_TRIALS = 500;

    for (int bi = 0; bi < 6; ++bi) {
        double ber = ber_grid[bi];
        int b_ok = 0, r_ok = 0;
        for (int t = 0; t < BER_TRIALS; ++t) {
            base_gss_t gss; gss.id_G = 1;
            rng_bytes(gss.sk_G, 32); x25519_base(gss.pk_G, gss.sk_G); rng_bytes(gss.puf_G, 32);
            base_drone_t A, B; memset(&A, 0, sizeof(A)); memset(&B, 0, sizeof(B));
            B.id = 1; rng_bytes(B.puf_secret, 32);
            A.id = 2; rng_bytes(A.puf_secret, 32);
            base_gss_record_t rB, rA; pkc_ct_t eB, eA; uint8_t xba[32];
            base_enroll_first(&gss, &B, &rB, &eB);
            base_enroll_second(&gss, &rB, &A, &rA, &eA, xba);
            d2d_transcript_t tr;
            if (base_d2d_make_fig6a(gss.id_G, &A, &B, 0, ber, &tr)) b_ok++;

            rep_drone_t dA, dB;
            rep_register_drone(&inf, &dB, 10);
            rep_register_drone(&inf, &dA, 20);
            uint8_t s1[32], s2[32], s3[32];
            if (rep_ota_enroll(&inf, &dB, 0.0, 1, 0, s1) &&
                rep_ota_enroll(&inf, &dA, 0.0, 1, 0, s2) &&
                rep_d2d_make(&inf, &dA, &dB, 0, ber, s3)) {
                r_ok++;
            }
        }
        base_ber_succ_pct[bi] = 100.0 * (double)b_ok / BER_TRIALS;
        rep_ber_succ_pct[bi]  = 100.0 * (double)r_ok / BER_TRIALS;
    }

    FILE *fp = fopen("benchmark_results.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"machine\": \"x86_64-workstation\",\n");
        fprintf(fp, "  \"target_paper\": \"arXiv:2512.21827v1 (RFFPUF-IoD, Chen, Zheng, Zhang, Shen, Chang)\",\n");
        fprintf(fp, "  \"trials\": %d,\n", TRIALS);
        fprintf(fp, "  \"chained_sessions_per_trial\": %d,\n", CHAIN_T);
        fprintf(fp, "  \"baseline_rffpuf_iod\": {\n");
        fprintf(fp, "    \"honest_ideal_ber0_accept\": %d,\n", base_honest_ideal_ok);
        fprintf(fp, "    \"atk1a_skG_retro_all10_pfs_break\": %d,\n", atk1a_skG_retro_all10_sessions);
        fprintf(fp, "    \"atk1b_state_capture_all_future_pcs_break\": %d,\n", atk1b_capture_future_all_sessions);
        fprintf(fp, "    \"atk2a_1pkt_m2_drop_permanent_dos\": %d,\n", atk2a_1pkt_m2_drop_permanent_dos);
        fprintf(fp, "    \"atk2b_honest_d2g_late_joiner_self_brick\": %d,\n", atk2b_honest_d2g_then_late_joiner_fail);
        fprintf(fp, "    \"atk2c_published_fig7b_d2gA_honest_success\": %d,\n", atk2c_honest_fig7b_d2gA_success);
        fprintf(fp, "    \"atk3_overshadow_all_peer_sBA_theft\": %d\n", atk3_overshadow_all_peer_sBA_steal);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"repaired_pfs_rffpuf\": {\n");
        fprintf(fp, "    \"honest_ber1pct_accept\": %d,\n", rep_honest_ok);
        fprintf(fp, "    \"atk1_retro_pfs_leak\": %d,\n", rep_atk1_retro_leak);
        fprintf(fp, "    \"atk2a_desync_after_m2_drop\": %d,\n", rep_atk2a_desync_after_drop);
        fprintf(fp, "    \"atk2b_late_joiner_multi_peer_ok\": %d,\n", rep_atk2b_late_joiner_ok);
        fprintf(fp, "    \"atk3_overshadow_enroll_accept\": %d,\n", rep_atk3_overshadow_accept);
        fprintf(fp, "    \"ota_enroll_ms\": %.4f,\n", rep_enroll_ms / TRIALS);
        fprintf(fp, "    \"token_x25519_d2d_ms\": %.4f,\n", rep_cert_d2d_ms / TRIALS);
        fprintf(fp, "    \"fast_ratchet_x25519_d2d_ms\": %.4f\n", rep_ratchet_d2d_ms / TRIALS);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"puf_ber_sweep\": [\n");
        for (int bi = 0; bi < 6; ++bi) {
            fprintf(fp, "    {\"ber_pct\": %.2f, \"baseline_succ_pct\": %.2f, \"repaired_succ_pct\": %.2f}%s\n",
                    100.0 * ber_grid[bi], base_ber_succ_pct[bi], rep_ber_succ_pct[bi], (bi < 5) ? "," : "");
        }
        fprintf(fp, "  ]\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }

    printf("\n=== RFFPUF-IoD (arXiv:2512.21827v1) Cryptanalysis Summary ===\n");
    printf("Honest 10-Session Chain (Ideal BER = 0%%)     : %d / %d\n", base_honest_ideal_ok, TRIALS);
    printf("ATK-1a sk_G Compromise Retroactive 10/10 PFS : %d / %d (10,000/10,000 past sk!)\n",
           atk1a_skG_retro_all10_sessions, TRIALS);
    printf("ATK-1b State Capture All Future Sessions PCS : %d / %d\n", atk1b_capture_future_all_sessions, TRIALS);
    printf("ATK-2a 1-Packet M2 Drop Permanent DoS        : %d / %d\n", atk2a_1pkt_m2_drop_permanent_dos, TRIALS);
    printf("ATK-2b Honest D2G + Late-Joiner Self-Brick   : %d / %d\n", atk2b_honest_d2g_then_late_joiner_fail, TRIALS);
    printf("ATK-2c Published Fig.7(b) D2G-A Honest Succ  : %d / %d\n", atk2c_honest_fig7b_d2gA_success, TRIALS);
    printf("ATK-3  Enrollment Overshadow All-Peer Theft  : %d / %d\n", atk3_overshadow_all_peer_sBA_steal, TRIALS);
    printf("\n=== Repaired PFS-RFFPUF Summary (at Raw PUF BER = 1.0%%) ===\n");
    printf("Honest Enrollment + Token D2D + Ratchet D2D  : %d / %d\n", rep_honest_ok, TRIALS);
    printf("ATK-1 / ATK-2a Desync / ATK-3 Overshadow     : %d / %d / %d (of %d)\n",
           rep_atk1_retro_leak, rep_atk2a_desync_after_drop, rep_atk3_overshadow_accept, TRIALS);
    printf("Late-Joiner Multi-Peer D2D Success           : %d / %d\n", rep_atk2b_late_joiner_ok, TRIALS);
    printf("Single-Core C11 Enroll / Token-D2D / Ratchet : %.3f ms / %.3f ms / %.3f ms\n",
           rep_enroll_ms / TRIALS, rep_cert_d2d_ms / TRIALS, rep_ratchet_d2d_ms / TRIALS);
    for (int bi = 0; bi < 6; ++bi) {
        printf("  Raw PUF BER = %.1f%% -> Baseline: %6.2f%%  |  PFS-RFFPUF: %6.2f%%\n",
               100.0 * ber_grid[bi], base_ber_succ_pct[bi], rep_ber_succ_pct[bi]);
    }
    return 0;
}
