#ifndef D_L1MIN
#define D_L1MIN 10
#endif
#ifndef ITERS
#define ITERS 3
#endif
#ifndef ROUNDS_D
#define ROUNDS_D 0
#endif
#ifndef PROBE_D
#define PROBE_D 30000
#endif
#ifndef D_MINLEN
#define D_MINLEN 18
#endif
#ifndef MAXDEPTH_A
#define MAXDEPTH_A 21
#endif
#ifndef ST_VIEW
#define ST_VIEW 8000000LL
#endif
#ifndef LENGTH1MIN
#define LENGTH1MIN 0
#endif
#ifndef PROBE_A
#define PROBE_A 12000
#endif
#ifndef ST_MINLEN
#define ST_MINLEN 19
#endif
#ifndef ST_CAP
#define ST_CAP 44000000LL
#endif
#ifndef ROUNDS_C
#define ROUNDS_C 2
#endif
#ifndef PROBE_C
#define PROBE_C 15000
#endif
#ifndef C_MINLEN
#define C_MINLEN 17
#endif
// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
//
// Two deterministic searches in one C core, compiled to WebAssembly and
// embedded (Brotli + base64) in main.ts; this file is the exact source:
//  1. min2phase (Chen Shuang, cs0x7f; as in csTimer, GPL-3.0) ported from
//     JavaScript to C, with probe budgets (never the clock).
//  2. A Herbert Kociemba two-phase total-depth search using cubejs 1.3.2
//     coordinates (MIT, Copyright (c) 2013-2017 Petri Lehtinen
//     <petri@digip.org>, Copyright (c) 2018 Ludovic Fernandez), run over
//     three conjugate axes and the inverse cube with node budgets.
// The driver spends a fixed probe/node budget across the set, so two runs
// write identical bytes. Build: zig cc -target wasm32-freestanding
// -mcpu=bleeding_edge -O3 -nostdlib (exports solve_all/in_ptr/out_ptr/
// outlen_ptr, 64 MiB initial memory, stripped).
// min2phase two-phase Rubik's cube solver by Chen Shuang (cs0x7f), as in csTimer
// (GPL-3.0), ported from JavaScript to C. Deterministic probe budgets.
#include <stdint.h>
#ifdef __wasm__
typedef unsigned long size_t;
#define NULL ((void*)0)
void *memcpy(void *dst,const void *src,size_t n){unsigned char *d=dst;const unsigned char *s=src;for(size_t i=0;i<n;i++)d[i]=s[i];return dst;}
void *memset(void *dst,int v,size_t n){unsigned char *d=dst;for(size_t i=0;i<n;i++)d[i]=(unsigned char)v;return dst;}
int strcmp(const char *a,const char *b){while(*a&&*a==*b){a++;b++;}return (unsigned char)*a-(unsigned char)*b;}
int memcmp(const void *a,const void *b,size_t n){const unsigned char *x=a,*y=b;for(size_t i=0;i<n;i++)if(x[i]!=y[i])return x[i]-y[i];return 0;}
#else
#include <string.h>
#endif

#ifndef USE_TWST_FLIP_PRUN
#define USE_TWST_FLIP_PRUN 1
#endif
#ifndef MAX_PRE_MOVES
#define MAX_PRE_MOVES 20
#endif
#ifndef TRY_INVERSE
#define TRY_INVERSE 1
#endif
#ifndef TRY_THREE_AXES
#define TRY_THREE_AXES 1
#endif
#ifndef USE_CONJ_PRUN
#define USE_CONJ_PRUN 1
#endif
#ifndef MIN_P1LENGTH_PRE
#define MIN_P1LENGTH_PRE 7
#endif
#ifndef MAX_DEPTH2
#define MAX_DEPTH2 13
#endif
#define INVERSE_SOLUTION 0x2
#define N_MOVES 18
#define N_MOVES2 10
#define N_FLIP 2048
#define N_FLIP_SYM 336
#define N_TWST 2187
#define N_TWST_SYM 324
#define N_PERM 40320
#define N_PERM_SYM 2768
#define N_MPERM 24
#define N_SLICE 495
#define N_COMB 140
#define SYM_E2C_MAGIC 0x00DDDD00u

static int Cnk_[13][13];
static int fact_[14];
static const int ud2std[18] = {0,1,2,4,7,9,10,11,13,16,3,5,6,8,12,14,15,17};
static int std2ud[18];
static int ckmv2bit[11];
static const int urfMove[6][18] = {
  {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17},
  {6,7,8,0,1,2,3,4,5,15,16,17,9,10,11,12,13,14},
  {3,4,5,6,7,8,0,1,2,12,13,14,15,16,17,9,10,11},
  {2,1,0,5,4,3,8,7,6,11,10,9,14,13,12,17,16,15},
  {8,7,6,2,1,0,5,4,3,17,16,15,11,10,9,14,13,12},
  {5,4,3,8,7,6,2,1,0,14,13,12,17,16,15,11,10,9}};

typedef struct { int ca[8]; int ea[12]; } CubieCube;
typedef struct { int twst, flip, slice, prun, twstc, flipc; } CoordCube;

static CubieCube moveCube[18];
static CubieCube SymCube[16];
static CubieCube urf1, urf2;
static int SymMult[16][16];
static int SymMultInv[16][16];
static int SymMove[16][18];
static int SymMoveUD[16][18];
static int Sym8Move[18*8];
static int FlipS2R[N_FLIP_SYM], FlipR2S[N_FLIP], FlipSelfSym[N_FLIP_SYM], FlipS2RF[N_FLIP_SYM*8];
static int TwstS2R[N_TWST_SYM], TwstR2S[N_TWST], TwstSelfSym[N_TWST_SYM];
static int EPermS2R[N_PERM_SYM], EPermR2S[N_PERM], PermSelfSym[N_PERM_SYM];
static int Perm2CombP[N_PERM_SYM];
static int PermInvEdgeSym[N_PERM_SYM];
static int TwstMove[N_TWST_SYM*N_MOVES];
static int FlipMove[N_FLIP_SYM*N_MOVES];
static int SliceMove[N_SLICE*N_MOVES];
static int SliceConj[N_SLICE*8];
static uint8_t SliceTwstPrun[N_SLICE*N_TWST_SYM];
static uint8_t SliceFlipPrun[N_SLICE*N_FLIP_SYM];
static uint8_t TwstFlipPrun[N_FLIP*N_TWST_SYM];
static int CPermMove[N_PERM_SYM*N_MOVES2];
static int EPermMove[N_PERM_SYM*N_MOVES2];
static int MPermMove[N_MPERM*N_MOVES2];
static int MPermConj[N_MPERM*16];
static int CCombPMove[N_COMB*N_MOVES2];
static int CCombPConj[N_COMB*16];
static uint8_t MCPermPrun[N_MPERM*N_PERM_SYM];
static uint8_t EPermCCombPPrun[N_COMB*N_PERM_SYM];
static int TwstFlipPrunMax=15, SliceTwstPrunMax=15, SliceFlipPrunMax=15;
static int MCPermPrunMax=15, EPermCCombPPrunMax=15;
static int InitPrunProgress=-1;

static void setPruning(uint32_t *table,int index,int value){
  table[index>>3] ^= (uint32_t)value << ((index&7)<<2);
}
static int getPruning(const uint32_t *table,int index){
  return (table[index>>3] >> ((index&7)<<2)) & 0xf;
}
static inline int getPruningMax(int maxValue,const uint8_t *table,int index){
  int v=table[index];
  return v<maxValue?v:maxValue;
}
static int hasZero(uint32_t val){
  return ((val-0x11111111u) & ~val & 0x88888888u)!=0;
}
static int ESym2CSym(int idx){
  return idx ^ (int)(SYM_E2C_MAGIC >> ((idx&0xf)<<1) & 3);
}
static int getPermSymInv(int idx,int sym,int isCorner){
  int idxi=PermInvEdgeSym[idx];
  if(isCorner)idxi=ESym2CSym(idxi);
  return (idxi & 0xfff0) | SymMult[idxi&0xf][sym];
}
static void cubie_identity(CubieCube *c){
  for(int i=0;i<8;i++)c->ca[i]=i;
  for(int i=0;i<12;i++)c->ea[i]=i;
}
static void setNPerm(int *arr,int idx,int n){
  n--;
  uint32_t val=0x76543210u;
  for(int i=0;i<n;++i){
    int p=fact_[n-i];
    int v=idx/p;
    idx%=p;
    v<<=2;
    arr[i]=(arr[i]&0xf0)|(int)(val>>v&0xf);
    uint32_t m=(1u<<v)-1;
    val=(val&m)+(val>>4&~m);
  }
  arr[n]=(arr[n]&0xf0)|(int)(val&0xf);
}
static int getNPerm(const int *arr,int n){
  int idx=0;
  uint32_t val=0x76543210u;
  for(int i=0;i<n-1;++i){
    int v=(arr[i]&0xf)<<2;
    idx=(n-i)*idx+(int)(val>>v&0xf);
    val-=0x11111110u<<v;
  }
  return idx;
}
static void setNPermFull(int *arr,int idx,int n){
  arr[n-1]&=0xf0;
  for(int i=n-2;i>=0;--i){
    arr[i]=(arr[i]&0xf0)|(idx%(n-i));
    idx/=(n-i);
    for(int j=i+1;j<n;++j)if((arr[j]&0xf)>=(arr[i]&0xf))arr[j]+=1;
  }
}
static int getNPermFull(const int *arr,int n){
  int idx=0;
  for(int i=0;i<n;++i){
    idx*=n-i;
    for(int j=i+1;j<n;++j)if((arr[j]&0xf)<(arr[i]&0xf))++idx;
  }
  return idx;
}
static int getComb(const int *arr,int n,int mask){
  int end=n-1,idxC=0,r=4;
  for(int i=end;i>=0;i--){
    int perm=arr[i]&0xf;
    if((perm&0xc)==mask)idxC+=Cnk_[i][r--];
  }
  return idxC;
}
static void setComb(int *arr,int n,int idxC,int mask){
  int end=n-1,r=4,fill=end;
  for(int i=end;i>=0;i--){
    if(idxC>=Cnk_[i][r]){
      idxC-=Cnk_[i][r--];
      arr[i]=(arr[i]&0xf0)|r|mask;
    }else{
      if((fill&0xc)==mask)fill-=4;
      arr[i]=(arr[i]&0xf0)|(fill--);
    }
  }
}
static int getNParity(int idx,int n){
  int p=0;
  for(int i=n-2;i>=0;i--){p^=idx%(n-i);idx/=(n-i);}
  return p&1;
}
static void EdgeMult(const CubieCube *a,const CubieCube *b,CubieCube *prod){
  for(int ed=0;ed<12;ed++)prod->ea[ed]=a->ea[b->ea[ed]&0xf]^(b->ea[ed]&0x10);
}
static void CornMult(const CubieCube *a,const CubieCube *b,CubieCube *prod){
  for(int corn=0;corn<8;corn++){
    int ori=((a->ca[b->ca[corn]&0xf]>>4)+(b->ca[corn]>>4))%3;
    prod->ca[corn]=(a->ca[b->ca[corn]&0xf]&0xf)|(ori<<4);
  }
}
static void CornMultFull(const CubieCube *a,const CubieCube *b,CubieCube *prod){
  for(int corn=0;corn<8;corn++){
    int oriA=a->ca[b->ca[corn]&0xf]>>4;
    int oriB=b->ca[corn]>>4;
    int ori=oriA+((oriA<3)?oriB:6-oriB);
    ori=ori%3+(((oriA<3)==(oriB<3))?0:3);
    prod->ca[corn]=(a->ca[b->ca[corn]&0xf]&0xf)|(ori<<4);
  }
}
static void CornConjugate(const CubieCube *a,int idx,CubieCube *b){
  const CubieCube *sinv=&SymCube[SymMultInv[0][idx]];
  const CubieCube *s=&SymCube[idx];
  for(int corn=0;corn<8;corn++){
    int oriA=sinv->ca[a->ca[s->ca[corn]&0xf]&0xf]>>4;
    int oriB=a->ca[s->ca[corn]&0xf]>>4;
    int ori=(oriA<3)?oriB:(3-oriB)%3;
    b->ca[corn]=(sinv->ca[a->ca[s->ca[corn]&0xf]&0xf]&0xf)|(ori<<4);
  }
}
static void EdgeConjugate(const CubieCube *a,int idx,CubieCube *b){
  const CubieCube *sinv=&SymCube[SymMultInv[0][idx]];
  const CubieCube *s=&SymCube[idx];
  for(int ed=0;ed<12;ed++){
    b->ea[ed]=sinv->ea[a->ea[s->ea[ed]&0xf]&0xf]^(a->ea[s->ea[ed]&0xf]&0x10)^(s->ea[ed]&0x10);
  }
}
static void cubie_init(CubieCube *c,const int *ca,const int *ea){
  memcpy(c->ca,ca,sizeof c->ca);memcpy(c->ea,ea,sizeof c->ea);
}
static void setFlip(CubieCube *c,int idx){
  int parity=0;
  for(int i=10;i>=0;i--,idx>>=1){
    c->ea[i]=(c->ea[i]&0xf)|((idx&1)<<4);
    parity^=c->ea[i];
  }
  c->ea[11]=(c->ea[11]&0xf)|(parity&0x10);
}
static int getFlip(const CubieCube *c){
  int idx=0;
  for(int i=0;i<11;i++)idx=(idx<<1)|(c->ea[i]>>4&1);
  return idx;
}
static int getFlipSym(const CubieCube *c){return FlipR2S[getFlip(c)];}
static void setTwst(CubieCube *c,int idx){
  int twst=15;
  for(int i=6;i>=0;i--,idx/=3){
    c->ca[i]=(c->ca[i]&0xf)|((idx%3)<<4);
    twst-=c->ca[i]>>4;
  }
  c->ca[7]=(c->ca[7]&0xf)|((twst%3)<<4);
}
static int getTwst(const CubieCube *c){
  int idx=0;
  for(int i=0;i<7;i++)idx+=(idx<<1)+(c->ca[i]>>4);
  return idx;
}
static int getTwstSym(const CubieCube *c){return TwstR2S[getTwst(c)];}
static void setCPerm(CubieCube *c,int idx){setNPerm(c->ca,idx,8);}
static int getCPerm(const CubieCube *c){return getNPerm(c->ca,8);}
static int getCPermSym(const CubieCube *c){return ESym2CSym(EPermR2S[getNPerm(c->ca,8)]);}
static void setEPerm(CubieCube *c,int idx){setNPerm(c->ea,idx,8);}
static int getEPerm(const CubieCube *c){return getNPerm(c->ea,8);}
static int getEPermSym(const CubieCube *c){return EPermR2S[getNPerm(c->ea,8)];}
static int getSlice(const CubieCube *c){return 494-getComb(c->ea,12,8);}
static void setSlice(CubieCube *c,int idx){setComb(c->ea,12,494-idx,8);}
static int getMPerm(const CubieCube *c){return getNPermFull(c->ea,12)%24;}
static void setMPerm(CubieCube *c,int idx){setNPermFull(c->ea,idx,12);}
static int getCComb(const CubieCube *c){return getComb(c->ca,8,0);}
static void setCComb(CubieCube *c,int idx){setComb(c->ca,8,idx,0);}
static void initCoord(CubieCube *c,int cperm,int twst,int eperm,int flip){
  setNPerm(c->ca,cperm,8);
  setTwst(c,twst);
  setNPermFull(c->ea,eperm,12);
  setFlip(c,flip);
}
static void URFConjugate(CubieCube *c){
  CubieCube temps;
  CornMult(&urf2,c,&temps);
  CornMult(&temps,&urf1,c);
  EdgeMult(&urf2,c,&temps);
  EdgeMult(&temps,&urf1,c);
}
static void invFrom(CubieCube *c,const CubieCube *cc){
  for(int edge=0;edge<12;edge++)
    c->ea[cc->ea[edge]&0xf]=(edge&0xf)|(cc->ea[edge]&0x10);
  for(int corn=0;corn<8;corn++)
    c->ca[cc->ca[corn]&0xf]=corn|(0x40>>(cc->ca[corn]>>4)&0x30);
}
static const int cornerFacelet[8][3]={{8,9,20},{6,18,38},{0,36,47},{2,45,11},{29,26,15},{27,44,24},{33,53,42},{35,17,51}};
static const int edgeFacelet[12][2]={{5,10},{7,19},{3,37},{1,46},{32,16},{28,25},{30,43},{34,52},{23,12},{21,41},{50,39},{48,14}};
static int fromFacelet(CubieCube *c,const char *facelet){
  int count=0;
  int f[54];
  char centers[7]={facelet[4],facelet[13],facelet[22],facelet[31],facelet[40],facelet[49],0};
  for(int i=0;i<54;++i){
    f[i]=-1;
    for(int j=0;j<6;j++)if(centers[j]==facelet[i])f[i]=j;
    if(f[i]==-1)return -1;
    count+=1<<(f[i]<<2);
  }
  if(count!=0x999999)return -1;
  for(int i=0;i<8;++i){
    int ori;
    for(ori=0;ori<3;++ori)
      if(f[cornerFacelet[i][ori]]==0||f[cornerFacelet[i][ori]]==3)break;
    int col1=f[cornerFacelet[i][(ori+1)%3]];
    int col2=f[cornerFacelet[i][(ori+2)%3]];
    for(int j=0;j<8;++j){
      if(col1==cornerFacelet[j][1]/9&&col2==cornerFacelet[j][2]/9){
        c->ca[i]=j|((ori%3)<<4);
        break;
      }
    }
  }
  for(int i=0;i<12;++i){
    for(int j=0;j<12;++j){
      if(f[edgeFacelet[i][0]]==edgeFacelet[j][0]/9&&f[edgeFacelet[i][1]]==edgeFacelet[j][1]/9){
        c->ea[i]=j;break;
      }
      if(f[edgeFacelet[i][0]]==edgeFacelet[j][1]/9&&f[edgeFacelet[i][1]]==edgeFacelet[j][0]/9){
        c->ea[i]=j|0x10;break;
      }
    }
  }
  return 0;
}
static int coord_setWithPrun(CoordCube *node,const CubieCube *cc,int depth){
  node->twst=getTwstSym(cc);
  node->flip=getFlipSym(cc);
  node->prun=getPruningMax(TwstFlipPrunMax,TwstFlipPrun,
    ((node->twst>>3)<<11)|FlipS2RF[node->flip^(node->twst&7)]);
  if(node->prun>depth)return 0;
  node->slice=getSlice(cc);
  int a=getPruningMax(SliceTwstPrunMax,SliceTwstPrun,
    (node->twst>>3)*N_SLICE+SliceConj[(node->slice<<3)|(node->twst&7)]);
  int b=getPruningMax(SliceFlipPrunMax,SliceFlipPrun,
    (node->flip>>3)*N_SLICE+SliceConj[(node->slice<<3)|(node->flip&7)]);
  if(a>node->prun)node->prun=a;
  if(b>node->prun)node->prun=b;
  if(node->prun>depth)return 0;
  CubieCube pc;
  CornConjugate(cc,1,&pc);
  EdgeConjugate(cc,1,&pc);
  node->twstc=getTwstSym(&pc);
  node->flipc=getFlipSym(&pc);
  a=getPruningMax(TwstFlipPrunMax,TwstFlipPrun,
    ((node->twstc>>3)<<11)|FlipS2RF[node->flipc^(node->twstc&7)]);
  if(a>node->prun)node->prun=a;
  return node->prun<=depth;
}
static int coord_doMovePrun(CoordCube *node,const CoordCube *cc,int m){
  node->slice=SliceMove[cc->slice*N_MOVES+m];
  node->flip=FlipMove[(cc->flip>>3)*N_MOVES+Sym8Move[(m<<3)|(cc->flip&7)]]^(cc->flip&7);
  node->twst=TwstMove[(cc->twst>>3)*N_MOVES+Sym8Move[(m<<3)|(cc->twst&7)]]^(cc->twst&7);
  int prun=getPruningMax(SliceTwstPrunMax,SliceTwstPrun,
    (node->twst>>3)*N_SLICE+SliceConj[(node->slice<<3)|(node->twst&7)]);
  int b=getPruningMax(SliceFlipPrunMax,SliceFlipPrun,
    (node->flip>>3)*N_SLICE+SliceConj[(node->slice<<3)|(node->flip&7)]);
  if(b>prun)prun=b;
  b=getPruningMax(TwstFlipPrunMax,TwstFlipPrun,
    ((node->twst>>3)<<11)|FlipS2RF[node->flip^(node->twst&7)]);
  if(b>prun)prun=b;
  node->prun=prun;
  return prun;
}
static int coord_doMovePrunConj(CoordCube *node,const CoordCube *cc,int m){
  m=SymMove[3][m];
  node->flipc=FlipMove[(cc->flipc>>3)*N_MOVES+Sym8Move[(m<<3)|(cc->flipc&7)]]^(cc->flipc&7);
  node->twstc=TwstMove[(cc->twstc>>3)*N_MOVES+Sym8Move[(m<<3)|(cc->twstc&7)]]^(cc->twstc&7);
  int prun=getPruningMax(TwstFlipPrunMax,TwstFlipPrun,
    ((node->twstc>>3)<<11)|FlipS2RF[node->flipc^(node->twstc&7)]);
  if(prun>node->prun)node->prun=prun;
  return node->prun;
}

// ---------------- Search ----------------
typedef struct {
  int move[64];
  int moveSol[64];
  int moveSolLen;
  int moveSolValid;
  int solMoves[64];
  int solLen;
  CoordCube nodeUD[21];
  int valid1;
  int allowShorter;
  CubieCube cc;
  CubieCube urfCubieCube[6];
  CoordCube urfCoordCube[6];
  CubieCube phase1Cubie[21];
  CubieCube preMoveCubes[21];
  int preMoves[MAX_PRE_MOVES];
  int preMoveLen;
  int maxPreMoves;
  int isRec;
  int sol;
  long probe,probeMax,probeMin;
  int verbose;
  int length1;
  int length1Min;
  int urfIdx;
  int conjMask;
  int depth1;
  int firstFilters[6],lastFilters[6];
  int firstFilter,lastFilter;
} Search;

static void search_init(Search *s){
  memset(s,0,sizeof *s);
  cubie_identity(&s->cc);
  for(int i=0;i<6;i++)cubie_identity(&s->urfCubieCube[i]);
  for(int i=0;i<21;i++){cubie_identity(&s->phase1Cubie[i]);cubie_identity(&s->preMoveCubes[i]);}
}
static int verify(Search *s,const char *facelets){
  if(fromFacelet(&s->cc,facelets)==-1)return -1;
  int sum=0,edgeMask=0;
  for(int e=0;e<12;e++){
    edgeMask|=1<<(s->cc.ea[e]&0xf);
    sum^=s->cc.ea[e]>>4;
  }
  if(edgeMask!=0xfff)return -2;
  if(sum!=0)return -3;
  int cornMask=0;
  sum=0;
  for(int c=0;c<8;c++){
    cornMask|=1<<(s->cc.ca[c]&0xf);
    sum+=s->cc.ca[c]>>4;
  }
  if(cornMask!=0xff)return -4;
  if(sum%3!=0)return -5;
  if((getNParity(getNPermFull(s->cc.ea,12),12)^getNParity(getCPerm(&s->cc),8))!=0)return -6;
  return 0;
}
static void appendSolMove(Search *s,int curMove){
  if(s->moveSolLen==0){s->moveSol[s->moveSolLen++]=curMove;return;}
  int axisCur=curMove/3;
  int axisLast=s->moveSol[s->moveSolLen-1]/3;
  if(axisCur==axisLast){
    int pow=(curMove%3+s->moveSol[s->moveSolLen-1]%3+1)%4;
    if(pow==3)s->moveSolLen--;
    else s->moveSol[s->moveSolLen-1]=axisCur*3+pow;
    return;
  }
  if(s->moveSolLen>1&&axisCur%3==axisLast%3&&axisCur==s->moveSol[s->moveSolLen-2]/3){
    int pow=(curMove%3+s->moveSol[s->moveSolLen-2]%3+1)%4;
    if(pow==3){
      s->moveSol[s->moveSolLen-2]=s->moveSol[s->moveSolLen-1];
      s->moveSolLen--;
    }else{
      s->moveSol[s->moveSolLen-2]=axisCur*3+pow;
    }
    return;
  }
  s->moveSol[s->moveSolLen++]=curMove;
}
static void solutionToMoves(Search *s){
  int urf=(s->verbose&INVERSE_SOLUTION)!=0?(s->urfIdx+3)%6:s->urfIdx;
  s->solLen=0;
  if(urf<3){
    for(int i=0;i<s->moveSolLen;i++)s->solMoves[s->solLen++]=urfMove[urf][s->moveSol[i]];
  }else{
    for(int i=s->moveSolLen-1;i>=0;i--)s->solMoves[s->solLen++]=urfMove[urf][s->moveSol[i]];
  }
}
static int phase2(Search *s,int edge,int esym,int corn,int csym,int mid,int maxl,int depth,int lm){
  if(s->depth1==0&&depth==1&&(s->firstFilter>>ud2std[lm]&1)!=0)return -1;
  if(edge==0&&corn==0&&mid==0&&(s->preMoveLen>0||(s->lastFilter>>ud2std[lm]&1)==0))return maxl;
  int moveMask=ckmv2bit[lm];
  for(int m=0;m<10;m++){
    if((moveMask>>m&1)!=0){
      m+=0x42>>m&3;
      continue;
    }
    int midx=MPermMove[mid*N_MOVES2+m];
    int cornx=CPermMove[corn*N_MOVES2+SymMoveUD[csym][m]];
    int csymx=SymMult[cornx&0xf][csym];
    cornx>>=4;
    if(getPruningMax(MCPermPrunMax,MCPermPrun,
        cornx*N_MPERM+MPermConj[(midx<<4)|csymx])>=maxl)continue;
    int edgex=EPermMove[edge*N_MOVES2+SymMoveUD[esym][m]];
    int esymx=SymMult[edgex&0xf][esym];
    edgex>>=4;
    if(getPruningMax(EPermCCombPPrunMax,EPermCCombPPrun,
        edgex*N_COMB+CCombPConj[((Perm2CombP[cornx]&0xff)<<4)|SymMultInv[esymx][csymx]])>=maxl)continue;
    int edgei=getPermSymInv(edgex,esymx,0);
    int corni=getPermSymInv(cornx,csymx,1);
    if(getPruningMax(EPermCCombPPrunMax,EPermCCombPPrun,
        (edgei>>4)*N_COMB+CCombPConj[((Perm2CombP[corni>>4]&0xff)<<4)|SymMultInv[edgei&0xf][corni&0xf]])>=maxl)continue;
    int ret=phase2(s,edgex,esymx,cornx,csymx,midx,maxl-1,depth+1,m);
    if(ret>=0){
      s->move[depth]=ud2std[m];
      return ret;
    }
  }
  return -1;
}
static int initPhase2(Search *s,const CubieCube *phase2Cubie){
  int p2corn=getCPermSym(phase2Cubie);
  int p2csym=p2corn&0xf;
  p2corn>>=4;
  int p2edge=getEPermSym(phase2Cubie);
  int p2esym=p2edge&0xf;
  p2edge>>=4;
  int p2mid=getMPerm(phase2Cubie);
  int prun=getPruningMax(EPermCCombPPrunMax,EPermCCombPPrun,
    p2edge*N_COMB+CCombPConj[((Perm2CombP[p2corn]&0xff)<<4)|SymMultInv[p2esym][p2csym]]);
  int b=getPruningMax(MCPermPrunMax,MCPermPrun,
    p2corn*N_MPERM+MPermConj[(p2mid<<4)|p2csym]);
  if(b>prun)prun=b;
  int maxDep2=MAX_DEPTH2<s->sol-s->length1?MAX_DEPTH2:s->sol-s->length1;
  if(prun>=maxDep2)return prun>maxDep2?2:1;
  int depth2;
  for(depth2=maxDep2-1;depth2>=prun;depth2--){
    int ret=phase2(s,p2edge,p2esym,p2corn,p2csym,p2mid,depth2,s->depth1,10);
    if(ret<0)break;
    depth2-=ret;
    s->moveSolLen=0;
    for(int i=0;i<s->depth1+depth2;i++)appendSolMove(s,s->move[i]);
    for(int i=s->preMoveLen-1;i>=0;i--)appendSolMove(s,s->preMoves[i]);
    s->sol=s->moveSolLen;
    solutionToMoves(s);
    s->moveSolValid=1;
  }
  if(depth2!=maxDep2-1){
    return s->probe>=s->probeMin?0:1;
  }else{
    return 1;
  }
}
static int initPhase2Pre(Search *s){
  s->isRec=0;
  if(s->probe>=(s->moveSolValid?s->probeMin:s->probeMax))return 0;
  ++s->probe;
  for(int i=s->valid1;i<s->depth1;i++){
    CornMult(&s->phase1Cubie[i],&moveCube[s->move[i]],&s->phase1Cubie[i+1]);
    EdgeMult(&s->phase1Cubie[i],&moveCube[s->move[i]],&s->phase1Cubie[i+1]);
  }
  s->valid1=s->depth1;
  int ret=initPhase2(s,&s->phase1Cubie[s->depth1]);
  if(ret==0||s->preMoveLen==0||ret==2)return ret;
  int m=(s->preMoves[s->preMoveLen-1]/3)*3+1;
  CornMult(&moveCube[m],&s->phase1Cubie[s->depth1],&s->phase1Cubie[s->depth1+1]);
  EdgeMult(&moveCube[m],&s->phase1Cubie[s->depth1],&s->phase1Cubie[s->depth1+1]);
  s->preMoves[s->preMoveLen-1]+=2-s->preMoves[s->preMoveLen-1]%3*2;
  ret=initPhase2(s,&s->phase1Cubie[s->depth1+1]);
  s->preMoves[s->preMoveLen-1]+=2-s->preMoves[s->preMoveLen-1]%3*2;
  return ret;
}
static int g_axisOrder[6]={0,3,6,9,12,15};
static int phase1(Search *s,CoordCube *node,int maxl,int lm){
  if(maxl==s->depth1-1&&lm>=0&&(s->firstFilter>>lm&1)!=0)return 1;
  if(node->prun==0&&maxl<5){
    if(s->allowShorter||maxl==0){
      s->depth1-=maxl;
      int ret=initPhase2Pre(s);
      s->depth1+=maxl;
      return ret;
    }else{
      return 1;
    }
  }
#ifdef SORT_P1
  {
    int candM[18],candP[18],nc=0;
    CoordCube candN[18];
    for(int ai=0;ai<6;ai++){int axis=g_axisOrder[ai];
      if(axis==lm||axis==lm-9)continue;
      for(int power=0;power<3;power++){
        int m=axis+power;
        if(s->isRec&&m!=s->move[s->depth1-maxl])continue;
        CoordCube tmp;
        int prun=coord_doMovePrun(&tmp,node,m);
        if(prun>=maxl)continue;
        prun=coord_doMovePrunConj(&tmp,node,m);
        if(prun>=maxl)continue;
        int j=nc;
        while(j>0&&candP[j-1]>prun){candM[j]=candM[j-1];candP[j]=candP[j-1];candN[j]=candN[j-1];j--;}
        candM[j]=m;candP[j]=prun;candN[j]=tmp;nc++;
      }
    }
    for(int k=0;k<nc;k++){
      int m=candM[k];
      s->nodeUD[maxl]=candN[k];
      s->move[s->depth1-maxl]=m;
      if(s->depth1-maxl<s->valid1)s->valid1=s->depth1-maxl;
      int ret=phase1(s,&s->nodeUD[maxl],maxl-1,m-m%3);
      if(ret==0)return 0;
      else if(ret==2)break;
    }
    return 1;
  }
#else
  for(int ai=0;ai<6;ai++){int axis=g_axisOrder[ai];
    if(axis==lm||axis==lm-9)continue;
    for(int power=0;power<3;power++){
      int m=axis+power;
      if(s->isRec&&m!=s->move[s->depth1-maxl])continue;
      int prun=coord_doMovePrun(&s->nodeUD[maxl],node,m);
      if(prun>maxl)break;
      else if(prun==maxl)continue;
      prun=coord_doMovePrunConj(&s->nodeUD[maxl],node,m);
      if(prun>maxl)break;
      else if(prun==maxl)continue;
      s->move[s->depth1-maxl]=m;
      if(s->depth1-maxl<s->valid1)s->valid1=s->depth1-maxl;
      int ret=phase1(s,&s->nodeUD[maxl],maxl-1,axis);
      if(ret==0)return 0;
      else if(ret==2)break;
    }
  }
  return 1;
#endif
}
static int phase1PreMoves(Search *s,int maxl,int lm,const CubieCube *cc){
  if(maxl==s->maxPreMoves-1&&lm>=0&&(s->lastFilter>>lm&1)!=0)return 1;
  s->preMoveLen=s->maxPreMoves-maxl;
  if(s->isRec?(s->depth1==s->length1-s->preMoveLen):
      (s->preMoveLen==0||(0x36FB7>>lm&1)==0)){
    s->depth1=s->length1-s->preMoveLen;
    cubie_init(&s->phase1Cubie[0],cc->ca,cc->ea);
    s->allowShorter=s->depth1==MIN_P1LENGTH_PRE&&s->preMoveLen!=0;
    s->valid1=0;
    if(coord_setWithPrun(&s->nodeUD[s->depth1+1],cc,s->depth1)&&
        phase1(s,&s->nodeUD[s->depth1+1],s->depth1,-1)==0){
      return 0;
    }
  }
  if(maxl==0||s->preMoveLen+MIN_P1LENGTH_PRE>=s->length1)return 1;
  int skipMoves=0;
  if(maxl==1||s->preMoveLen+1+MIN_P1LENGTH_PRE>=s->length1){
    skipMoves|=0x36FB7;
  }
  lm=(lm/3)*3;
  for(int m=0;m<18;m++){
    if(m==lm||m==lm-9||m==lm+9){
      m+=2;
      continue;
    }
    if((s->isRec&&m!=s->preMoves[s->maxPreMoves-maxl])||(skipMoves&(1<<m))!=0)continue;
    CornMult(&moveCube[m],cc,&s->preMoveCubes[maxl]);
    EdgeMult(&moveCube[m],cc,&s->preMoveCubes[maxl]);
    s->preMoves[s->maxPreMoves-maxl]=m;
    int ret=phase1PreMoves(s,maxl-1,m,&s->preMoveCubes[maxl]);
    if(ret==0)return 0;
  }
  return 1;
}
static int search_run(Search *s){
  for(s->length1=s->isRec?s->length1:s->length1Min;s->length1<s->sol;s->length1++){
    for(s->urfIdx=s->isRec?s->urfIdx:0;s->urfIdx<6;s->urfIdx++){
      if((s->conjMask&(1<<s->urfIdx))!=0)continue;
      s->firstFilter=s->firstFilters[s->urfIdx];
      s->lastFilter=s->lastFilters[s->urfIdx];
      if(phase1PreMoves(s,s->maxPreMoves,-30,&s->urfCubieCube[s->urfIdx])==0){
        return s->moveSolValid?s->solLen:-8;
      }
    }
  }
  return s->moveSolValid?s->solLen:-7;
}
static void initSearch(Search *s){
  s->conjMask=(TRY_INVERSE?0:0x38)|(TRY_THREE_AXES?0:0x36);
  s->maxPreMoves=s->conjMask>7?0:MAX_PRE_MOVES;
  for(int i=0;i<6;i++){
    cubie_init(&s->urfCubieCube[i],s->cc.ca,s->cc.ea);
    coord_setWithPrun(&s->urfCoordCube[i],&s->urfCubieCube[i],20);
    URFConjugate(&s->cc);
    if(i%3==2){
      CubieCube tmp;cubie_identity(&tmp);
      invFrom(&tmp,&s->cc);
      cubie_init(&s->cc,tmp.ca,tmp.ea);
    }
  }
}
static void m2p_init(void);
static int g_length1Min=LENGTH1MIN;
static int m2p_solution(Search *s,const char *facelets,int maxDepth,long probeMax,long probeMin){
  s->length1Min=g_length1Min;
  m2p_init();
  int check=verify(s,facelets);
  if(check!=0)return check;
  s->sol=maxDepth+1;
  s->probe=0;
  s->probeMax=probeMax;
  s->probeMin=probeMin<probeMax?probeMin:probeMax;
  s->verbose=0;
  s->moveSolValid=0;
  s->solLen=0;
  s->isRec=0;
  for(int i=0;i<6;i++){s->firstFilters[i]=0;s->lastFilters[i]=0;}
  initSearch(s);
  return search_run(s);
}
static int m2p_solution_cubie(Search *s,const CubieCube *cc,int maxDepth,long probeMax,long probeMin){
  m2p_init();
  cubie_init(&s->cc,cc->ca,cc->ea);
  s->sol=maxDepth+1;
  s->probe=0;
  s->probeMax=probeMax;
  s->probeMin=probeMin<probeMax?probeMin:probeMax;
  s->verbose=0;
  s->moveSolValid=0;
  s->solLen=0;
  s->isRec=0;
  for(int i=0;i<6;i++){s->firstFilters[i]=0;s->lastFilters[i]=0;}
  initSearch(s);
  return search_run(s);
}
static int m2p_next(Search *s,long probeMax,long probeMin){
  s->probe=0;
  s->probeMax=probeMax;
  s->probeMin=probeMin<probeMax?probeMin:probeMax;
  // keep moveSolValid/sol: JS sets moveSol=null but sol retains length;
  // a shorter solution overwrites solMoves. Track validity separately:
  int prevLen=s->solLen;
  int prevMoves[64];
  memcpy(prevMoves,s->solMoves,sizeof prevMoves);
  s->moveSolValid=0;
  s->isRec=1;
  s->verbose=0;
  int r=search_run(s);
  if(r<0||!s->moveSolValid){
    memcpy(s->solMoves,prevMoves,sizeof prevMoves);
    s->solLen=prevLen;
    s->moveSolValid=prevLen>0;
    return prevLen;
  }
  return r;
}

// ---------------- init ----------------
static void init_util(void){
  for(int i=0;i<18;i++)std2ud[ud2std[i]]=i;
  for(int i=0;i<10;i++){
    int ix=ud2std[i]/3;
    ckmv2bit[i]=0;
    for(int j=0;j<10;j++){
      int jx=ud2std[j]/3;
      ckmv2bit[i]|=((ix==jx)||((ix%3==jx%3)&&(ix>=jx))?1:0)<<j;
    }
  }
  ckmv2bit[10]=0;
  fact_[0]=1;
  for(int i=0;i<13;i++){
    fact_[i+1]=fact_[i]*(i+1);
    Cnk_[i][0]=Cnk_[i][i]=1;
    for(int j=1;j<13;j++){
      Cnk_[i][j]=j<=i?Cnk_[i-1][j-1]+Cnk_[i-1][j]:0;
    }
  }
}
static void init_move_cubes(void){
  for(int i=0;i<18;i++)cubie_identity(&moveCube[i]);
  initCoord(&moveCube[0],15120,0,119750400,0);
  initCoord(&moveCube[3],21021,1494,323403417,0);
  initCoord(&moveCube[6],8064,1236,29441808,550);
  initCoord(&moveCube[9],9,0,5880,0);
  initCoord(&moveCube[12],1230,412,2949660,0);
  initCoord(&moveCube[15],224,137,328552,137);
  for(int a=0;a<18;a+=3){
    for(int p=0;p<2;p++){
      EdgeMult(&moveCube[a+p],&moveCube[a],&moveCube[a+p+1]);
      CornMult(&moveCube[a+p],&moveCube[a],&moveCube[a+p+1]);
    }
  }
  cubie_identity(&urf1);cubie_identity(&urf2);
  initCoord(&urf1,2531,1373,67026819,1367);
  initCoord(&urf2,2089,1906,322752913,2040);
}
enum {CO_FLIP_,CO_TWST_,CO_EPERM_};
static void coord_set_func(CubieCube *c,int coord,int v){
  if(coord==CO_FLIP_)setFlip(c,v);
  else if(coord==CO_TWST_)setTwst(c,v);
  else setEPerm(c,v);
}
static int coord_get_func(const CubieCube *c,int coord){
  if(coord==CO_FLIP_)return getFlip(c);
  else if(coord==CO_TWST_)return getTwst(c);
  else return getEPerm(c);
}
static int initSym2Raw(int N_RAW,int *Sym2Raw,int *Raw2Sym,int *SelfSym,int coord){
  CubieCube c,d;
  cubie_identity(&c);cubie_identity(&d);
  int count=0;
  int sym_inc=coord>=2?1:2;
  for(int i=0;i<N_RAW;i++)Raw2Sym[i]=-1;
  for(int i=0;i<N_RAW;i++){
    if(Raw2Sym[i]!=-1)continue;
    coord_set_func(&c,coord,i);
    for(int s=0;s<16;s+=sym_inc){
      if(coord==1)CornConjugate(&c,s,&d);
      else EdgeConjugate(&c,s,&d);
      int idx=coord_get_func(&d,coord);
      if(coord==0){
        FlipS2RF[(count<<3)|(s>>1)]=idx;
      }
      if(idx==i){
        SelfSym[count]|=1<<(s/sym_inc);
      }
      Raw2Sym[idx]=(count<<4|s)/sym_inc;
    }
    Sym2Raw[count++]=i;
  }
  return count;
}
enum {MF_FLIP,MF_TWST,MF_EPERM,MF_CPERM};
static void initSymMoveTable(int *moveTable,const int *SymS2R,int N_SIZE,int N_MOVES_,int kind,int useUd2std){
  CubieCube c,d;
  cubie_identity(&c);cubie_identity(&d);
  for(int i=0;i<N_SIZE;i++){
    if(kind==MF_FLIP)setFlip(&c,SymS2R[i]);
    else if(kind==MF_TWST)setTwst(&c,SymS2R[i]);
    else if(kind==MF_EPERM)setEPerm(&c,SymS2R[i]);
    else setCPerm(&c,SymS2R[i]);
    for(int j=0;j<N_MOVES_;j++){
      int mv=useUd2std?ud2std[j]:j;
      if(kind==MF_FLIP||kind==MF_EPERM)EdgeMult(&c,&moveCube[mv],&d);
      else CornMult(&c,&moveCube[mv],&d);
      int v;
      if(kind==MF_FLIP)v=getFlipSym(&d);
      else if(kind==MF_TWST)v=getTwstSym(&d);
      else if(kind==MF_EPERM)v=getEPermSym(&d);
      else v=getCPermSym(&d);
      moveTable[i*N_MOVES_+j]=v;
    }
  }
}
static void initBasic(void){
  CubieCube c,d;
  cubie_identity(&c);cubie_identity(&d);
  CubieCube f2,u4,lr2;
  cubie_identity(&f2);cubie_identity(&u4);cubie_identity(&lr2);
  initCoord(&f2,28783,0,259268407,0);
  initCoord(&u4,15138,0,119765538,7);
  initCoord(&lr2,5167,0,83473207,0);
  for(int i=0;i<8;i++)lr2.ca[i]|=3<<4;
  for(int i=0;i<16;i++){
    cubie_init(&SymCube[i],c.ca,c.ea);
    CornMultFull(&c,&u4,&d);
    EdgeMult(&c,&u4,&d);
    cubie_init(&c,d.ca,d.ea);
    if(i%4==3){
      CornMultFull(&c,&lr2,&d);
      EdgeMult(&c,&lr2,&d);
      cubie_init(&c,d.ca,d.ea);
    }
    if(i%8==7){
      CornMultFull(&c,&f2,&d);
      EdgeMult(&c,&f2,&d);
      cubie_init(&c,d.ca,d.ea);
    }
  }
  for(int i=0;i<16;i++){
    for(int j=0;j<16;j++){
      SymMult[i][j]=i^j^(0x14ab4>>j&i<<1&2);
      SymMultInv[SymMult[i][j]][j]=i;
    }
  }
  cubie_identity(&c);
  for(int s=0;s<16;s++){
    for(int j=0;j<18;j++){
      CornConjugate(&moveCube[j],SymMultInv[0][s],&c);
      for(int m=0;m<18;m++){
        int eq=1;
        for(int k=0;k<8;k++)if(moveCube[m].ca[k]!=c.ca[k])eq=0;
        if(eq){
          SymMove[s][j]=m;
          SymMoveUD[s][std2ud[j]]=std2ud[m];
          break;
        }
      }
      if(s%2==0){
        Sym8Move[(j<<3)|(s>>1)]=SymMove[s][j];
      }
    }
  }
  initSym2Raw(N_FLIP,FlipS2R,FlipR2S,FlipSelfSym,0);
  initSym2Raw(N_TWST,TwstS2R,TwstR2S,TwstSelfSym,1);
  initSym2Raw(N_PERM,EPermS2R,EPermR2S,PermSelfSym,2);
  CubieCube cc;
  cubie_identity(&cc);
  for(int i=0;i<N_PERM_SYM;i++){
    setNPerm(cc.ea,EPermS2R[i],8);
    Perm2CombP[i]=getComb(cc.ea,12,0)+getNParity(EPermS2R[i],8)*70;
    invFrom(&c,&cc);
    PermInvEdgeSym[i]=EPermR2S[getEPerm(&c)];
  }
  initSymMoveTable(FlipMove,FlipS2R,N_FLIP_SYM,N_MOVES,MF_FLIP,0);
  initSymMoveTable(TwstMove,TwstS2R,N_TWST_SYM,N_MOVES,MF_TWST,0);
  initSymMoveTable(EPermMove,EPermS2R,N_PERM_SYM,N_MOVES2,MF_EPERM,1);
  initSymMoveTable(CPermMove,EPermS2R,N_PERM_SYM,N_MOVES2,MF_CPERM,1);
  cubie_identity(&c);cubie_identity(&d);
  for(int i=0;i<N_SLICE;i++){
    setSlice(&c,i);
    for(int j=0;j<N_MOVES;j++){
      EdgeMult(&c,&moveCube[j],&d);
      SliceMove[i*N_MOVES+j]=getSlice(&d);
    }
    for(int j=0;j<16;j+=2){
      EdgeConjugate(&c,SymMultInv[0][j],&d);
      SliceConj[(i<<3)|(j>>1)]=getSlice(&d);
    }
  }
  for(int i=0;i<N_MPERM;i++){
    setMPerm(&c,i);
    for(int j=0;j<N_MOVES2;j++){
      EdgeMult(&c,&moveCube[ud2std[j]],&d);
      MPermMove[i*N_MOVES2+j]=getMPerm(&d);
    }
    for(int j=0;j<16;j++){
      EdgeConjugate(&c,SymMultInv[0][j],&d);
      MPermConj[(i<<4)|j]=getMPerm(&d);
    }
  }
  for(int i=0;i<N_COMB;i++){
    setCComb(&c,i%70);
    for(int j=0;j<N_MOVES2;j++){
      CornMult(&c,&moveCube[ud2std[j]],&d);
      CCombPMove[i*N_MOVES2+j]=getCComb(&d)+70*((0xA5>>j&1)^(i/70));
    }
    for(int j=0;j<16;j++){
      CornConjugate(&c,SymMultInv[0][j],&d);
      CCombPConj[(i<<4)|j]=getCComb(&d)+70*(i/70);
    }
  }
}
static uint32_t prunScratch[(N_FLIP*N_TWST_SYM)/8+2];
static int initRawSymPrun(uint8_t *OutTable,int N_RAW,int N_SYM,
    const int *RawMove,const int *RawConj,const int *SymMoveTable,const int *SelfSym,int PrunFlag){
  int SYM_SHIFT=PrunFlag&0xf;
  uint32_t SYM_E2C_MAGIC_LOCAL=((PrunFlag>>4)&1)==1?0x00DDDD00u:0u;
  int IS_PHASE2=((PrunFlag>>5)&1)==1;
  int INV_DEPTH=PrunFlag>>8&0xf;
  int MAX_DEPTH=PrunFlag>>12&0xf;
  int SYM_MASK=(1<<SYM_SHIFT)-1;
  int ISTFP=RawMove==NULL;
  int N_SIZE=N_RAW*N_SYM;
  int N_MOVES_=IS_PHASE2?10:18;
  int NEXT_AXIS_MAGIC=N_MOVES_==10?0x42:0x92492;
  uint32_t *PrunTable=prunScratch;
  int depth=-1;
  if(depth==-1){
    for(int i=0;i<(N_SIZE>>3)+1;i++)PrunTable[i]=0xFFFFFFFFu;
    setPruning(PrunTable,0,0^0xf);
    depth=0;
  }else{
    setPruning(PrunTable,N_SIZE,0xf^(depth+1));
  }
  int SEARCH_DEPTH=MAX_DEPTH;
  while(depth<SEARCH_DEPTH){
    int inv=depth>INV_DEPTH;
    int select=inv?0xf:depth;
    uint32_t selArrMask=(uint32_t)select*0x11111111u;
    int check=inv?depth:0xf;
    depth++;
    InitPrunProgress++;
    int xorVal=depth^0xf;
    uint32_t val=0;
    for(int i=0;i<N_SIZE;i++,val>>=4){
      if((i&7)==0){
        val=PrunTable[i>>3];
        if(!hasZero(val^selArrMask)){
          i+=7;
          continue;
        }
      }
      if((int)(val&0xf)!=select)continue;
      int raw=i%N_RAW;
      int sym=i/N_RAW;
      int flip=0,fsym=0;
      if(ISTFP){
        flip=FlipR2S[raw];
        fsym=flip&7;
        flip>>=3;
      }
      for(int m=0;m<N_MOVES_;m++){
        int symx=SymMoveTable[sym*N_MOVES_+m];
        int rawx;
        if(ISTFP){
          rawx=FlipS2RF[FlipMove[flip*N_MOVES+Sym8Move[(m<<3)|fsym]]^fsym^(symx&SYM_MASK)];
        }else{
          rawx=RawConj[(RawMove[raw*N_MOVES_+m]<<SYM_SHIFT)|(symx&SYM_MASK)];
        }
        symx>>=SYM_SHIFT;
        int idx=symx*N_RAW+rawx;
        int prun=getPruning(PrunTable,idx);
        if(prun!=check){
          if(prun<depth-1){
            m+=NEXT_AXIS_MAGIC>>m&3;
          }
          continue;
        }
        if(inv){
          setPruning(PrunTable,i,xorVal);
          break;
        }
        setPruning(PrunTable,idx,xorVal);
        int selfSym=SelfSym[symx];
        for(int j=1;(selfSym>>=1)!=0;j++){
          if((selfSym&1)!=1)continue;
          int idxx=symx*N_RAW;
          if(ISTFP){
            idxx+=FlipS2RF[FlipR2S[rawx]^j];
          }else{
            idxx+=RawConj[(rawx<<SYM_SHIFT)|(j^(int)(SYM_E2C_MAGIC_LOCAL>>(j<<1)&3))];
          }
          if(getPruning(PrunTable,idxx)==check){
            setPruning(PrunTable,idxx,xorVal);
          }
        }
      }
    }
  }
  setPruning(PrunTable,N_SIZE,(depth+1)^0xf);
  for(int i=0;i<N_SIZE;i++)OutTable[i]=(uint8_t)getPruning(PrunTable,i);
  return depth+1;
}
static void m2p_init(void){
  if(InitPrunProgress>=0)return;
  init_util();
  init_move_cubes();
  initBasic();
  InitPrunProgress=0;
  TwstFlipPrunMax=initRawSymPrun(TwstFlipPrun,N_FLIP,N_TWST_SYM,NULL,NULL,TwstMove,TwstSelfSym,0x19603);
  SliceTwstPrunMax=initRawSymPrun(SliceTwstPrun,N_SLICE,N_TWST_SYM,SliceMove,SliceConj,TwstMove,TwstSelfSym,0x69603);
  SliceFlipPrunMax=initRawSymPrun(SliceFlipPrun,N_SLICE,N_FLIP_SYM,SliceMove,SliceConj,FlipMove,FlipSelfSym,0x69603);
  MCPermPrunMax=initRawSymPrun(MCPermPrun,24,N_PERM_SYM,MPermMove,MPermConj,CPermMove,PermSelfSym,0x8ea34);
  EPermCCombPPrunMax=initRawSymPrun(EPermCCombPPrun,N_COMB,N_PERM_SYM,CCombPMove,CCombPConj,EPermMove,PermSelfSym,0x7d824);
}


// ---------------- search_total (Herbert coordinates) ----------------
typedef struct { int cp[8], co[8], ep[12], eo[12]; } Cube;
static const char FACES[7] = "URFDLB";
static const int CORNER_FACELET[8][3] = {
  {8,9,20},{6,18,38},{0,36,47},{2,45,11},{29,26,15},{27,44,24},{33,53,42},{35,17,51}};
static const int EDGE_FACELET[12][2] = {
  {5,10},{7,19},{3,37},{1,46},{32,16},{28,25},{30,43},{34,52},{23,12},{21,41},{50,39},{48,14}};
static const char *CORNER_COLOR[8] = {"URF","UFL","ULB","UBR","DFR","DLF","DBL","DRB"};
static const char *EDGE_COLOR[12] = {"UR","UF","UL","UB","DR","DF","DL","DB","FR","FL","BL","BR"};
// BASIC moves U R F D L B (cubejs)
static const Cube BASIC[6] = {
  {{3,0,1,2,4,5,6,7},{0,0,0,0,0,0,0,0},{3,0,1,2,4,5,6,7,8,9,10,11},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{4,1,2,0,7,5,6,3},{2,0,0,1,1,0,0,2},{8,1,2,3,11,5,6,7,4,9,10,0},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{1,5,2,3,0,4,6,7},{1,2,0,0,2,1,0,0},{0,9,2,3,4,8,6,7,1,5,10,11},{0,1,0,0,0,1,0,0,1,1,0,0}},
  {{0,1,2,3,5,6,7,4},{0,0,0,0,0,0,0,0},{0,1,2,3,5,6,7,4,8,9,10,11},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{0,2,6,3,4,1,5,7},{0,1,2,0,0,2,1,0},{0,1,10,3,4,5,9,7,8,2,6,11},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{0,1,3,7,4,5,2,6},{0,0,1,2,0,0,2,1},{0,1,2,11,4,5,6,10,8,9,3,7},{0,0,0,1,0,0,0,1,0,0,1,1}},
};
static void cube_identity(Cube *c){
  for(int i=0;i<8;i++){c->cp[i]=i;c->co[i]=0;}
  for(int i=0;i<12;i++){c->ep[i]=i;c->eo[i]=0;}
}
static void corner_mult(Cube *c, const Cube *m){
  int cp[8],co[8];
  for(int to=0;to<8;to++){int from=m->cp[to];cp[to]=c->cp[from];co[to]=(c->co[from]+m->co[to])%3;}
  memcpy(c->cp,cp,sizeof cp);memcpy(c->co,co,sizeof co);
}
static void edge_mult(Cube *c, const Cube *m){
  int ep[12],eo[12];
  for(int to=0;to<12;to++){int from=m->ep[to];ep[to]=c->ep[from];eo[to]=(c->eo[from]+m->eo[to])&1;}
  memcpy(c->ep,ep,sizeof ep);memcpy(c->eo,eo,sizeof eo);
}
static void cube_turn(Cube *c,int m){
  const Cube *f=&BASIC[m/3];
  for(int k=0;k<=m%3;k++){corner_mult(c,f);edge_mult(c,f);}
}
static void cube_to_facelets(const Cube *c,char *out){
  for(int i=0;i<6;i++)out[9*i+4]=FACES[i];
  for(int i=0;i<8;i++)for(int n=0;n<3;n++)out[CORNER_FACELET[i][(n+c->co[i])%3]]=CORNER_COLOR[c->cp[i]][n];
  for(int i=0;i<12;i++)for(int n=0;n<2;n++)out[EDGE_FACELET[i][(n+c->eo[i])&1]]=EDGE_COLOR[c->ep[i]][n];
  out[54]=0;
}
static int cube_from_facelets(const char *s,Cube *c){
  for(int i=0;i<54;i++){int ok=0;for(int j=0;j<6;j++)if(s[i]==FACES[j])ok=1;if(!ok)return 0;}
  for(int i=0;i<6;i++)if(s[9*i+4]!=FACES[i])return 0;
  cube_identity(c);
  int seenC=0,seenE=0;
  for(int i=0;i<8;i++){
    int ori=0;
    while(ori<3&&s[CORNER_FACELET[i][ori]]!='U'&&s[CORNER_FACELET[i][ori]]!='D')ori++;
    if(ori==3)return 0;
    char a=s[CORNER_FACELET[i][ori]],b=s[CORNER_FACELET[i][(ori+1)%3]],d=s[CORNER_FACELET[i][(ori+2)%3]];
    int j=-1;
    for(int k=0;k<8;k++)if(CORNER_COLOR[k][0]==a&&CORNER_COLOR[k][1]==b&&CORNER_COLOR[k][2]==d)j=k;
    if(j<0||(seenC>>j&1))return 0;
    seenC|=1<<j;c->cp[i]=j;c->co[i]=ori;
  }
  for(int i=0;i<12;i++){
    char a=s[EDGE_FACELET[i][0]],b=s[EDGE_FACELET[i][1]];
    int j=-1,o=0;
    for(int k=0;k<12;k++)if(EDGE_COLOR[k][0]==a&&EDGE_COLOR[k][1]==b)j=k;
    if(j<0){for(int k=0;k<12;k++)if(EDGE_COLOR[k][0]==b&&EDGE_COLOR[k][1]==a)j=k;o=1;}
    if(j<0||(seenE>>j&1))return 0;
    seenE|=1<<j;c->ep[i]=j;c->eo[i]=o;
  }
  char chk[55];cube_to_facelets(c,chk);
  return strcmp(chk,s)==0;
}
static void cube_inverse(const Cube *c,Cube *inv){
  cube_identity(inv);
  for(int i=0;i<8;i++){inv->cp[c->cp[i]]=i;inv->co[c->cp[i]]=(3-c->co[i])%3;}
  for(int i=0;i<12;i++){inv->ep[c->ep[i]]=i;inv->eo[c->ep[i]]=c->eo[i];}
}
// rotation views: 0 = identity, 1 = Rx (UD->FB), 2 = Rz (UD->RL)
static const int ROT_PERM[2][54] = {
 {18,19,20,21,22,23,24,25,26,15,12,9,16,13,10,17,14,11,27,28,29,30,31,32,33,34,35,53,52,51,50,49,48,47,46,45,38,41,44,37,40,43,36,39,42,8,7,6,5,4,3,2,1,0},
 {42,39,36,43,40,37,44,41,38,6,3,0,7,4,1,8,5,2,24,21,18,25,22,19,26,23,20,15,12,9,16,13,10,17,14,11,33,30,27,34,31,28,35,32,29,47,50,53,46,49,52,45,48,51}};
static const char *ROT_CMAP[2] = {"FRDBLU","LUFRDB"}; // image of U R F D L B
static void cube_rotate(const Cube *c,int axis,Cube *out){
  if(axis==0){*out=*c;return;}
  char s[55],t[55];
  cube_to_facelets(c,s);
  for(int i=0;i<54;i++){
    int ci=0;while(FACES[ci]!=s[i])ci++;
    t[ROT_PERM[axis-1][i]]=ROT_CMAP[axis-1][ci];
  }
  t[54]=0;
  cube_from_facelets(t,out);
}
// map a move found in rotated view back to original face
static int unrotate_move(int axis,int m){
  if(axis==0)return m;
  int face=m/3;
  for(int f=0;f<6;f++)if(ROT_CMAP[axis-1][f]==FACES[face])return f*3+(m%3);
  return m;
}

// ---------------- coordinates ----------------
static int Cnk(int n,int k){
  if(n<k)return 0;
  if(k>n/2)k=n-k;
  int s=1;
  for(int i=n,j=1;i!=n-k;i--,j++){s*=i;s/=j;}
  return s;
}
static int factorial(int n){int r=1;for(int i=2;i<=n;i++)r*=i;return r;}
static void rotateLeft(int *a,int l,int r){int t=a[l];for(int i=l;i<r;i++)a[i]=a[i+1];a[r]=t;}
static void rotateRight(int *a,int l,int r){int t=a[r];for(int i=r;i>l;i--)a[i]=a[i-1];a[l]=t;}
// permutationIndex(corners,start,end,fromEnd)
static void perm_set(Cube *cube,int corners,int start,int end,int fromEnd,int index){
  int maxOur=end-start;
  int maxB=factorial(maxOur+1);
  int maxAll=corners?7:11;
  int *perm=corners?cube->cp:cube->ep;
  int our[12];
  for(int i=0;i<=maxOur;i++)our[i]=i+start;
  int b=index%maxB;
  int a=index/maxB;
  for(int i=0;i<=maxAll;i++)perm[i]=-1;
  for(int j=1;j<=maxOur;j++){
    int k=b%(j+1);b/=(j+1);
    while(k>0){rotateRight(our,0,j);k--;}
  }
  int x=maxOur;
  if(fromEnd){
    for(int j=0;j<=maxAll;j++){
      int c=Cnk(maxAll-j,x+1);
      if(a-c>=0){perm[j]=our[maxOur-x];a-=c;x--;}
    }
  }else{
    for(int j=maxAll;j>=0;j--){
      int c=Cnk(j,x+1);
      if(a-c>=0){perm[j]=our[x];a-=c;x--;}
    }
  }
}
static int perm_get(const Cube *cube,int corners,int start,int end,int fromEnd){
  int maxOur=end-start;
  int maxB=factorial(maxOur+1);
  int maxAll=corners?7:11;
  const int *perm=corners?cube->cp:cube->ep;
  int our[12];
  for(int i=0;i<=maxOur;i++)our[i]=-1;
  int a=0,b=0,x=0;
  if(fromEnd){
    for(int j=maxAll;j>=0;j--){
      if(start<=perm[j]&&perm[j]<=end){a+=Cnk(maxAll-j,x+1);our[maxOur-x]=perm[j];x++;}
    }
  }else{
    for(int j=0;j<=maxAll;j++){
      if(start<=perm[j]&&perm[j]<=end){a+=Cnk(j,x+1);our[x]=perm[j];x++;}
    }
  }
  for(int j=maxOur;j>=0;j--){
    int k=0;
    while(our[j]!=start+j){rotateLeft(our,0,j);k++;}
    b=(j+1)*b+k;
  }
  return a*maxB+b;
}
static void twist_set(Cube *cube,int twist){
  int parity=0;
  for(int i=6;i>=0;i--){int ori=twist%3;twist/=3;cube->co[i]=ori;parity+=ori;}
  cube->co[7]=(3-(parity%3))%3;
}
static int twist_get(const Cube *cube){int v=0;for(int i=0;i<=6;i++)v=3*v+cube->co[i];return v;}
static void flip_set(Cube *cube,int flip){
  int parity=0;
  for(int i=10;i>=0;i--){int ori=flip%2;flip/=2;cube->eo[i]=ori;parity+=ori;}
  cube->eo[11]=(2-(parity%2))%2;
}
static int flip_get(const Cube *cube){int v=0;for(int i=0;i<=10;i++)v=2*v+cube->eo[i];return v;}
static int corner_parity(const Cube *cube){
  int s=0;
  for(int i=7;i>=1;i--)for(int j=i-1;j>=0;j--)if(cube->cp[j]>cube->cp[i])s++;
  return s&1;
}
// coord ids
enum {CO_TWIST,CO_FLIP,CO_URFtoDLF,CO_URtoUL,CO_UBtoDF,CO_URtoDF,CO_FRtoBR};
static void coord_set(Cube *c,int coord,int v){
  switch(coord){
    case CO_TWIST:twist_set(c,v);break;
    case CO_FLIP:flip_set(c,v);break;
    case CO_URFtoDLF:perm_set(c,1,0,5,0,v);break;
    case CO_URtoUL:perm_set(c,0,0,2,0,v);break;
    case CO_UBtoDF:perm_set(c,0,3,5,0,v);break;
    case CO_URtoDF:perm_set(c,0,0,5,0,v);break;
    case CO_FRtoBR:perm_set(c,0,8,11,1,v);break;
  }
}
static int coord_get(const Cube *c,int coord){
  switch(coord){
    case CO_TWIST:return twist_get(c);
    case CO_FLIP:return flip_get(c);
    case CO_URFtoDLF:return perm_get(c,1,0,5,0);
    case CO_URtoUL:return perm_get(c,0,0,2,0);
    case CO_UBtoDF:return perm_get(c,0,3,5,0);
    case CO_URtoDF:return perm_get(c,0,0,5,0);
    default:return perm_get(c,0,8,11,1);
  }
}

// ---------------- tables ----------------
#define N_TWIST 2187
#define N_FLIP 2048
#define N_FRtoBR 11880
#define N_SLICE1 495
#define N_SLICE2 24
#define N_URFtoDLF 20160
#define N_URtoDF 20160
static int16_t twistMove[N_TWIST*18];
static int16_t flipMove[N_FLIP*18];
static int16_t frtobrMove[N_FRtoBR*18];
static int16_t urftodlfMove[N_URFtoDLF*18];
static int16_t urtodfMove[N_URtoDF*18];
static int16_t urtoulMove[1320*18];
static int16_t ubtodfMove[1320*18];
static int16_t mergeTable[336*336];
static uint8_t sliceTwistPrun[N_SLICE1*N_TWIST];
static uint8_t sliceFlipPrun[N_SLICE1*N_FLIP];
static uint8_t twistFlipPrun[N_TWIST*N_FLIP];
static uint8_t sliceURFParityPrun[N_SLICE2*N_URFtoDLF*2];
static uint8_t sliceURDFParityPrun[N_SLICE2*N_URtoDF*2];
static const int MOVES2[10]={0,1,2,4,7,9,10,11,13,16};
static uint8_t IN_MOVES2[18];
static const int PARITY_MOVE[2][18]={
 {1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1},
 {0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0}};
static int NEXT1[7][18],NEXT1N[7],NEXT2[7][10],NEXT2N[7];
static int st_tables_ready=0;

static void build_move_table(int16_t *table,int corners,int coord,int size){
  Cube cube;cube_identity(&cube);
  for(int i=0;i<size;i++){
    coord_set(&cube,coord,i);
    for(int j=0;j<6;j++){
      for(int k=0;k<3;k++){
        if(corners)corner_mult(&cube,&BASIC[j]);else edge_mult(&cube,&BASIC[j]);
        table[i*18+j*3+k]=(int16_t)coord_get(&cube,coord);
      }
      if(corners)corner_mult(&cube,&BASIC[j]);else edge_mult(&cube,&BASIC[j]);
    }
  }
}
static int st_bfs_queue[5000000];
static void st_bfs(uint8_t *table,int size,int kind){
  memset(table,255,size);
  table[0]=0;
  int head=0,tail=0;
  st_bfs_queue[tail++]=0;
  while(head<tail){
    int i=st_bfs_queue[head++];
    int d=table[i]+1;
    if(kind==0||kind==1){ // sliceTwist / sliceFlip
      int slice=i%N_SLICE1;
      int other=i/N_SLICE1;
      const int16_t *mv=(kind==0)?twistMove:flipMove;
      for(int m=0;m<18;m++){
        int j=mv[other*18+m]*N_SLICE1+(frtobrMove[slice*24*18+m]/24);
        if(table[j]==255){table[j]=(uint8_t)d;st_bfs_queue[tail++]=j;}
      }
    }else if(kind==2){ // twistFlip
      int twist=i/N_FLIP,flip=i%N_FLIP;
      for(int m=0;m<18;m++){
        int j=twistMove[twist*18+m]*N_FLIP+flipMove[flip*18+m];
        if(table[j]==255){table[j]=(uint8_t)d;st_bfs_queue[tail++]=j;}
      }
    }else{ // phase2 parity tables kind 3=URF,4=URDF
      int parity=i&1;
      int slice=(i/2)%N_SLICE2;
      int c=i/(2*N_SLICE2);
      const int16_t *mv=(kind==3)?urftodlfMove:urtodfMove;
      for(int k=0;k<10;k++){
        int m=MOVES2[k];
        int j=(mv[c*18+m]*N_SLICE2+frtobrMove[slice*18+m])*2+PARITY_MOVE[parity][m];
        if(table[j]==255){table[j]=(uint8_t)d;st_bfs_queue[tail++]=j;}
      }
    }
  }
}
static void st_init_tables(void){
  if(st_tables_ready)return;
  for(int k=0;k<10;k++)IN_MOVES2[MOVES2[k]]=1;
  for(int last=0;last<7;last++){
    int n=0;
    for(int face=0;face<6;face++)if(last==6||(face!=last&&face!=last-3))
      for(int p=0;p<3;p++)NEXT1[last][n++]=face*3+p;
    NEXT1N[last]=n;
    n=0;
    for(int k=0;k<10;k++){int m=MOVES2[k];int f=m/3;if(last==6||(f!=last&&f!=last-3))NEXT2[last][n++]=m;}
    NEXT2N[last]=n;
  }
  build_move_table(twistMove,1,CO_TWIST,N_TWIST);
  build_move_table(flipMove,0,CO_FLIP,N_FLIP);
  build_move_table(frtobrMove,0,CO_FRtoBR,N_FRtoBR);
  build_move_table(urftodlfMove,1,CO_URFtoDLF,N_URFtoDLF);
  build_move_table(urtodfMove,0,CO_URtoDF,N_URtoDF);
  build_move_table(urtoulMove,0,CO_URtoUL,1320);
  build_move_table(ubtodfMove,0,CO_UBtoDF,1320);
  Cube a,b;cube_identity(&a);cube_identity(&b);
  for(int x=0;x<336;x++)for(int y=0;y<336;y++){
    perm_set(&a,0,0,2,0,x);
    perm_set(&b,0,3,5,0,y);
    int v=0;
    for(int i=0;i<8;i++){
      if(a.ep[i]!=-1){
        if(b.ep[i]!=-1){v=-1;break;}
        b.ep[i]=a.ep[i];
      }
    }
    mergeTable[x*336+y]=(int16_t)(v==-1?-1:perm_get(&b,0,0,5,0));
  }
  st_bfs(sliceTwistPrun,N_SLICE1*N_TWIST,0);
  st_bfs(sliceFlipPrun,N_SLICE1*N_FLIP,1);
  st_bfs(twistFlipPrun,N_TWIST*N_FLIP,2);
  st_bfs(sliceURFParityPrun,N_SLICE2*N_URFtoDLF*2,3);
  st_bfs(sliceURDFParityPrun,N_SLICE2*N_URtoDF*2,4);
  st_tables_ready=1;
}
static inline int dist1(int flip,int twist,int slice){
  int a=sliceFlipPrun[flip*N_SLICE1+slice];
  int b=sliceTwistPrun[twist*N_SLICE1+slice];
#ifdef NO_TF
  return a>b?a:b;
#else
  int c=twistFlipPrun[twist*N_FLIP+flip];
  int m=a>b?a:b;
  return m>c?m:c;
#endif
}
static inline int dist2(int urtodf,int urftodlf,int frtobr,int parity){
  int a=sliceURDFParityPrun[(urtodf*N_SLICE2+frtobr)*2+parity];
  int b=sliceURFParityPrun[(urftodlf*N_SLICE2+frtobr)*2+parity];
  return a>b?a:b;
}

// ---------------- search ----------------
typedef struct {
  int flip,twist,frtobr,slice,parity,urftodlf,urtoul,ubtodf;
} View;
static void view_init(const Cube *c,View *v){
  v->flip=flip_get(c);
  v->twist=twist_get(c);
  v->frtobr=perm_get(c,0,8,11,1);
  v->slice=v->frtobr/24;
  v->parity=corner_parity(c);
  v->urftodlf=perm_get(c,1,0,5,0);
  v->urtoul=perm_get(c,0,0,2,0);
  v->ubtodf=perm_get(c,0,3,5,0);
}
static int path_moves[64];
static int best_moves[64];
static int best_len;
static long long spent_nodes,budget_nodes;
static int stop_search;
static const View *cur_view;

#ifdef P2_TT
#define P2_TT_SIZE (1<<21)
static uint64_t p2_tt[P2_TT_SIZE];
static uint32_t p2_tt_gen[P2_TT_SIZE];
static uint32_t p2_gen=1;
#endif
static int phase2_dfs(int depth,int togo,int urtodf,int urftodlf,int frtobr,int parity,int last){
  if(++spent_nodes>budget_nodes){stop_search=1;return 0;}
  if(togo==0)return urtodf==0&&urftodlf==0&&frtobr==0&&parity==0;
  if(dist2(urtodf,urftodlf,frtobr,parity)>togo)return 0;
#ifdef P2_TT
  uint64_t key=((uint64_t)urtodf<<42)|((uint64_t)urftodlf<<24)|((uint64_t)frtobr<<8)|((uint64_t)parity<<7)|((uint64_t)togo<<3)|(uint64_t)last;
  uint32_t h=(uint32_t)(key*0x9E3779B97F4A7C15ULL>>43)&(P2_TT_SIZE-1);
  if(p2_tt_gen[h]==p2_gen&&p2_tt[h]==key)return 0;
#endif
  int n=NEXT2N[last];
  for(int k=0;k<n;k++){
    int m=NEXT2[last][k];
    path_moves[depth]=m;
    if(phase2_dfs(depth+1,togo-1,urtodfMove[urtodf*18+m],urftodlfMove[urftodlf*18+m],
                  frtobrMove[frtobr*18+m],PARITY_MOVE[parity][m],m/3))return 1;
    if(stop_search)return 0;
  }
#ifdef P2_TT
  p2_tt[h]=key;p2_tt_gen[h]=p2_gen;
#endif
  return 0;
}
// try phase2 after path[0..d1); total < best_len (improve mode) or <= L (target mode if L>0)
static int try_phase2(int d1,int L){
  int urftodlf=cur_view->urftodlf,frtobr=cur_view->frtobr,parity=cur_view->parity;
  int urtoul=cur_view->urtoul,ubtodf=cur_view->ubtodf;
  for(int i=0;i<d1;i++){
    int m=path_moves[i];
    urftodlf=urftodlfMove[urftodlf*18+m];
    frtobr=frtobrMove[frtobr*18+m];
    parity=PARITY_MOVE[parity][m];
    urtoul=urtoulMove[urtoul*18+m];
    ubtodf=ubtodfMove[ubtodf*18+m];
  }
  int urtodf=mergeTable[urtoul*336+ubtodf];
  int last=d1==0?6:path_moves[d1-1]/3;
  int d2min=dist2(urtodf,urftodlf,frtobr,parity);
  int cap=(L>0)?(L-d1):(best_len-1-d1);
  for(int d2=d2min;d2<=cap;d2++){
    if(phase2_dfs(d1,d2,urtodf,urftodlf,frtobr,parity,last)){
      memcpy(best_moves,path_moves,sizeof(int)*(d1+d2));
      best_len=d1+d2;
      return 1;
    }
    if(stop_search)return 0;
  }
  return 0;
}
static int phase1_dfs(int depth,int d1t,int flip,int twist,int slice,int last,int L){
  if(++spent_nodes>budget_nodes){stop_search=1;return 0;}
  if(depth==d1t){
    if(dist1(flip,twist,slice)==0&&(d1t==0||!IN_MOVES2[path_moves[d1t-1]]))
      return try_phase2(d1t,L);
    return 0;
  }
  int rem=d1t-depth;
  if(dist1(flip,twist,slice)>rem)return 0;
  // children ordered by dist1 ascending
  int ord[18],dd[18],n=0;
  int nn=NEXT1N[last];
  for(int k=0;k<nn;k++){
    int m=NEXT1[last][k];
    int cf=flipMove[flip*18+m];
    int ct=twistMove[twist*18+m];
    int cs=frtobrMove[slice*24*18+m]/24;
    int d=dist1(cf,ct,cs);
    if(d>rem-1)continue;
#ifdef NO_SORT
    ord[n]=m;dd[n]=d;n++;
#else
    int j=n;
    while(j>0&&dd[j-1]>d){ord[j]=ord[j-1];dd[j]=dd[j-1];j--;}
    ord[j]=m;dd[j]=d;n++;
#endif
  }
  for(int k=0;k<n;k++){
    int m=ord[k];
    path_moves[depth]=m;
    if(phase1_dfs(depth+1,d1t,flipMove[flip*18+m],twistMove[twist*18+m],
                  frtobrMove[slice*24*18+m]/24,m/3,L))return 1;
    if(stop_search)return 0;
    if(L==0&&depth+1>=best_len)return 0; // improve mode: d1 already >= best
  }
  return 0;
}
// Search for a solution of length <= L. Returns length found or 0.
static int g_d1min=0;
static int search_total(const View *v,int L,long long budget,int d1max){
  cur_view=v;
  spent_nodes=0;budget_nodes=budget;stop_search=0;
#ifdef P2_TT
  p2_gen++;
#endif
  best_len=L+1;
  int d1min=dist1(v->flip,v->twist,v->slice); if(g_d1min>d1min)d1min=g_d1min;
  int hi=d1max<L?d1max:L;
#ifdef D1_DESC
  for(int d1=hi;d1>=d1min;d1--){
#else
  for(int d1=d1min;d1<=hi;d1++){
#endif
    if(phase1_dfs(0,d1,v->flip,v->twist,v->slice,6,L))return best_len;
    if(stop_search)break;
  }
  return 0;
}

// ---------------- driver ----------------
static char inbuf[16*55];
static int outmoves[16][64];
static int outlen[16];
char *in_ptr(void){return inbuf;}
int *out_ptr(void){return &outmoves[0][0];}
int *outlen_ptr(void){return outlen;}
static Search searches[16];
static int bestLenArr[16];
static void record_min2phase(int i){
  if(searches[i].solLen>0&&searches[i].solLen<bestLenArr[i]){
    bestLenArr[i]=searches[i].solLen;
    memcpy(outmoves[i],searches[i].solMoves,sizeof(int)*searches[i].solLen);
    outlen[i]=searches[i].solLen;
  }
}
// search_total single view; returns 1 if improved
static long long st_nodes_used;
static int st_try_view(int i,const char *facelets,int L,int view,long long budget){
  Cube c;
  if(!cube_from_facelets(facelets,&c))return 0;
  int axis=view%3,inv=view/3;
  Cube vc;cube_rotate(&c,axis,&vc);
  if(inv){Cube t;cube_inverse(&vc,&t);vc=t;}
  View v;view_init(&vc,&v);
  int r=search_total(&v,L,budget,13);
  st_nodes_used+=spent_nodes;
  if(r>0&&r<bestLenArr[i]){
    int mv[64];
    for(int k=0;k<r;k++)mv[k]=best_moves[k];
    if(inv){
      int tmp[64];
      for(int k=0;k<r;k++){
        int m=mv[r-1-k];
        tmp[k]=(m/3)*3+(m%3==1?1:2-(m%3));
      }
      memcpy(mv,tmp,sizeof(int)*r);
    }
    for(int k=0;k<r;k++)mv[k]=unrotate_move(axis,mv[k]);
    Cube chk=c;
    for(int k=0;k<r;k++)cube_turn(&chk,mv[k]);
    char fs[55];cube_to_facelets(&chk,fs);
    if(strcmp(fs,"UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB")==0){
      memcpy(outmoves[i],mv,sizeof(int)*r);
      outlen[i]=r;
      bestLenArr[i]=r;
      return 1;
    }
  }
  return 0;
}
// round-robin views across cubes whose bestLen==targetLen+1 (or >=minLen if targetLen<0)
static void st_stage(int n,int minLen,long long nodeCap){
  static const int viewOrder[6]={1,2,0,4,5,3};
  long long startUsed=st_nodes_used;
  for(int vi=0;vi<6;vi++){
    for(int i=0;i<n;i++){
      if(st_nodes_used-startUsed>=nodeCap)return;
      if(bestLenArr[i]>=minLen&&bestLenArr[i]<99){
        char facelets[55];memcpy(facelets,inbuf+i*55,54);facelets[54]=0;
        long long budget=nodeCap-(st_nodes_used-startUsed);
        if(budget>ST_VIEW)budget=ST_VIEW;
        st_try_view(i,facelets,bestLenArr[i]-1,viewOrder[vi],budget);
      }
    }
  }
}
#define STAGE_LOG(x)
int solve_all(int n){
  m2p_init();
  STAGE_LOG("m2p_init");
  st_init_tables();
  STAGE_LOG("st_init");
  // Stage A: min2phase probe budget per cube
  for(int i=0;i<n;i++){
    bestLenArr[i]=99;outlen[i]=0;
    search_init(&searches[i]);
    char facelets[55];memcpy(facelets,inbuf+i*55,54);facelets[54]=0;
    m2p_solution(&searches[i],facelets,MAXDEPTH_A,PROBE_A,PROBE_A);
    record_min2phase(i);
  }
  STAGE_LOG("stageA");
  // Stages B/C/D loop: search_total + min2phase continuation + restarts,
  // repeated while anything improves (deterministic budgets only).
  st_nodes_used=0;
  for(int iter=0;iter<ITERS;iter++){
    int before=0;
    for(int i=0;i<n;i++)before+=bestLenArr[i];
    st_stage(n,ST_MINLEN,ST_CAP);
    for(int i=0;i<n;i++){
      if(bestLenArr[i]>C_MINLEN&&bestLenArr[i]<99){
        m2p_next(&searches[i],PROBE_C,PROBE_C);
        record_min2phase(i);
      }
    }
    if(ROUNDS_D>0){
      static const int orders[8][6]={
        {0,3,6,9,12,15},{15,12,9,6,3,0},{6,0,12,3,15,9},{9,15,3,12,0,6},
        {3,9,15,0,6,12},{12,6,0,15,9,3},{15,3,9,0,12,6},{6,12,15,3,0,9}};
      for(int k=0;k<6;k++)g_axisOrder[k]=orders[iter%8][k];
      for(int i=0;i<n;i++){
        if(bestLenArr[i]>=D_MINLEN&&bestLenArr[i]<99){
          char facelets[55];memcpy(facelets,inbuf+i*55,54);facelets[54]=0;
          search_init(&searches[i]);
          g_length1Min=D_L1MIN;
          m2p_solution(&searches[i],facelets,bestLenArr[i]-1,PROBE_D,PROBE_D);
          g_length1Min=LENGTH1MIN;
          record_min2phase(i);
        }
      }
      for(int k=0;k<6;k++)g_axisOrder[k]=k*3;
    }
    int after=0;
    for(int i=0;i<n;i++)after+=bestLenArr[i];
    if(after>=before)break;
  }
  STAGE_LOG("stageD");
  int tot=0;
  for(int i=0;i<n;i++)tot+=outlen[i];
  return tot;
}
