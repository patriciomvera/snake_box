// Process-private read-only paging for verified file-backed objects.
// No symbol interposition. Called explicitly by the local reader on a named
// scratch file after import. All other mappings are outside this cache.
// Original file bytes, not object fields, are the interface to the cache.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
#include <stdint.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <openssl/sha.h>
#include <zstd.h>
#include "filter.c"

#define SZ (256*1024u)
#define MAXFILES 5000
#define HOT 2048
typedef struct { byte *data; uint32_t len; int loaded; byte hash[32]; } Chunk;
typedef struct { uintptr_t start; size_t size; uint64_t base; Chunk *blocks; } File;
typedef struct { File *file; int id; } Key;
static File files[MAXFILES];
static _Atomic int nf;
static uint64_t packed,total,misses;
static int req[2],ack[2];
static struct sigaction prior;
static atomic_flag lock = ATOMIC_FLAG_INIT;
static Key fifo[HOT];
static void fail(const char *why){fprintf(stderr,"Storage failure: %s (%s)\n",why,strerror(errno));_exit(102);}
static size_t sizeAt(File *f,int i){
  size_t left=f->size-(size_t)i*SZ;
  return left<SZ ? left : SZ;
}
static void restore(File *f,int i,byte *out,byte *tmp){
  Chunk *b=&f->blocks[i]; size_t n=sizeAt(f,i);
  size_t l=ZSTD_decompress(tmp,2*SZ,b->data,b->len);
  if (ZSTD_isError(l)||l<n/8||l>2*n) fail("compressed chunk");
  decode(tmp,(u*)out,n/8,f->base,f->size,(size_t)i*SZ);
  byte digest[32]; SHA256(out,n,digest);
  if(memcmp(digest,b->hash,32)!=0) fail("chunk checksum");
}
static void *worker(void *unused) {
  byte *tmp=malloc(2*SZ);
  for(;;){
    Key k; if(read(req[0],&k,sizeof k)!=sizeof k) fail("page request");
    File *f=k.file;int i=k.id;
    if(!f->blocks[i].loaded){
      size_t n=sizeAt(f,i);
      byte *buffer=mmap(NULL,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
      if(buffer==MAP_FAILED)fail("new page");
      restore(f,i,buffer,tmp);
      if(mprotect(buffer,n,PROT_READ))fail("read-only");
      Key *slot=&fifo[misses++%HOT];
      if(slot->file){
        File *p=slot->file; int j=slot->id;
        void *ptr=(void*)(p->start+(size_t)j*SZ);
        if(mmap(ptr,sizeAt(p,j),PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0)!=ptr)fail("retire");
        p->blocks[j].loaded=0;
      }
      void *dst=(void*)(f->start+(size_t)i*SZ);
      if(mremap(buffer,n,n,MREMAP_MAYMOVE|MREMAP_FIXED,dst)!=dst)fail("publish");
      *slot=k;f->blocks[i].loaded=1; if(misses%40000==0)fprintf(stderr,"Storage reads %lu\n",misses);
    }
    if(write(ack[1],"x",1)!=1)fail("page response");
  }
}
static void fault(int sig,siginfo_t *info,void *context) {
  int saved=errno;
  uintptr_t p=(uintptr_t)info->si_addr;
  if(info->si_code==SEGV_ACCERR){
    for(int j=atomic_load(&nf)-1;j>=0;--j){
      File *f=&files[j];
      if(p-f->start>=f->size)continue;
      Key k={f,(int)((p-f->start)/SZ)};
      while (atomic_flag_test_and_set(&lock)) {}
      char c;
      if(write(req[1],&k,sizeof k)!=sizeof k || read(ack[0],&c,1)!=1)_exit(104);
      atomic_flag_clear(&lock);
      errno=saved;
      return;
    }
  }
  if(prior.sa_handler==SIG_DFL || prior.sa_handler==SIG_IGN)_exit(105);
  if(prior.sa_flags&SA_SIGINFO)prior.sa_sigaction(sig,info,context);
  else prior.sa_handler(sig);
}
static void init(void) {
  pthread_t thread;
  if(pipe(req)||pipe(ack)||pthread_create(&thread,NULL,worker,NULL))fail("init");
  struct sigaction a={0};a.sa_sigaction=fault;a.sa_flags=SA_SIGINFO|SA_ONSTACK|SA_RESTART;
  sigemptyset(&a.sa_mask);if(sigaction(SIGSEGV,&a,&prior))fail("init signal");
}
static uintptr_t mapped(const char *path,size_t n) {
  FILE *fp=fopen("/proc/self/maps","r"); if(!fp)fail("maps");
  char line[4096]; uintptr_t addr=0,start,end,off;char perm[10],name[3000];
  while(fgets(line,sizeof line,fp)){
    if(sscanf(line,"%lx-%lx %9s %lx %*s %*s %2999s",&start,&end,perm,&off,name)!=5)continue;
    if(!strcmp(path,name)&&off==0&&end-start==((n+4095)&~(size_t)4095)&&perm[0]=='r'&&perm[2]=='-'&&perm[3]=='p'){
      if(addr)fail("ambiguous file mapping");
      addr=start;
    }
  }
  fclose(fp);return addr;
}
LEAN_EXPORT lean_obj_res q7_storage_park(b_lean_obj_arg arg) {
  const char *path=lean_string_cstr(arg);
  const char *dir=getenv("Q7_STAGE");
  if(!dir||strncmp(path,dir,strlen(dir))||path[strlen(dir)]!='/'||strchr(path+strlen(dir)+1,'/'))fail("non-staging path");
  int fd=open(path,O_RDONLY|O_NOFOLLOW);
  struct stat st;
  if(fd<0||fstat(fd,&st)||!S_ISREG(st.st_mode)||st.st_nlink!=1||st.st_size%8||st.st_size<SZ||st.st_size>=(1u<<27))fail("object file");
  size_t n=st.st_size;
  int j=atomic_load(&nf);
  if(j>=MAXFILES)fail("file table");
  File *f=&files[j];
  f->start=mapped(path,n);
  if(!f->start){close(fd);fprintf(stderr,"Unmapped %s kept resident\n",path);return lean_io_result_mk_ok(lean_box(0));}
  f->size=n;byte *raw=(byte *)f->start;
  byte *ref=mmap(NULL,n,PROT_READ,MAP_PRIVATE,fd,0);close(fd);
  if(ref==MAP_FAILED)fail("input map");
  if(memcmp(ref,raw,n)){
    munmap(ref,n);fprintf(stderr,"Relocated %s kept resident\n",path);return lean_io_result_mk_ok(lean_box(0));
  }
  if(!j)init();
  memcpy(&f->base,raw+80,8);
  f->blocks=calloc((n+SZ-1)/SZ,sizeof(Chunk));
  if(!f->blocks)fail("metadata");
  byte enc[2*SZ],out[2*SZ],check[SZ],tmp[2*SZ];
  for(size_t off=0;off<n;off+=SZ){
    int i=off/SZ;
    size_t len=sizeAt(f,i);
    Chunk *b=&f->blocks[i];
    int z=encode((u*)(raw+off),enc,len/8,f->base,n,off);
    size_t l=ZSTD_compress(out,sizeof out,enc,z,1);
    if(ZSTD_isError(l))fail("compression");
    b->data=malloc(l); if(!b->data)fail("cache capacity");
    b->len=l;memcpy(b->data,out,l);packed+=l;
    SHA256(raw+off,len,b->hash);
    restore(f,i,check,tmp);
    if(memcmp(check,ref+off,len))fail("compression roundtrip");
  }
  munmap(ref,n);
  total+=n;
  atomic_store(&nf,j+1);
  if(mmap(raw,n,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0)!=raw)fail("park");
  if(j%40==0)fprintf(stderr,"Storage files %d packed %lu source %lu faults %lu\n",j+1,packed,total,misses);
  return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res l_park___boxed(lean_obj_arg s,lean_obj_arg w) {
  lean_obj_res r=q7_storage_park(s);
  lean_dec(s);return r;
}
