// Reversible binary filter for zstd. The original block hashes are verified after decoding.
#include <stdint.h>
#include <string.h>
typedef uint64_t u;
typedef unsigned char byte;
int encode(const u *src,byte *dst,u n,u base,u size,u off) {
  byte *p=dst+n;
  for(u i=0;i<n;i++){
    u x=src[i],pos=off+i*8;
    if(x-base<size && !(x&7) && size<134217728){
      u y=x-base;
      if(pos-y<1440) dst[i]=(pos-y)/8;
      else if(y<524288) {dst[i]=180;y>>=3;memcpy(p,&y,2);p+=2;}
      else {dst[i]=181;y>>=3;memcpy(p,&y,3);p+=3;}
    }else if((x>>32)>=0x2000 && (x>>32)<0x2020){
       dst[i]=182+((x>>32)-0x2000);memcpy(p,&x,4);p+=4;
    }else if(x==0x0502002000000000ULL) dst[i]=214;
    else if(x==0) dst[i]=215;
    else if(x==0x0901001800000000ULL) dst[i]=216;
    else if(x==0x0001001000000000ULL) dst[i]=217;
    else if(x==0x0000000900000009ULL) dst[i]=218;
    else if(x==0xfa00006000000000ULL) dst[i]=219;
    else if(x==1) dst[i]=220;
    else {dst[i]=221;memcpy(p,&x,8);p+=8;}
  }
  return p-dst;
}
void decode(const byte *src,u *dst,u n,u base,u size,u off) {
  const byte *p=src+n;
  for(u i=0;i<n;i++){
    u x=0,c=src[i];
    if(c<180)x=base+off+i*8-c*8;
    else if(c<=181){int s=c==180?2:3;memcpy(&x,p,s);p+=s;x=base+x*8;}
    else if(c<214){memcpy(&x,p,4);p+=4;x|=(0x2000+c-182)<<32;}
    else if(c==214)x=0x0502002000000000ULL;
    else if(c==215)x=0;
    else if(c==216)x=0x0901001800000000ULL;
    else if(c==217)x=0x0001001000000000ULL;
    else if(c==218)x=0x0000000900000009ULL;
    else if(c==219)x=0xfa00006000000000ULL;
    else if(c==220)x=1;
    else {memcpy(&x,p,8);p+=8;}
    dst[i]=x;
  }
}
