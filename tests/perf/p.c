#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static long sieve(long n){char*p=malloc(n+1);memset(p,1,n+1);long c=0;for(long i=2;i<=n;i++)if(p[i]){c++;for(long j=i*i;j<=n;j+=i)p[j]=0;}return c;}
static long lcs(long n){long x=12345;char*a=malloc(n),*b=malloc(n);for(long i=0;i<n;i++){x=(x*1103515245+12345)%2147483648;a[i]=97+x/65536%4;}for(long i=0;i<n;i++)b[i]=a[n-1-i];
 long*prev=calloc(n+1,8);for(long i=0;i<n;i++){long*cur=calloc(n+1,8);for(long j=0;j<n;j++)cur[j+1]=a[i]==b[j]?prev[j]+1:(prev[j+1]>cur[j]?prev[j+1]:cur[j]);free(prev);prev=cur;}return prev[n];}
static double matmul(long n){double*a=malloc(n*n*8),*b=malloc(n*n*8);for(long i=0;i<n;i++)for(long j=0;j<n;j++){a[i*n+j]=i*j%7;b[i*n+j]=i+j;}double t=0;double*o=malloc(n*8);
 for(long i=0;i<n;i++){memset(o,0,n*8);for(long k=0;k<n;k++){double f=a[i*n+k];double*bk=b+k*n;for(long j=0;j<n;j++)o[j]+=f*bk[j];}for(long j=0;j<n;j++)t+=o[j];}return t;}
static long counts(long n){long cap=1<<20;long*k=malloc(cap*8),*v=calloc(cap,8);memset(k,-1,cap*8);long c=0;for(long i=0;i<n;i++){long x=i*7919%500009;unsigned long h=(x*11400714819323198485ul)>>44;while(k[h]!=-1&&k[h]!=x)h=(h+1)&(cap-1);if(k[h]==-1){k[h]=x;c++;}v[h]++;}return c;}
int main(int c,char**v){if(!strcmp(v[1],"sieve"))printf("%ld\n",sieve(30000000));if(!strcmp(v[1],"lcs"))printf("%ld\n",lcs(12000));if(!strcmp(v[1],"matmul"))printf("%.1f\n",matmul(600));if(!strcmp(v[1],"map"))printf("%ld\n",counts(10000000));}
