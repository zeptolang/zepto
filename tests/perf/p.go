package main
import ("fmt";"os")
func sieve(n int) int { p:=make([]bool,n+1); for i:=range p {p[i]=true}; c:=0; for i:=2;i<=n;i++ { if p[i] { c++; for j:=i*i;j<=n;j+=i { p[j]=false } } }; return c }
func lcs(n int) int { x:=12345; a:=make([]byte,n); for i:=range a { x=(x*1103515245+12345)%2147483648; a[i]=byte(97+x/65536%4) }; b:=make([]byte,n); for i:=range b {b[i]=a[n-1-i]}
 prev:=make([]int,n+1); for i:=0;i<n;i++ { cur:=make([]int,n+1); for j:=0;j<n;j++ { if a[i]==b[j] {cur[j+1]=prev[j]+1} else {cur[j+1]=max(prev[j+1],cur[j])} }; prev=cur }; return prev[n] }
func matmul(n int) float64 { a:=make([][]float64,n); b:=make([][]float64,n); for i:=range a { a[i]=make([]float64,n); b[i]=make([]float64,n); for j:=range a[i] { a[i][j]=float64(i*j%7); b[i][j]=float64(i+j) } }
 t:=0.0; for i:=0;i<n;i++ { row:=a[i]; out:=make([]float64,n); for k:=0;k<n;k++ { f:=row[k]; bk:=b[k]; for j:=0;j<n;j++ { out[j]+=f*bk[j] } }; for _,v:=range out {t+=v} }; return t }
func counts(n int) int { m:=map[int]int{}; for i:=0;i<n;i++ { m[i*7919%500009]++ }; return len(m) }
func main(){ switch os.Args[1] { case "sieve": fmt.Println(sieve(30000000)); case "lcs": fmt.Println(lcs(12000)); case "matmul": fmt.Println(matmul(600)); case "map": fmt.Println(counts(10000000)) } }
