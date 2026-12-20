import subprocess,time,resource,os
os.chdir(os.path.dirname(os.path.abspath(__file__))); subprocess.run(['../../build/zepto','build','p.zepto','-o','/tmp/p1'],check=True); subprocess.run(['go','build','-o','/tmp/p2','p.go'],check=True); subprocess.run(['cc','-O2','-o','/tmp/p3','p.c'],check=True)
print(f"{'':8}{'Zepto':>8}{'Go':>8}{'C -O2':>8}   Zepto/Go Zepto/C")
for k in('sieve','lcs','matmul','map'):
    t=[];o=set()
    for b in('p1','p2','p3'):
        best=9
        for _ in range(5):
            s=time.time(); out=subprocess.run(['/tmp/'+b,k],capture_output=True,text=True).stdout; best=min(best,time.time()-s)
        t.append(best); o.add(out.strip().split('.')[0][:6])
    print(f"{k:8}"+''.join(f"{x:8.2f}" for x in t),f"  {t[0]/t[1]:.2f}x  {t[0]/t[2]:.2f}x", 'same answer' if len(o)==1 else o)
