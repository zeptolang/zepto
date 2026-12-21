import subprocess,glob,os,time
from concurrent.futures import ThreadPoolExecutor
z='build/zepto'; R='../../zepto-bench/results'; T='../../langbench/tasks'; rt='/tmp/rtm.a'
if os.path.exists(rt): os.remove(rt)
subprocess.run(f'RT_LIB={rt} sh native/release_test/release.sh {z} tests/native/consts.zepto /tmp/x1',shell=True,check=True)
fs=sorted(glob.glob(R+'/*-main-0.2.1/code/*/zepto/claude-*/s*/a1/main.zepto'))[::2]
def norm(s): return s
def one(a):
    i,f=a; task=f.split('/code/')[1].split('/')[0]; n,c=f'/tmp/m{i}n',f'/tmp/m{i}c'
    t0=time.time(); r=subprocess.run([z,'build','--native',f,'-o',n],capture_output=True,text=True); t1=time.time()
    if r.returncode: return task,'refused',r.stderr[:80],0,0
    r=subprocess.run(f'RT_LIB={rt} sh native/release_test/release.sh {z} {f} {c}',shell=True,capture_output=True,text=True); t2=time.time()
    if r.returncode: return task,'C BUILD',r.stderr[-300:],0,0
    bad=0; ins=sorted(glob.glob(f'{T}/{task}/tests/*.in'))[:12]; tn=tc=0
    for x in ins:
        a=time.time(); p=subprocess.run([n],stdin=open(x),capture_output=True,timeout=60); b=time.time(); q=subprocess.run([c],stdin=open(x),capture_output=True,timeout=60); e=time.time(); tn+=b-a; tc+=e-b
        bad+= p.stdout!=q.stdout or p.returncode!=q.returncode
    for x in (n,c): os.remove(x)
    return task,'same' if not bad else 'DIFFERS',f'{len(ins)} inputs',t1-t0,t2-t1-(t1-t0)
from collections import Counter
with ThreadPoolExecutor(4) as ex: rs=list(ex.map(one,enumerate(fs)))
print(Counter(r[1] for r in rs)); [print(*r[:3]) for r in rs if r[1] not in('same','refused')][:6]
ok=[r for r in rs if r[1]=='same']; ok.sort(key=lambda r:r[4]); print('build: own median %.0f ms, through C median %.2f s, worst %.2f s'%(1000*sorted(r[3] for r in ok)[len(ok)//2],ok[len(ok)//2][4],ok[-1][4]))
