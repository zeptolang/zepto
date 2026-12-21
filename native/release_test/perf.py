import subprocess,resource,os,time
W='/tmp'; z='build/zepto'
subprocess.run([z,'build','tests/perf/p.zepto','-o',W+'/go'],check=True); subprocess.run([z,'build','--native','tests/perf/p.zepto','-o',W+'/nat'],check=True)
subprocess.run('gcc -O2 -o /tmp/chand tests/perf/p.c -lm; RT_LIB= sh native/release_test/release.sh build/zepto tests/perf/p.zepto /tmp/rel; RT_FLAGS=-flto RT_LIB= sh native/release_test/release.sh build/zepto tests/perf/p.zepto /tmp/lto; cd tests/perf && go build -o /tmp/gohand p.go',shell=True)
def cpu(cmd):
    a=resource.getrusage(resource.RUSAGE_CHILDREN); r=subprocess.run(cmd,capture_output=True,text=True); b=resource.getrusage(resource.RUSAGE_CHILDREN); return b.ru_utime+b.ru_stime-a.ru_utime-a.ru_stime, r.stdout.strip()
names=['nat','rel','lto','go','gohand','chand']; print('%-8s'%'',*['%8s'%n for n in names])
for k in ('sieve','lcs','matmul','map'):
    row=[]; outs=set()
    for n in names:
        if not os.path.exists(f'{W}/{n}'): row.append(float('nan')); continue
        best=9; 
        for _ in range(4): t,o=cpu([f'{W}/{n}',k]); best=min(best,t)
        outs.add(o.split()[0] if o else 'EMPTY'); row.append(best)
    print('%-8s'%k,*['%8.3f'%x for x in row],outs)
print('load',os.getloadavg())
