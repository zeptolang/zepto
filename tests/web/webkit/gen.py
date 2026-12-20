"""Random templates for html"...", each with attacks as values: a real browser must see the same page structure
for every attack as for harmless values, and no address that runs code. Needs a Mac (WebKit); not part of run.sh.

    python3 tests/web/webkit/gen.py build/zepto build/cases.json SEED COUNT
    swift tests/web/webkit/run.swift build/cases.json tests/web/webkit/check.js        "n": 0 is what we want
"""
import random,subprocess,json,sys,os
from concurrent.futures import ThreadPoolExecutor
z, OUT, r, N = sys.argv[1], sys.argv[2], random.Random(int(sys.argv[3])), int(sys.argv[4])
TAGS=['a','b','p','div','img','svg','title','textarea','form','iframe','use','animate','set','button','style','script','math','math']
ATT=['href','src','title','action','xlink:href','values','to','data-x','class','formaction','alt','id','poster']
LIT=['x','java','javascript',':','/','?q=','#','&#58;','&colon;','&#','; ',' ','>','<','a>b','mailto:','tel:','https://x.test/','script:','data','&amp;','1 < 2','\t']
def value():
    return ''.join(r.choice([r.choice(LIT),'{s}','{s}','{t}','']) for _ in range(r.randint(0,4)))
def attr():
    q=r.choice(['"','"','"',"'",''])
    v=value()
    if q: v=v.replace(q,'')
    else: v=r.choice(['x','y'])
    return r.choice([' ',' ','\n','/','  '])+r.choice(ATT)+r.choice(['=','=','=',' = '])+q+v+q
def tag():
    t=r.choice(TAGS)
    return '<'+t+''.join(attr() for _ in range(r.randint(0,3)))+r.choice(['>','>','>','/>',' >'])
def piece():
    k=r.random()
    if k<.5: return tag()
    if k<.7: return '</'+r.choice(TAGS)+'>'
    if k<.9: return r.choice(LIT+['{s}','{t}'])
    return r.choice(['<!--','-->','<!-->','--!>','<![CDATA[',']]>','<?x ?>','<!x>','</ >','"',"'",'<','>','</'])
def tpl(): return ''.join(piece() for _ in range(r.randint(1,7)))
def lit(t): return t.replace('\\','\\\\').replace('"','\\"').replace('\n','\\n').replace('\t','\\t')
def ok(t):
    if '{s}' not in t and '{t}' not in t: return None
    f=f'/tmp/wk{os.getpid()}-{abs(hash(t))}.zepto'; open(f,'w').write('fn f(s: str, t: str) -> Html { return html"'+lit(t)+'" }\nfn main() {}\n')
    x=subprocess.run([z,'check',f],capture_output=True,text=True); os.remove(f)
    if x.returncode not in (0,1) or 'internal' in x.stderr: print('CRASH',t,x.stderr[:200],file=sys.stderr)
    if x.returncode==1 and not any(w in x.stderr for w in ('help:','cannot be inserted')): print('ODD',t,x.stderr[:200],file=sys.stderr)
    return t if x.returncode==0 else None
T=[tpl() for _ in range(N)]
with ThreadPoolExecutor(6) as ex: good=[t for t in ex.map(ok,T) if t]
ATK=[('java','script:alert(1)'),('javascript:alert(1)','x'),('"><img src=x onerror=alert(1)>','y'),("' onclick=alert(1) x='",'z'),('</textarea><script>a</script>','</title><b>'),
     ('javascript','alert(1)'),('--><script>a</script>','58'),('58',';alert(1)'),('x;javascript:alert(1)','/x;javascript:alert(1)'),('data:text/html,<script>a</script>','&colon;'),('\x01java\tscript:alert(1)',':alert(1)'),('&#106;avascript:a','colon;a'),(']]><img src=x onerror=a>','<a href=x>'),('java\nscript',':a'),('','javascript:a'),('/','/evil')]
src=''.join(f'fn f{i}(s: str, t: str) -> Html {{ return html"{lit(t)}" }}\n' for i,t in enumerate(good))
src+='fn main() {\n    let pairs = [("x", "y")'+''.join(f', ({json.dumps(a).replace(chr(92)+"u0001",chr(92)+"x01")}, {json.dumps(b)})' for a,b in ATK)+']\n    for p in pairs {\n        let s, t = p\n'
src+=''.join(f'        print(to_json(({i}, str(f{i}(s, t)))))\n' for i in range(len(good)))+'    }\n}\n'
open(OUT+'.zepto','w').write(src)
x=subprocess.run([z,'run',OUT+'.zepto'],capture_output=True,text=True)
if x.returncode: print(x.stderr[:800]); sys.exit(1)
rows=[json.loads(l) for l in x.stdout.splitlines()]; n=len(good)
out=[{'t':t,'base':rows[i][1],'atk':[rows[(k+1)*n+i][1] for k in range(len(ATK))]} for i,t in enumerate(good)]
json.dump({'cases':out,'atk':ATK},open(OUT,'w')); print(N,'templates,',n,'accepted,',n*len(ATK),'attacked pages')
