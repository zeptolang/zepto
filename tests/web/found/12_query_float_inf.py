"""A float query parameter accepts "inf", "nan", "Infinity" and "1e999". The route goes on with a value
that JSON cannot hold, so storing or returning it ends in 500 ("JSON has no inf"). In a JSON body the
same values are refused with 400. SPEC: "A missing, mistyped or forbidden value is answered with 400"."""
from found import Checks, compile_or_fixed, service, start, verdict

prog = compile_or_fixed(service('''
table Price { value: float }
route POST "/prices" (value: float) -> 201 Price { return Price.add(value=value) }
route GET "/echo" (value: float) -> {str: float} { return {"value": value} }
'''))
c, s = Checks("12"), start(prog)
for v in ["inf", "-inf", "nan", "Infinity", "1e999", "-1e999", "NaN"]:
    a, b = s.post(f"/prices?value={v}"), s.get(f"/echo?value={v}")
    c(a.status < 500 and b.status < 500, f"value={v}: an answer below 500", (a.status, b.status))
c(s.post("/prices?value=1.5").status == 201, "value=1.5 is stored")
s.close()
verdict(c)
