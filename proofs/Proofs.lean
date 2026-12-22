import Zepto.CheckProof
import Zepto.Needs
import Zepto.Env
import Zepto.CasesX86
import Zepto.Example
/-! Everything that is proven. `lake build` prints what each main theorem rests on: the three axioms of Lean and nothing else. -/
open Zepto

#print axioms checkFn_sound
#print axioms checkX86_sound
#print axioms needs_all
#print axioms Ahead.needs
