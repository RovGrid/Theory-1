import Lean
namespace RuntimeControl
theorem basic : True := True.intro
theorem coreName : Lean.Name.str .anonymous "example" = Lean.Name.str .anonymous "example" := rfl
theorem ctor : Bool.ctorIdx true = Bool.ctorIdx true := rfl
#print axioms basic
#print axioms coreName
#print axioms ctor
end RuntimeControl
