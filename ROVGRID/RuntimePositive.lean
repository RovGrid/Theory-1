import Mathlib
namespace ROVGRID.RuntimePositive
theorem basic : True := True.intro
theorem intRefl (x : Int) : x = x := rfl
theorem ratRefl (x : ℚ) : x = x := rfl
theorem intAdd (x : Int) : x + 0 = x := add_zero x
theorem ratAdd (x : ℚ) : x + 0 = x := add_zero x
end ROVGRID.RuntimePositive
