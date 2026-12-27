import Std
namespace ROVGRID.Temporal
def small (i : Nat) : Int := Int.ofNat ((i-1)%9+1)
def standard (i : Nat) : Int := small i * 10^((i-1)/9)
def ordinal (i : Nat) : Int := Int.ofNat i
def value (g : Nat → Int) (w : List Nat) := (w.map g).sum
-- Hebrew alphabet positions, with final letters normalized
def day := [10,6,13]
def week := [21,2,6,16]
def sabbath := [21,2,22]
def signed (g : Nat → Int) := value g sabbath + value g week - value g day
theorem vector : signed standard = 1024 ∧ signed ordinal = 61 ∧ signed small = 16 := by decide +kernel
theorem square : signed standard = 4 * (signed small)^2 := by
  rw [vector.1, vector.2.2]
  decide
theorem readings : signed ordinal = value standard [1,14,10] ∧
    signed ordinal = value ordinal [16,13,10,22] ∧
    signed small = value small [16,13,10,22] := by decide +kernel
theorem shifts :
    let u := [1,14,10]
    let v := value standard [5,6,1]
    value standard u + v = 73 ∧ value ordinal u + v = 37 ∧
    value small u + v = 19 ∧ value standard u - value ordinal u = 3*v := by decide +kernel
end ROVGRID.Temporal
