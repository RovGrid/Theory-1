import Lean

namespace RovGrid.UST

-- No external arithmetic or proof engine is trusted by this interface.
structure Codec (α β : Type) where
  encode : α → β
  decode : β → α
  leftInv : ∀ x, decode (encode x) = x
  rightInv : ∀ y, encode (decode y) = y

def lift {α β γ δ : Type} (e : Codec α β) (d : Codec γ δ)
    (f : α → γ) (x : β) : δ := d.encode (f (e.decode x))

theorem lift_apply {α β γ δ : Type} (e : Codec α β) (d : Codec γ δ)
    (f : α → γ) (x : α) : lift e d f (e.encode x) = d.encode (f x) := by
  unfold lift
  rw [e.leftInv]

def lift₂ {α β γ δ ε ζ : Type} (e : Codec α β) (d : Codec γ δ)
    (o : Codec ε ζ) (f : α → γ → ε) (x : β) (y : δ) : ζ :=
  o.encode (f (e.decode x) (d.decode y))

theorem lift₂_apply {α β γ δ ε ζ : Type} (e : Codec α β) (d : Codec γ δ)
    (o : Codec ε ζ) (f : α → γ → ε) (x : α) (y : γ) :
    lift₂ e d o f (e.encode x) (d.encode y) = o.encode (f x y) := by
  unfold lift₂
  rw [e.leftInv, d.leftInv]

theorem lift_comp {α β γ δ ε ζ : Type} (e : Codec α β) (d : Codec γ δ)
    (o : Codec ε ζ) (f : α → γ) (g : γ → ε) (x : β) :
    lift d o g (lift e d f x) = lift e o (fun v => g (f v)) x := by
  unfold lift
  rw [d.leftInv]

def liftPred {α β : Type} (e : Codec α β) (p : α → Prop) (y : β) : Prop :=
  p (e.decode y)

theorem liftPred_iff {α β : Type} (e : Codec α β) (p : α → Prop) (x : α) :
    liftPred e p (e.encode x) ↔ p x := by
  unfold liftPred
  rw [e.leftInv]

theorem lift_injective_iff {α β γ δ : Type} (e : Codec α β) (d : Codec γ δ)
    (f : α → γ) (x y : α) :
    lift e d f (e.encode x) = lift e d f (e.encode y) ↔ f x = f y := by
  rw [lift_apply, lift_apply]
  constructor
  · intro h
    have h' := congrArg d.decode h
    rw [d.leftInv, d.leftInv] at h'
    exact h'
  · intro h
    exact congrArg d.encode h

inductive Op where
  | add | mul | growth | shell | balance | crt | overlap

def evalOp : Op → Int → Int → Int
  | .add, x, y => x + y
  | .mul, x, y => x * y
  | .growth, x, _ => x * (x - 1)
  | .shell, x, _ => 3 * x * (x + 1) + 1
  | .balance, a, m => m * a * (a - 3)
  | .crt, x, y => (481*x + 408*y) % 888
  | .overlap, x, _ => (x+1)^2

def scale (base level : Nat) : Int := Int.ofNat (base ^ level)

def Valid (base level : Nat) (op : Op) (x y X Y Z : Int) : Prop :=
  2 ≤ base ∧ X = scale base level * x ∧ Y = scale base level * y ∧
    Z = scale base level * evalOp op x y

def check (base level : Nat) (op : Op) (x y X Y Z : Int) : Bool :=
  decide (2 ≤ base ∧ X = scale base level * x ∧ Y = scale base level * y ∧
    Z = scale base level * evalOp op x y)

theorem check_sound (base level : Nat) (op : Op) (x y X Y Z : Int) :
    check base level op x y X Y Z = true ↔ Valid base level op x y X Y Z := by
  simp [check, Valid]

-- Positive and negative controls, checked by kernel reduction (not native_decide).
example : check 10 1 .mul 24 37 240 370 8880 = true := by decide
example : check 10 1 .mul 24 37 240 370 88800 = false := by decide
example : check 10 1 .mul 24 37 241 370 8880 = false := by decide
example : check 1 0 .add 1 2 1 2 3 = false := by decide

end RovGrid.UST
