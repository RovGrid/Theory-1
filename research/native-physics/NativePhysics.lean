import FiveLaws
import UST

/-!
Native structural derivations. No physical parameters or numerical readout
constants enter the structural operators. The finite audit is separate.
The Bindu laws are imported unchanged; the original Word and Symbol types
are not redefined or identified with physical particles.
-/
namespace ROVGRID.NativePhysics
open ROVGRID.AxisReverseComplement ROVGRID.Link
open RovGrid.UST

def outerCodec : Codec Word4 Five.Word where
  encode := send
  decode := back
  leftInv := Laws.conjugate.1
  rightInv := Laws.conjugate.2.1

def extensionCodec : Codec Word5 State where
  encode := lift5
  decode := lower5
  leftInv := Laws.extension.1
  rightInv := Laws.extension.2.1

def evolve {X : Type} (f : X → X) : Nat → X → X
  | .zero, x => x
  | .succ n, x => f (evolve f n x)

theorem evolve_transport {X Y : Type} (e : Codec X Y) (f : X → X)
    (n : Nat) (x : X) :
    evolve (lift e e f) n (e.encode x) = e.encode (evolve f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evolve]
    rw [ih, lift_apply]

theorem fixed_transport {X Y : Type} (e : Codec X Y) (f : X → X) (x : X) :
    lift e e f (e.encode x) = e.encode x ↔ f x = x := by
  rw [lift_apply]
  constructor
  · intro h
    have he := congrArg e.decode h
    simpa only [e.leftInv] using he
  · exact congrArg e.encode

theorem outer_step (w : Word4) :
    lift outerCodec outerCodec rc (send w) = Five.whole (send w) := by
  change lift outerCodec outerCodec rc (outerCodec.encode w) = _
  rw [lift_apply]
  exact Laws.conjugate.2.2 w

theorem extension_step (w : Word5) :
    lift extensionCodec extensionCodec rc5 (lift5 w) = action comp (lift5 w) := by
  change lift extensionCodec extensionCodec rc5 (extensionCodec.encode w) = _
  rw [lift_apply]
  exact (Laws.extension.2.2.1 comp).2 rfl w

theorem outer_period (n : Nat) (w : Word4) :
    evolve rc (.succ (.succ n)) w = evolve rc n w :=
  rc_involutive _

theorem extension_period (n : Nat) (w : Word5) :
    evolve rc5 (.succ (.succ n)) w = evolve rc5 n w :=
  rc5_involutive _

theorem extension_no_fixed (w : Word5) :
    rc5 w ≠ w := rc5_has_no_fixed w

-- Source-coordinate fibre; storing the centre is an exact repair of loss.
def attach (w : Word4) (c : Symbol) : Word5 := ⟨w.a,w.b,c,w.c,w.d⟩

theorem attach_drop (w : Word4) (c : Symbol) :
    dropCenter (attach w c) = w := by cases w; rfl

theorem attach_recover (w : Word5) : attach (dropCenter w) w.c = w := by
  cases w
  rfl

def centerCodec (outer : Word4) : Codec Symbol {w : Word5 // dropCenter w = outer} where
  encode c := ⟨attach outer c, attach_drop outer c⟩
  decode w := w.val.c
  leftInv c := rfl
  rightInv w := by
    apply Subtype.ext
    change attach outer w.val.c = w.val
    exact (congrArg (fun o : Word4 => attach o w.val.c) w.property.symm).trans
      (attach_recover w.val)

theorem projection_collision (w : Word4) (c d : Symbol) (h : c ≠ d) :
    dropCenter (attach w c) = dropCenter (attach w d) ∧ attach w c ≠ attach w d := by
  refine ⟨(attach_drop w c).trans (attach_drop w d).symm, ?_⟩
  intro he
  exact h (congrArg Word5.c he)

theorem projection_commutes (w : Word5) :
    dropCenter (rc5 w) = rc (dropCenter w) := dropCenter_equivariant w

theorem swap_fixed_iff (s : State) :
    action swap s = s ↔ Five.whole s.1 = s.1 ∧ s.2.1 = s.2.2 := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, (congrArg (fun t : State => t.2.1) h).symm⟩
  · rintro ⟨hv,hc⟩
    apply Prod.ext
    · exact hv
    · exact Prod.ext hc.symm hc

-- Stronger than an obstruction to bijective conjugacy.
theorem swap_not_conjugate (f : State → Word5)
    (h : ∀ s, f (action swap s) = rc5 (f s)) : False :=
  Laws.extension.2.2.2 f h

-- EXTERNAL COMPARISON ONLY: neither control choice is the native centre.
def externalControl (c : Bool) (s : Symbol) : Symbol := if c then swap s else s

theorem external_control_not_extension (c : Bool)
    (h : ∀ w, lift5 (rc5 w) = action (externalControl c) (lift5 w)) : False := by
  have eq := (Laws.extension.2.2.1 (externalControl c)).1 h
  let p : Symbol := (false,false)
  have hp : externalControl c p = p := by cases c <;> rfl
  exact comp_has_no_fixed p ((congrFun eq p).symm.trans hp)

-- Readout, not a premise of the source dynamics.
set_option maxRecDepth 100000 in
def states : List State := Five.words.flatMap fun w => symbols.map fun c => (w,c)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Expose the original product type to instance synthesis without changing the predicate.
private def pairEq {α β : Type} (da : DecidableEq α) (db : DecidableEq β) :
    DecidableEq (α × β) := fun a b =>
  match da a.1 b.1, db a.2 b.2 with
  | isTrue h, isTrue k => isTrue (Prod.ext h k)
  | isFalse h, _ => isFalse (fun e => h (congrArg Prod.fst e))
  | _, isFalse k => isFalse (fun e => k (congrArg Prod.snd e))

private def bitEq : DecidableEq Bool := inferInstance

private def symbolEq : DecidableEq Symbol := pairEq bitEq bitEq

private def wordEq : DecidableEq Five.Word :=
  pairEq bitEq (pairEq bitEq (pairEq bitEq (pairEq bitEq
    (pairEq bitEq (pairEq bitEq (pairEq bitEq bitEq))))))

def stateEqDec (s t : State) : Decidable (s = t) :=
  pairEq wordEq symbolEq s t

def fixedSwapStates : List State :=
  states.filter fun s => @decide (action swap s = s) (stateEqDec (action swap s) s)
theorem swap_count_structural :
    fixedSwapStates.length =
      symbols.length * symbols.length * (symbols.filter fun s => decide (swap s = s)).length := by
  decide +kernel

theorem numeric_readout :
    states.length = 1024 ∧ fixedSwapStates.length = 32 ∧
      ((states.map lower5).filter fun w => decide (rc5 w = w)).length = 0 := by
  decide +kernel

#print axioms evolve_transport
#print axioms fixed_transport
#print axioms outer_step
#print axioms extension_step
#print axioms outer_period
#print axioms extension_period
#print axioms centerCodec
#print axioms projection_collision
#print axioms projection_commutes
#print axioms swap_fixed_iff
#print axioms swap_not_conjugate
#print axioms external_control_not_extension
#print axioms swap_count_structural
#print axioms numeric_readout
end ROVGRID.NativePhysics
