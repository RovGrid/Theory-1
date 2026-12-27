import GlueBridge
import Mathlib.Data.Finset.Sym

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/ExchangeBridge.lean -/
section
/-! ROVGRID 1.2: exchange decomposition of the natural lifted quotient.
Coordinates are unscaled Construction A coordinates, modulo 4. A state
(c,u) represents c+2u; u is reduced modulo the split code. All target
cardinalities are outputs of the definitions, not selection predicates.
The finite certificates are proposed for Lean kernel checking. -/
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev State := ℕ × ℕ

def label (h : Fin 256) (u : ℕ) : ℕ :=
  min (min u (Nat.xor u h.val))
      (min (Nat.xor u (Nat.xor h.val fullWord)) (Nat.xor u fullWord))

def upperLabels (h : Fin 256) : Finset ℕ :=
  (Finset.range (fullWord + 1)).image (label h)

def states (h : Fin 256) : Finset State :=
  words.product (upperLabels h)

-- Carries are essential: this is not componentwise binary addition.
def addLabel (h : Fin 256) (x y : State) : State :=
  (Nat.xor x.1 y.1, label h (Nat.xor (Nat.xor x.2 y.2) (x.1 &&& y.1)))

def torsion (h : Fin 256) : Finset State :=
  (states h).filter (fun z => addLabel h z z = (0,0))

def outside (h : Fin 256) : Finset State :=
  states h \ torsion h

-- Affine translations of the existing coordinate cube.
def translate (t : Fin 8) (w : ℕ) : ℕ :=
  ∑ i : Fin 8, bit w i.val * 2^(Nat.xor i.val t.val)

def crosses (h : Fin 256) (t : Fin 8) : Prop :=
  translate t h.val = Nat.xor h.val fullWord

instance (h : Fin 256) (t : Fin 8) : Decidable (crosses h t) :=
  inferInstanceAs (Decidable (translate t h.val = Nat.xor h.val fullWord))

def swap (h : Fin 256) (t : Fin 8) (z : State) : State :=
  (translate t z.1, label h (translate t z.2))

def fixed (h : Fin 256) (t : Fin 8) : Finset State :=
  (torsion h).filter (fun z => swap h t z = z)

def exchangeOrbits (h : Fin 256) (t : Fin 8) : Finset (Finset State) :=
  (torsion h).image (fun z => {z, swap h t z})

def pairedOrbits (h : Fin 256) (t : Fin 8) : Finset (Finset State) :=
  (exchangeOrbits h t).filter (fun o => o.card = 2)

-- One section's state space; upper words are quotiented by the section word.
def restrictWord (h : Fin 256) (w : ℕ) : ℕ := w &&& h.val

def localState (h : Fin 256) (z : State) : State :=
  (restrictWord h z.1,
   min (restrictWord h z.2) (Nat.xor (restrictWord h z.2) h.val))

def sectionStates (h : Fin 256) : Finset State :=
  (torsion h).image (localState h)

def sectionPair (h : Fin 256) (t : Fin 8) (z : State) : State × State :=
  (localState h z, localState h (swap h t z))

-- Factorized certificate: avoid materializing the 1024-state image in one kernel reduction.
theorem cuts_explicit : cuts = {15, 51, 60, 85, 90, 102, 105, 150, 153, 165, 170, 195, 204, 240} := by decide +kernel

theorem cut_values (h : Fin 256) (hh : h ∈ cuts) : h = 15 ∨ h = 51 ∨ h = 60 ∨ h = 85 ∨ h = 90 ∨ h = 102 ∨ h = 105 ∨ h = 150 ∨ h = 153 ∨ h = 165 ∨ h = 170 ∨ h = 195 ∨ h = 204 ∨ h = 240 := by
  rw [cuts_explicit] at hh
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hh

def low (h : Fin 256) : Finset ℕ := words.filter (fun c => label h c = 0)
def fword (h : Fin 256) (c : ℕ) := restrictWord h c
def fupper (h : Fin 256) (u : ℕ) :=
  min (restrictWord h u) (Nat.xor (restrictWord h u) h.val)
def gword (t : Fin 8) (c : ℕ) := translate t c
def gupper (h : Fin 256) (t : Fin 8) (u : ℕ) := label h (translate t u)

theorem torsion_product (h : Fin 256) :
    torsion h = (low h).product (upperLabels h) := by
  ext z
  rcases z with ⟨c,u⟩
  simp [torsion,states,low,addLabel,Finset.product_eq_sprod,and_assoc,and_left_comm,and_comm]

theorem local_product (h : Fin 256) :
    sectionStates h = ((low h).image (fword h)).product ((upperLabels h).image (fupper h)) := by
  unfold sectionStates
  rw [torsion_product, Finset.product_eq_sprod, Finset.product_eq_sprod]
  exact Finset.prodMap_image_product (fword h) (fupper h) (low h) (upperLabels h)

theorem low_card : ∀ h : Fin 256, h ∈ cuts → (low h).card=4 := by
  intro h hh
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem upper_card : ∀ h : Fin 256, h ∈ cuts → (upperLabels h).card=64 := by
  intro h hh
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem word_section_card : ∀ h : Fin 256, h ∈ cuts → ((low h).image (fword h)).card=2 := by
  intro h hh
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem upper_section_card : ∀ h : Fin 256, h ∈ cuts → ((upperLabels h).image (fupper h)).card=8 := by
  intro h hh
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem natural_card : ∀ h : Fin 256, h ∈ cuts → (states h).card = 1024 := by
  intro h hh
  rw [states,Finset.product_eq_sprod,Finset.card_product,words_card,upper_card h hh]

theorem torsion_card : ∀ h : Fin 256, h ∈ cuts → (torsion h).card = 256 := by
  intro h hh
  rw [torsion_product,Finset.product_eq_sprod,Finset.card_product,low_card h hh,upper_card h hh]

theorem outside_card (h : Fin 256) (hh : h ∈ cuts) : (outside h).card = 768 := by
  have hs : torsion h ⊆ states h := Finset.filter_subset _ _
  rw [outside,Finset.card_sdiff_of_subset hs,natural_card h hh,torsion_card h hh]

theorem section_card : ∀ h : Fin 256, h ∈ cuts → (sectionStates h).card = 16 := by
  intro h hh
  rw [local_product,Finset.product_eq_sprod,Finset.card_product,word_section_card h hh,upper_section_card h hh]


end ROVGRID.ExchangeBridge
end
