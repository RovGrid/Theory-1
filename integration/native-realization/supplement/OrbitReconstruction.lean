import OfficialDictionary

namespace ROVGRID.OrbitReconstruction
open ROVGRID.SpectralGeometricBridge ROVGRID.NormBridge

abbrev Data (N : Nat) := Coeff (Fin N)
abbrev Means (N : Nat) := Fin N → Fin N → Int

def anchor {N : Nat} (a b : Fin N) (k : Q4) : Prop := a ≤ b ∧ k = z
instance {N : Nat} (a b : Fin N) (k : Q4) : Decidable (anchor a b k) :=
  inferInstanceAs (Decidable (a≤b ∧ k=z))

def mean8 {N : Nat} (f : Data N) : Means N :=
  fun a b => sum4 (f a b) + sum4 (f b a)

def residual {N : Nat} (f : Data N) : Data N :=
  fun a b k => if anchor a b k then 0 else 8*f a b k - mean8 f a b

def recover {N : Nat} (μ : Means N) (r : Data N) : Data N :=
  fun a b k =>
    if anchor a b k then
      if a = b then μ a b - sum4 (r a b)
      else μ a b - sum4 (r a b) - sum4 (r b a)
    else μ a b + r a b k

def SymMeans {N : Nat} (μ : Means N) : Prop := ∀ a b, μ a b = μ b a
def AnchorFree {N : Nat} (r : Data N) : Prop :=
  ∀ a b k, anchor a b k → r a b k = 0

theorem mean_sym {N : Nat} (f : Data N) : SymMeans (mean8 f) := by
  intro a b; simp [mean8,Int.add_comm]

theorem residual_anchor_zero {N : Nat} (f : Data N) : AnchorFree (residual f) := by
  intro a b k h; simp [residual,h]

theorem reconstruct {N : Nat} (f : Data N) (a b : Fin N) (k : Q4) :
    recover (mean8 f) (residual f) a b k = 8*f a b k := by
  by_cases h : anchor a b k
  · obtain ⟨hab,hk⟩ := h
    subst k
    by_cases heq : a=b
    · subst b
      simp [recover,residual,anchor,z,sum4,mean8] <;> omega
    · have hba : ¬ b ≤ a := by
        intro hba
        have he := Fin.ext (by omega : a.val = b.val)
        exact heq he
      simp [recover,residual,anchor,z,hab,heq,hba,sum4,mean8] <;> omega
  · simp [recover,residual,h] <;> omega

theorem reconstruct_all {N : Nat} (f : Data N) :
    recover (mean8 f) (residual f) = fun a b k => 8*f a b k := by
  funext a b k
  exact reconstruct f a b k

theorem mean_recover {N : Nat} (μ : Means N) (r : Data N)
    (hs : SymMeans μ) (hr : AnchorFree r) :
    ∀ a b, mean8 (recover μ r) a b = 8*μ a b := by
  have ordered (a b : Fin N) (hab : a≤b) :
      mean8 (recover μ r) a b = 8*μ a b := by
    have h0 := hr a b z ⟨hab,rfl⟩
    by_cases heq : a=b
    · subst b
      simp [mean8,recover,anchor,z,sum4] at h0 ⊢
      omega
    · have hba : ¬ b≤a := by
        intro hn
        exact heq (Fin.ext (by omega))
      have hsym := hs a b
      simp [mean8,recover,anchor,z,sum4,hab,hba,heq] at h0 ⊢
      omega
  intro a b
  by_cases hab : a≤b
  · exact ordered a b hab
  · have hba : b≤a := by omega
    rw [mean_sym (recover μ r) a b,ordered b a hba,hs b a]

theorem residual_recover {N : Nat} (μ : Means N) (r : Data N)
    (hs : SymMeans μ) (hr : AnchorFree r) :
    residual (recover μ r) = fun a b k => 8*r a b k := by
  funext a b k
  by_cases h : anchor a b k
  · simp [residual,h,hr a b k h]
  · simp [residual,recover,h,mean_recover μ r hs hr]
    omega

-- Arbitrary means and arbitrary non-anchor residual coordinates are
-- independent: the readout after recovery is just the original data
-- multiplied by the common scale. No extra constraints on residuals.
theorem coordinate_surjectivity_scaled {N : Nat} (μ : Means N) (r : Data N)
    (hs : SymMeans μ) (hr : AnchorFree r) :
    (∀ a b, mean8 (recover μ r) a b = 8*μ a b) ∧
    residual (recover μ r) = (fun a b k => 8*r a b k) :=
  ⟨mean_recover μ r hs hr,residual_recover μ r hs hr⟩

theorem readout_injective {N : Nat} (f g : Data N)
    (hm : mean8 f = mean8 g) (hr : residual f = residual g) : f=g := by
  have h := congrArg (fun m => recover m (residual f)) hm
  rw [hr,reconstruct_all g] at h
  rw [← hr,reconstruct_all f] at h
  funext a b k
  have hh := congrFun (congrFun (congrFun h a) b) k
  omega

def gridMean (N : Nat) (f : Grid N) := mean8 (gridTransport N f)
def gridResidual (N : Nat) (f : Grid N) := residual (gridTransport N f)
def gridRestore (N : Nat) (μ : Means N) (r : Data N) : Grid N :=
  gridRecover N (recover μ r)

theorem physical_coordinate_reconstruction (N : Nat) (f : Grid N)
    (x y : Fin (N+N)) :
    gridRestore N (gridMean N f) (gridResidual N f) x y = 8*f x y := by
  simp [gridRestore,gridMean,gridResidual,gridRecover,reconstruct,
    gridTransport,unfold_fold]

theorem kernel_iff_zero_means (N : Nat) (f : Grid N) :
    (∀ x y, gridD4 N f x y = 0) ↔ ∀ a b, gridMean N f a b = 0 := by
  constructor
  · intro h a b
    have hh := congrFun (congrFun (congrFun (grid_transport_d4 N f) a) b) z
    change gridD4 N f (unfoldCoord N a false) (unfoldCoord N b false) =
      gridMean N f a b at hh
    rw [h] at hh
    exact hh.symm
  · intro h x y
    let a := foldRadius N x
    let b := foldRadius N y
    let k : Q4 := (foldSign N x,foldSign N y)
    have hh := congrFun (congrFun (congrFun (grid_transport_d4 N f) a) b) k
    change gridD4 N f (unfoldCoord N a k.1) (unfoldCoord N b k.2) =
      gridMean N f a b at hh
    simpa [a,b,k,unfold_fold,h] using hh

-- On the diagonal the four orbit coordinates recover from one mean
-- and the three non-anchor residual coordinates; off-diagonal there
-- are eight coordinates and seven independent non-anchor residuals.
-- Reconstructing an anchor introduces a cross term in the metric.
theorem diagonal_metric {N : Nat} (μ : Means N) (r : Data N)
    (hr : AnchorFree r) (a : Fin N) :
    sum4 (fun k => sq (recover μ r a a k)) =
      4*sq (μ a a) + sum4 (fun k => sq (r a a k)) + sq (sum4 (r a a)) := by
  have h0 := hr a a z ⟨by simp,rfl⟩
  simp [recover,anchor,z,sum4,sq] at h0 ⊢
  grind

theorem off_diagonal_metric {N : Nat} (μ : Means N) (r : Data N)
    (hs : SymMeans μ) (hr : AnchorFree r) (a b : Fin N) (hab : a<b) :
    sum4 (fun k => sq (recover μ r a b k)) +
    sum4 (fun k => sq (recover μ r b a k)) =
      8*sq (μ a b) + sum4 (fun k => sq (r a b k)) +
        sum4 (fun k => sq (r b a k)) + sq (sum4 (r a b)+sum4 (r b a)) := by
  have hle : a≤b := by omega
  have hba : ¬ b≤a := by omega
  have heq : a≠b := by intro h; subst b; omega
  have h0 := hr a b z ⟨hle,rfl⟩
  have hsym := hs b a
  simp [recover,anchor,z,sum4,sq,hle,hba,heq,hsym] at h0 ⊢
  grind

abbrev Cell (N : Nat) := Fin N × Fin N × Q4
def signs {N : Nat} (a b : Fin N) : List (Cell N) :=
  [(a,b,(false,false)),(a,b,(false,true)),(a,b,(true,false)),(a,b,(true,true))]

def orbit {N : Nat} (a b : Fin N) : List (Cell N) :=
  if a=b then signs a b else signs a b ++ signs b a

def sameOrbit {N : Nat} (x y : Cell N) : Prop :=
  (x.1=y.1 ∧ x.2.1=y.2.1) ∨ (x.1=y.2.1 ∧ x.2.1=y.1)

theorem orbit_lengths {N : Nat} (a b : Fin N) :
    (orbit a b).length = if a=b then 4 else 8 := by
  by_cases h : a=b <;> simp [orbit,signs,h]

theorem orbit_membership {N : Nat} (a b : Fin N) (x : Cell N) :
    x ∈ orbit a b ↔ sameOrbit (a,b,z) x := by
  obtain ⟨c,d,⟨s,t⟩⟩ := x
  by_cases h : a=b
  · subst b
    cases s <;> cases t <;> simp [orbit,signs,sameOrbit] <;> grind
  · cases s <;> cases t <;> simp [orbit,signs,sameOrbit,h] <;> grind

theorem orbit_unique_cells {N : Nat} (a b : Fin N) : (orbit a b).Nodup := by
  by_cases h : a=b <;> simp [orbit,signs,h] <;> grind

def representative {N : Nat} (a b : Fin N) : Cell N :=
  if a≤b then (a,b,z) else (b,a,z)

theorem representative_anchor {N : Nat} (a b : Fin N) :
    anchor (representative a b).1 (representative a b).2.1 (representative a b).2.2 := by
  by_cases h : a≤b
  · simp [representative,anchor,h]
  · have hb : b≤a := by omega
    simp [representative,anchor,h,hb]

theorem representative_unique {N : Nat} (a b : Fin N) (x : Cell N)
    (h : sameOrbit (a,b,z) x) (ha : anchor x.1 x.2.1 x.2.2) :
    x = representative a b := by
  obtain ⟨c,d,k⟩ := x
  change c≤d ∧ k=z at ha
  change (a=c ∧ b=d) ∨ (a=d ∧ b=c) at h
  obtain ⟨hcd,hk⟩ := ha
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · subst c; subst d; subst k
    simp [representative,hcd]
  · subst d; subst c; subst k
    by_cases hh : a≤b
    · have he : a=b := Fin.ext (by omega)
      subst b
      simp [representative]
    · simp [representative,hh]

def allCells (N : Nat) : List (Cell N) :=
  (List.finRange N).flatMap (fun a => (List.finRange N).flatMap (fun b => signs a b))

def isAnchor {N : Nat} (s : Cell N) : Bool := decide (anchor s.1 s.2.1 s.2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_counts_at_selected_level :
    (allCells 16).length = 1024 ∧
    ((allCells 16).filter isAnchor).length = 136 ∧
    ((allCells 16).filter (fun s => !isAnchor s)).length = 888 ∧
    ((allCells 16).filter (fun s => isAnchor s && decide (s.1=s.2.1))).length = 16 ∧
    ((allCells 16).filter (fun s => isAnchor s && decide (s.1≠s.2.1))).length = 120 := by
  decide

#print axioms orbit_lengths
#print axioms orbit_membership
#print axioms orbit_unique_cells
#print axioms representative_anchor
#print axioms representative_unique
#print axioms exact_counts_at_selected_level

#print axioms reconstruct_all
#print axioms coordinate_surjectivity_scaled
#print axioms readout_injective
#print axioms physical_coordinate_reconstruction
#print axioms kernel_iff_zero_means
#print axioms diagonal_metric
#print axioms off_diagonal_metric
end ROVGRID.OrbitReconstruction
