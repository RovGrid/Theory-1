import ExchangeTable_fixed_upper_card
import Exchange_fixed_word_card
import Exchange_low_closed
import ExchangeTable_upper_closed
import ExchangeTable_upper_involution_filter
import ExchangeTable_upper_pair_surj
import Exchange_word_closed
import Exchange_word_involution_filter
import Exchange_word_pair_surj
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem swap_closed : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (states h).image (swap h t) = states h := by
  intro h hh t ht
  unfold states
  simp only [Finset.product_eq_sprod]
  change (words ×ˢ upperLabels h).image (Prod.map (gword t) (gupper h t)) = _
  rw [Finset.prodMap_image_product,word_closed h hh t ht,upper_closed h hh t ht]

theorem swap_torsion_closed : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (torsion h).image (swap h t) = torsion h := by
  intro h hh t ht
  simp only [torsion_product,Finset.product_eq_sprod]
  change (low h ×ˢ upperLabels h).image (Prod.map (gword t) (gupper h t)) = _
  rw [Finset.prodMap_image_product,low_closed h hh t ht,upper_closed h hh t ht]

-- Componentwise involution certificates on bounded word sets.

private theorem swap_pointwise (h : Fin 256) (hh : h ∈ cuts) (t : Fin 8) (ht : crosses h t)
    (z : State) (hz : z ∈ states h) : swap h t (swap h t z) = z := by
  rcases z with ⟨c,u⟩
  have hmem : c ∈ words ∧ u ∈ upperLabels h := Finset.mem_product.mp hz
  have hc : gword t (gword t c) = c := by
    by_contra hn
    have hm : c ∈ words.filter (fun v => gword t (gword t v) ≠ v) := Finset.mem_filter.mpr ⟨hmem.1,hn⟩
    rw [Finset.card_eq_zero.mp (word_involution_filter h hh t ht)] at hm
    exact Finset.notMem_empty c hm
  have hu : gupper h t (gupper h t u) = u := by
    by_contra hn
    have hm : u ∈ (upperLabels h).filter (fun v => gupper h t (gupper h t v) ≠ v) := Finset.mem_filter.mpr ⟨hmem.2,hn⟩
    rw [Finset.card_eq_zero.mp (upper_involution_filter h hh t ht)] at hm
    exact Finset.notMem_empty u hm
  change (gword t (gword t c),gupper h t (gupper h t u))=(c,u)
  rw [hc,hu]

theorem swap_involutive : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    ((states h).filter (fun z => swap h t (swap h t z) ≠ z)).card = 0 := by
  intro h hh t ht
  apply Finset.card_eq_zero.mpr
  ext z
  constructor
  · intro hz
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
    exact False.elim (hn (swap_pointwise h hh t ht z hm))
  · intro hz
    exact False.elim (Finset.notMem_empty z hz)


private theorem product_pair_generic {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (A : Finset α) (B : Finset β)
    (f : α → γ) (g : α → α) (F : β → δ) (G : β → β)
    (ha : A.image (fun x => (f x, f (g x))) = (A.image f).product (A.image f))
    (hb : B.image (fun y => (F y, F (G y))) = (B.image F).product (B.image F)) :
    (A.product B).image (fun z => ((f z.1,F z.2),(f (g z.1),F (G z.2)))) =
      ((A.image f).product (B.image F)).product ((A.image f).product (B.image F)) := by
  ext z
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  constructor
  · intro hs
    obtain ⟨⟨x,y⟩,hm,he⟩ := Finset.mem_image.mp hs
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := he
    have hw : (a,c) ∈ A.image (fun x => (f x,f (g x))) := Finset.mem_image.mpr ⟨x,hx,Prod.ext h1 h3⟩
    have hu : (b,d) ∈ B.image (fun y => (F y,F (G y))) := Finset.mem_image.mpr ⟨y,hy,Prod.ext h2 h4⟩
    rw [ha] at hw
    rw [hb] at hu
    obtain ⟨ha1,hc1⟩ := Finset.mem_product.mp hw
    obtain ⟨hb1,hd1⟩ := Finset.mem_product.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha1,hb1⟩,Finset.mem_product.mpr ⟨hc1,hd1⟩⟩
  · intro hs
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hs
    obtain ⟨ha1,hb1⟩ := Finset.mem_product.mp hp
    obtain ⟨hc1,hd1⟩ := Finset.mem_product.mp hq
    have hw : (a,c) ∈ (A.image f).product (A.image f) := Finset.mem_product.mpr ⟨ha1,hc1⟩
    have hu : (b,d) ∈ (B.image F).product (B.image F) := Finset.mem_product.mpr ⟨hb1,hd1⟩
    rw [← ha] at hw
    rw [← hb] at hu
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hw
    obtain ⟨y,hy,hf⟩ := Finset.mem_image.mp hu
    simp only [Prod.mk.injEq] at he hf
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,Prod.ext (Prod.ext he.1 hf.1) (Prod.ext he.2 hf.2)⟩

theorem section_pair_surjective : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (torsion h).image (sectionPair h t) = (sectionStates h).product (sectionStates h) := by
  intro h hh t ht
  rw [torsion_product,local_product]
  exact product_pair_generic (low h) (upperLabels h) (fword h) (gword t)
    (fupper h) (gupper h t) (word_pair_surj h hh t ht) (upper_pair_surj h hh t ht)

theorem section_pair_swap : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    ((torsion h).filter (fun z => sectionPair h t (swap h t z) ≠ (sectionPair h t z).swap)).card = 0 := by
  intro h hh t ht
  apply Finset.card_eq_zero.mpr
  ext z
  constructor
  · intro hz
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
    have hstate := (Finset.mem_filter.mp hm).1
    exact False.elim (hn (by simp [sectionPair,swap_pointwise h hh t ht z hstate]))
  · intro hz
    exact False.elim (Finset.notMem_empty z hz)


theorem fixed_card : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (fixed h t).card = 16 := by
  intro h hh t ht
  have he : ((low h ×ˢ upperLabels h).filter (fun z : State => swap h t z = z)) =
      ((low h ×ˢ upperLabels h).filter (fun z : State => gword t z.1 = z.1 ∧ gupper h t z.2 = z.2)) := by
    apply Finset.filter_congr
    intro z _
    rcases z with ⟨c,u⟩
    change ((gword t c,gupper h t u)=(c,u)) ↔ (gword t c=c ∧ gupper h t u=u)
    simp only [Prod.mk.injEq]
  have hf := Finset.filter_product (s := low h) (t := upperLabels h)
    (fun c => gword t c=c) (fun u => gupper h t u=u)
  rw [fixed,torsion_product,Finset.product_eq_sprod,he,hf,
    Finset.card_product,fixed_word_card h hh t ht,fixed_upper_card h hh t ht]

-- Generic involution orbit counting; avoids reducing large Finsets of Finsets.
private def orb {α : Type*} [DecidableEq α] (σ : α → α) (x : α) : Finset α := {x,σ x}

private theorem orbit_fiber {α : Type*} [DecidableEq α] (S : Finset α) (σ : α → α)
    (hcl : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x)=x)
    (o : Finset α) (ho : o ∈ S.image (orb σ)) :
    S.filter (fun x => orb σ x = o) = o := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ho
  ext x
  constructor
  · intro hx
    have he := (Finset.mem_filter.mp hx).2
    have hx' : x ∈ orb σ x := by simp [orb]
    rwa [he] at hx'
  · intro hx
    simp [orb] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨ha,rfl⟩
    · exact Finset.mem_filter.mpr ⟨hcl a ha,by ext y; simp [orb,hinv a ha,or_comm]⟩

private theorem orbit_size {α : Type*} [DecidableEq α] (σ : α → α) (a : α) :
    (orb σ a).card=1 ∨ (orb σ a).card=2 := by
  by_cases h : σ a=a
  · left; simp [orb,h]
  · right; simp [orb,Ne.symm h]

private theorem involution_count {α : Type*} [DecidableEq α] (S : Finset α) (σ : α → α)
    (hcl : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x)=x) :
    let O := S.image (orb σ)
    let A := S.filter (fun x => σ x=x)
    let C := O.filter (fun o => o.card=2)
    O.card=A.card+C.card ∧ S.card=A.card+2*C.card := by
  dsimp
  let O := S.image (orb σ)
  let A := S.filter (fun x => σ x=x)
  let C := O.filter (fun o => o.card=2)
  let B := O.filter (fun o => o.card=1)
  have hB : B = A.image (fun x => ({x}:Finset α)) := by
    ext o
    constructor
    · intro ho
      obtain ⟨hm,hcard⟩ := Finset.mem_filter.mp ho
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      have hh : σ a=a := by
        by_contra hn
        have hc : (orb σ a).card=2 := by simp [orb,Ne.symm hn]
        omega
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩,by simp [orb,hh]⟩
    · intro ho
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨a,hm,by simp [orb,he]⟩,by simp⟩
  have hBc : B.card=A.card := by
    rw [hB,Finset.card_image_of_injective]
    intro a b h
    simpa using h
  have hor : B ∪ C=O := by
    ext o
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rcases orbit_size σ a with hs|hs
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,hs⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h,hs⟩))
  have hd : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro o h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    omega
  have hc : O.card=A.card+C.card := by
    rw [←hor,Finset.card_union_of_disjoint hd,hBc]
  have hsB : (∑ o ∈ B, o.card)=B.card := by
    calc
      _ = ∑ _o ∈ B, (1:ℕ) := Finset.sum_congr rfl (fun o ho => (Finset.mem_filter.mp ho).2)
      _ = B.card := by simp
  have hsC : (∑ o ∈ C, o.card)=2*C.card := by
    calc
      _ = ∑ _o ∈ C, (2:ℕ) := Finset.sum_congr rfl (fun o ho => (Finset.mem_filter.mp ho).2)
      _ = 2*C.card := by simp [Nat.mul_comm]
  have hs : S.card = A.card+2*C.card := by
    calc
      S.card = ∑ o ∈ O,(S.filter (fun x => orb σ x=o)).card := Finset.card_eq_sum_card_image (orb σ) S
      _ = ∑ o ∈ O,o.card := by
        apply Finset.sum_congr rfl
        intro o ho
        rw [orbit_fiber S σ hcl hinv o ho]
      _ = A.card+2*C.card := by rw [←hor,Finset.sum_union hd,hsB,hsC,hBc]
  exact ⟨hc,hs⟩

private theorem orbit_balance (h : Fin 256) (hh : h∈cuts) (t : Fin 8) (ht : crosses h t) :
    (exchangeOrbits h t).card = (fixed h t).card+(pairedOrbits h t).card ∧
    (torsion h).card = (fixed h t).card+2*(pairedOrbits h t).card := by
  have hcl : ∀ z ∈ torsion h, swap h t z ∈ torsion h := by
    intro z hz
    rw [←swap_torsion_closed h hh t ht]
    exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
  have hinv : ∀ z ∈ torsion h, swap h t (swap h t z)=z := by
    intro z hz
    exact swap_pointwise h hh t ht z (Finset.mem_filter.mp hz).1
  exact involution_count (torsion h) (swap h t) hcl hinv

theorem orbit_card : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (exchangeOrbits h t).card = 136 := by
  intro h hh t ht
  have hbal := orbit_balance h hh t ht
  rw [torsion_card h hh,fixed_card h hh t ht] at hbal
  omega

theorem paired_card : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (pairedOrbits h t).card = 120 := by
  intro h hh t ht
  have hbal := orbit_balance h hh t ht
  rw [torsion_card h hh,fixed_card h hh t ht] at hbal
  omega

-- Imported general unordered-pair count, independent of the target sizes.
theorem unordered_count {α : Type*} (s : Finset α) :
    s.sym2.card = (s.card + 1).choose 2 := Finset.card_sym2 s

theorem orbit_count_agrees_with_sym2 (h : Fin 256) (hh : h ∈ cuts)
    (t : Fin 8) (ht : crosses h t) :
    (exchangeOrbits h t).card = (sectionStates h).sym2.card := by
  rw [orbit_card h hh t ht, Finset.card_sym2, section_card h hh]
  decide

-- Generic decomposition of a rational-valued function under an involution.
def evenPart {α : Type*} (σ : α → α) (f : α → ℚ) (x : α) : ℚ :=
  (f x + f (σ x)) / 2

def oddPart {α : Type*} (σ : α → α) (f : α → ℚ) (x : α) : ℚ :=
  (f x - f (σ x)) / 2

theorem even_fixed {α : Type*} (σ : α → α) (hσ : Function.Involutive σ)
    (f : α → ℚ) (x : α) : evenPart σ f (σ x) = evenPart σ f x := by
  unfold evenPart
  rw [hσ x]
  ring

theorem odd_negated {α : Type*} (σ : α → α) (hσ : Function.Involutive σ)
    (f : α → ℚ) (x : α) : oddPart σ f (σ x) = -oddPart σ f x := by
  unfold oddPart
  rw [hσ x]
  ring

theorem parts_sum {α : Type*} (σ : α → α) (f : α → ℚ) (x : α) :
    evenPart σ f x + oddPart σ f x = f x := by
  unfold evenPart oddPart
  ring

-- Dimension counts: fixed points supply one even degree of freedom;
-- each two-element orbit supplies one even and one odd degree of freedom.
-- The identification with actual Module.finrank remains a separate lemma.
def evenCount (h : Fin 256) (t : Fin 8) : ℕ := (exchangeOrbits h t).card

def otherCount (h : Fin 256) (t : Fin 8) : ℕ :=
  (pairedOrbits h t).card + (outside h).card

theorem exchange_partition (h : Fin 256) (hh : h ∈ cuts)
    (t : Fin 8) (ht : crosses h t) :
    evenCount h t = 136 ∧ otherCount h t = 888 ∧
    evenCount h t + otherCount h t = (states h).card := by
  unfold evenCount otherCount
  rw [orbit_card h hh t ht, paired_card h hh t ht, outside_card h hh, natural_card h hh]
  decide

#print axioms section_pair_surjective
#print axioms section_pair_swap
#print axioms orbit_count_agrees_with_sym2
#print axioms even_fixed
#print axioms odd_negated
#print axioms parts_sum
#print axioms exchange_partition
end ROVGRID.ExchangeBridge
