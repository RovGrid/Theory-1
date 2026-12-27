import Mathlib

/- ROVGRID_Hopf160Concrete | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_Hopf160Concrete.lean | historical check 49104890823 -/
section
namespace ROVGRID.Hopf160Concrete
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators

-- Concrete rational averaging matrices. Labels need not be surjective.
def classSize {n : ℕ} (p : Fin n → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun k => a = p k)).card

def avg {n : ℕ} (p : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if p i = p j then 1 / (classSize p (p i) : ℚ) else 0

theorem classSize_pos {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    0 < classSize p (p i) := by
  unfold classSize
  exact Finset.card_pos.mpr ⟨i, by simp⟩

theorem avg_row_sum {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    ∑ j, avg p i j = 1 := by
  have hn : (classSize p (p i) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (classSize_pos p i))
  change (∑ j : Fin n, if p i = p j then 1 / (classSize p (p i) : ℚ) else 0) = 1
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (classSize p (p i) : ℚ) * (1 / (classSize p (p i) : ℚ)) = 1
  field_simp

theorem avg_transpose {n : ℕ} (p : Fin n → ℕ) :
    (avg p).transpose = avg p := by
  ext i j
  by_cases h : p i = p j
  · simp [avg, h]
  · simp [avg, h, Ne.symm h]

theorem avg_nested {n : ℕ} (p q : Fin n → ℕ)
    (h : ∀ i j, p i = p j → q i = q j) :
    avg p * avg q = avg q := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    (∑ k, avg p i k * avg q k j) = ∑ k, avg p i k * avg q i j := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : p i = p k
      · have hq := h i k hk
        have he : avg q k j = avg q i j := by simp [avg, hq]
        rw [he]
      · simp [avg, hk]
    _ = avg q i j := by rw [← Finset.sum_mul, avg_row_sum, one_mul]

theorem avg_nested_reverse {n : ℕ} (p q : Fin n → ℕ)
    (h : ∀ i j, p i = p j → q i = q j) :
    avg q * avg p = avg q := by
  have ht := congrArg Matrix.transpose (avg_nested p q h)
  simpa only [Matrix.transpose_mul, avg_transpose] using ht

theorem avg_idempotent {n : ℕ} (p : Fin n → ℕ) :
    avg p * avg p = avg p := avg_nested p p (fun _ _ h => h)

-- Reindex the 40 fibers consecutively by the four base orbits (8,8,8,16).
-- This realizes the nested partition; the Hopf coordinate enumeration
-- establishing these sizes remains a separate finite certificate.
def fiber (i : Fin 160) : ℕ := i.val / 4
def orbit (i : Fin 160) : ℕ := min (fiber i / 8) 3
def global (_ : Fin 160) : ℕ := 0
def F : Matrix (Fin 160) (Fin 160) ℚ := avg fiber
def G : Matrix (Fin 160) (Fin 160) ℚ := avg orbit
def J : Matrix (Fin 160) (Fin 160) ℚ := avg global
def P : Matrix (Fin 160) (Fin 160) ℚ := F-G
def Q : Matrix (Fin 160) (Fin 160) ℚ := P+J

theorem fg : F*G=G := avg_nested fiber orbit (by intro i j h; simp [orbit, h])
theorem gf : G*F=G := avg_nested_reverse fiber orbit (by intro i j h; simp [orbit, h])
theorem fj : F*J=J := avg_nested fiber global (by intros; rfl)
theorem jf : J*F=J := avg_nested_reverse fiber global (by intros; rfl)
theorem gj : G*J=J := avg_nested orbit global (by intros; rfl)
theorem jg : J*G=J := avg_nested_reverse orbit global (by intros; rfl)
theorem ff : F*F=F := avg_idempotent fiber
theorem gg : G*G=G := avg_idempotent orbit
theorem jj : J*J=J := avg_idempotent global

theorem pp : P*P=P := by
  unfold P
  calc
    (F-G)*(F-G) = F*F-F*G-G*F+G*G := by noncomm_ring
    _ = F-G := by rw [ff,fg,gf,gg]; abel

theorem qq : Q*Q=Q := by
  have hpj : P*J=0 := by unfold P; rw [sub_mul,fj,gj,sub_self]
  have hjp : J*P=0 := by unfold P; rw [mul_sub,jf,jg,sub_self]
  unfold Q
  calc
    (P+J)*(P+J)=P*P+P*J+J*P+J*J := by noncomm_ring
    _ = P+J := by rw [pp,hpj,hjp,jj]; abel

-- Standard linear algebra: rank of an idempotent equals its trace.
theorem rank_cast_eq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (h : A*A=A) : (A.rank : ℚ) = A.trace := by
  have he : IsIdempotentElem A.mulVecLin := by
    change A.mulVecLin.comp A.mulVecLin = A.mulVecLin
    rw [← Matrix.mulVecLin_mul, h]
  have ht := (LinearMap.IsIdempotentElem.isProj_range A.mulVecLin he).trace
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at ht
  exact ht.symm

-- Exact computation of traces, checked by the kernel, not native_decide.
theorem trace_F : F.trace = 40 := by
  change (∑ i : Fin 160, avg fiber i i) = 40
  simp only [avg]
  decide +kernel

theorem trace_G : G.trace = 4 := by
  change (∑ i : Fin 160, avg orbit i i) = 4
  simp only [avg]
  decide +kernel

theorem trace_J : J.trace = 1 := by
  change (∑ i : Fin 160, avg global i i) = 1
  simp only [avg]
  decide +kernel

theorem rank_F : F.rank = 40 := by
  have h := rank_cast_eq_trace F ff
  rw [trace_F] at h
  exact_mod_cast h
theorem rank_G : G.rank = 4 := by
  have h := rank_cast_eq_trace G gg
  rw [trace_G] at h
  exact_mod_cast h
theorem rank_J : J.rank = 1 := by
  have h := rank_cast_eq_trace J jj
  rw [trace_J] at h
  exact_mod_cast h
theorem rank_P : P.rank = 36 := by
  have h := rank_cast_eq_trace P pp
  have ht : P.trace = 36 := by
    unfold P
    rw [Matrix.trace_sub, trace_F, trace_G]
    norm_num
  rw [ht] at h
  exact_mod_cast h
theorem rank_Q : Q.rank = 37 := by
  have h := rank_cast_eq_trace Q qq
  have ht : Q.trace = 37 := by
    unfold Q P
    rw [Matrix.trace_add, Matrix.trace_sub, trace_F, trace_G, trace_J]
    norm_num
  rw [ht] at h
  exact_mod_cast h

theorem concrete_ranks : F.rank=40 ∧ G.rank=4 ∧ J.rank=1 ∧ P.rank=36 ∧ Q.rank=37 :=
  ⟨rank_F,rank_G,rank_J,rank_P,rank_Q⟩

theorem symmetric_P : P.transpose = P := by
  simp [P, F, G, Matrix.transpose_sub, avg_transpose]

theorem symmetric_Q : Q.transpose = Q := by
  simp [Q, J, Matrix.transpose_add, symmetric_P, avg_transpose]

theorem Q_minus_P : Q-P=J := by
  unfold Q
  abel

#print axioms symmetric_P
#print axioms symmetric_Q
#print axioms Q_minus_P
#print axioms pp
#print axioms qq
#print axioms avg_nested
#print axioms avg_transpose
#print axioms rank_cast_eq_trace
#print axioms trace_F
#print axioms trace_G
#print axioms trace_J
#print axioms rank_F
#print axioms rank_G
#print axioms rank_J
#print axioms rank_P
#print axioms rank_Q
#print axioms concrete_ranks

end ROVGRID.Hopf160Concrete
end
