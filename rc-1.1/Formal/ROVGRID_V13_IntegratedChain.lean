import ROVGRID_GeometricAtlas
import ROVGRID_V13_ClosureAudit

/- Source: rg_extract/latest_repo/ROVGRID_V13_IntegratedChain.lean -/
section
namespace ROVGRID.V13Integrated
open ROVGRID
set_option maxHeartbeats 0

/-- Connect the existing shell balance to the dynamic parameter via the
triangular identification. This identification is an explicit bridge rule. -/
theorem shell_to_dynamic (A : ℕ) (k n : ℚ)
    (h : SingleClosure.SingleAdmissible A k)
    (hn : 0 ≤ n) (hq : DynamicClosure.q n=FoundationAudit.halfA A k) :
    A=3 ∧ k=2 ∧ n=16 := by
  obtain ⟨ha,hk,hbal⟩ := h
  obtain ⟨hA,hK⟩ := (SingleClosure.single_closure A k ha hk).mp hbal
  have hc := SingleClosure.foundation_single A k ha hk hbal
  have htri : n*(n+1)/2=136 := by
    change DynamicClosure.q n=136
    exact hq.trans hc.2.2.2.1
  exact ⟨hA,hK,V13Chain.triangular_inverse n hn htri⟩

theorem shell_to_box (A : ℕ) (k n : ℚ)
    (h : SingleClosure.SingleAdmissible A k)
    (hn : 0 ≤ n) (hq : DynamicClosure.q n=FoundationAudit.halfA A k) :
    GeometricAtlas.boxX n=8 ∧ GeometricAtlas.boxY n=20 ∧
    GeometricAtlas.boxZ n=26 ∧ GeometricAtlas.boxArea n=FoundationAudit.shellA A ((A:ℚ)*k) ∧
    4*(GeometricAtlas.boxX n+GeometricAtlas.boxY n+GeometricAtlas.boxZ n)=216 := by
  have hh := shell_to_dynamic A k n h hn hq
  obtain ⟨ha,hk,hbal⟩ := h
  have hf := SingleClosure.foundation_single A k ha hk hbal
  have hd := GeometricAtlas.box_dimensions
  rw [hh.2.2]
  exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1.trans hf.2.2.2.2.1.symm,hd.2.2.2.2⟩

/-- One checked implication from the original admissible shell through the
explicit triangular bridge, geometry, radix and normalized bit overlap. -/
theorem integrated_chain (A : ℕ) (k n : ℚ)
    (h : SingleClosure.SingleAdmissible A k)
    (hn : 0 ≤ n) (hq : DynamicClosure.q n=FoundationAudit.halfA A k)
    (B u v : ℤ)
    (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hcycl : B^2+B+1=3*(3*(A:ℤ)^2+3*(A:ℤ)+1))
    (hr1 : u^2+6*u=520) (hr2 : 2*v^2+8=520) :
    A=3 ∧ k=2 ∧ n=16 ∧
    GeometricAtlas.boxX n=8 ∧ GeometricAtlas.boxY n=20 ∧ GeometricAtlas.boxZ n=26 ∧
    B=10 ∧ u=20 ∧ v=16 ∧ (888:ℕ) &&& 136=8 ∧ (111:ℕ) &&& 17=1 := by
  obtain ⟨ha,hk,hn16⟩ := shell_to_dynamic A k n h hn hq
  have hb := shell_to_box A k n h hn hq
  have hbase := V13Audit.radix_anchor (A:ℤ) B (by positivity) hB hcycl
  rw [ha] at hbase
  norm_num at hbase
  exact ⟨ha,hk,hn16,hb.1,hb.2.1,hb.2.2.1,hbase,
    V13Chain.radix_unique_160 u hu hr1,V13Chain.radix_unique_208 v hv hr2,
    V13Audit.bindu.1,V13Audit.bindu.2.2.2.1⟩

#print axioms shell_to_dynamic
#print axioms shell_to_box
#print axioms integrated_chain
end ROVGRID.V13Integrated
end
