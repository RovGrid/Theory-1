theory ROVGRID_Adversarial
  imports Complex_Main
begin

section \<open>Kernel-checked independent arithmetic and structural claims\<close>

text \<open>Source: ROVGRID_AffineCubeE8.affine_dimension_lock.
This is the dimension equation, not a derivation of self-duality from a point.\<close>

lemma dimension_gap_shifted:
  "2 * ((n::nat) + 5) < 2^(n+4)"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have step: "(2::nat)^(Suc n+4) = 2 * 2^(n+4)"
    by (simp add: power_Suc)
  show ?case unfolding step using Suc.IH by arith
qed

lemma dimension_lock:
  "2 * (a+1) = (2::nat)^a \<longleftrightarrow> a=3"
proof
  assume h: "2 * (a+1) = (2::nat)^a"
  show "a=3"
  proof (cases "a<4")
    case True
    then have "a=0 \<or> a=1 \<or> a=2 \<or> a=3" by arith
    with h show ?thesis by auto
  next
    case False
    have e4: "a-4+4=a" using False by arith
    have e5: "a-4+5=a+1" using False by arith
    have "2*(a+1)<(2::nat)^a"
      using dimension_gap_shifted[of "a-4"] by (simp only: e4 e5)
    with h show ?thesis by simp
  qed
next
  assume "a=3"
  then show "2*(a+1)=(2::nat)^a" by simp
qed

text \<open>At A=3, four times the exact shell residual of FoundationAudit.
Using reals strengthens this fixed-arity rational result. This is not yet
an independent proof of the full variable-arity shell bound.\<close>

definition residual3 :: "real \<Rightarrow> real" where
  "residual3 k =
     2*((3*k+1)^4-(3*k-1)^4) +
       ((2*k+1)^4-(2*k-1)^4) - 8*(4*k)^3"

lemma residual_factor:
  "residual3 k = -16*k*(k-2)*(k+2)"
  unfolding residual3_def by algebra

lemma positive_scale:
  fixes k :: real
  assumes "0<k" and "residual3 k=0"
  shows "k=2"
proof -
  have "-16*k*(k-2)*(k+2)=0"
    using assms(2) residual_factor[of k] by simp
  with assms(1) show ?thesis by (auto simp: mult_eq_zero; linarith)
qed

lemma selected_scale_exists: "residual3 2=0"
  by (simp add: residual_factor)

lemma zero_scale_is_degenerate: "residual3 0=0"
  by (simp add: residual_factor)

lemma conditional_core:
  fixes a :: nat and k :: real
  assumes "2*(a+1)=2^a" and "0<k" and "residual3 k=0"
  shows "a=3 \<and> k=2"
  using assms dimension_lock positive_scale by blast

text \<open>Source: ROVGRID_BinduNecessity.four_distinct.
Universal proof, not a finite-model search.\<close>

lemma independent_involutions:
  fixes T S :: "'a \<Rightarrow> 'a"
  assumes ht: "\<forall>x. T(T x)=x" and hs: "\<forall>x. S(S x)=x"
      and hc: "\<forall>x. T(S x)=S(T x)"
      and h1: "T b \<noteq> b" and h2: "S b \<noteq> b" and h3: "T b \<noteq> S b"
  shows "T b \<noteq> b \<and> S b \<noteq> b \<and> T b \<noteq> S b \<and>
         T(S b) \<noteq> b \<and> T(S b) \<noteq> T b \<and> T(S b) \<noteq> S b"
proof -
  have h4: "T(S b) \<noteq> b" using ht h3 by metis
  have h5: "T(S b) \<noteq> T b" using ht h2 by metis
  have h6: "T(S b) \<noteq> S b" using hc hs h1 by metis
  from h1 h2 h3 h4 h5 h6 show ?thesis by blast
qed

text \<open>Exact counterexample: the frame and pairwise face sum do not
select the cuboid without the additional geometric selection rule.\<close>

lemma competing_cuboid:
  "(8::nat)+20+26=10+16+28 \<and>
   8*20+8*26+20*26=888 \<and>
   (10::nat)*16+10*28+16*28=888 \<and>
   (8::nat,20::nat,26::nat) \<noteq> (10,16,28)"
  by simp

lemma root_frame_counts:
  "(32::nat)^2=1024 \<and> 16*17 div 2=136 \<and>
   136-16=120 \<and> 15*8=120 \<and> 15*8*2=240 \<and>
   15*(8*7 div 2)=420"
  by simp

section \<open>Adversarial finite-model queries (not admitted theorems)\<close>

text \<open>Expect genuine countermodels to weakened premises. Each oops
discards the conjecture; no sorry or axiom is introduced.\<close>

lemma one_involution_does_not_force_four:
  fixes T :: "'a \<Rightarrow> 'a"
  assumes "\<forall>x. T(T x)=x" and "T b \<noteq> b"
  shows "\<exists>x y. x \<noteq> y \<and> x \<noteq> b \<and> y \<noteq> b \<and>
               x \<noteq> T b \<and> y \<noteq> T b"
  nitpick [card 'a = 2-4, expect = genuine]
  oops

lemma commuting_without_independence:
  fixes T S :: "'a \<Rightarrow> 'a"
  assumes "\<forall>x. T(T x)=x" and "\<forall>x. S(S x)=x"
      and "\<forall>x. T(S x)=S(T x)" and "T b \<noteq> b" and "S b \<noteq> b"
  shows "T b \<noteq> S b"
  nitpick [card 'a = 2-4, expect = genuine]
  oops

lemma distinct_points_do_not_force_two_states:
  fixes a b :: "'a"
  assumes "a \<noteq> b"
  shows "\<forall>x. x=a \<or> x=b"
  nitpick [card 'a = 3-4, expect = genuine]
  oops

lemma independent_involutions_model_search:
  fixes T S :: "'a \<Rightarrow> 'a"
  assumes "\<forall>x. T(T x)=x" and "\<forall>x. S(S x)=x"
      and "\<forall>x. T(S x)=S(T x)"
      and "T b \<noteq> b" and "S b \<noteq> b" and "T b \<noteq> S b"
  shows "T(S b) \<noteq> b \<and> T(S b) \<noteq> T b \<and> T(S b) \<noteq> S b"
  nitpick [card 'a = 1-6, expect = none]
  using assms independent_involutions by blast

end
