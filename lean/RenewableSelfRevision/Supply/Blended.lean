import RenewableSelfRevision.Supply.Purged
import RenewableSelfRevision.Supply.StockGap

/- After any purge the next stroke is blind. Ignoring all other
failures to obtain stock gives a single comparison kernel on modes. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E) {M : ℕ}

def mix (δ : ℝ) (e : E) := (1-δ)*D.full.p e + δ*(D.p e*D.b)
def blended (δ : ℝ) : Matrix S S ℝ :=
  of fun i j => ∑ e, if D.src e=i ∧ D.dst e=j then D.mix δ e else 0

variable {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)

omit [Fintype S] in
theorem blind_le (e : E) : D.p e*D.b ≤ D.full.p e :=
  mul_le_mul_of_nonneg_left (D.score_bound _).1 (D.pos e).le

include hd in
omit [Fintype S] in
theorem mix_pos (e : E) : 0 < D.mix δ e := by
  refine lt_of_lt_of_le (mul_pos (D.pos e) D.blind) ?_
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (D.blind_le e) (sub_nonneg.mpr hd.2)]

include hd in
omit [Fintype S] in
theorem blended_nn : NN (D.blended δ) :=
  fun i j => sum_nonneg fun e _ => by split; exact (D.mix_pos hd _).le; exact le_rfl

include hd in
omit [Fintype S] in
theorem blended_irred (i j : S) : reach (D.blended δ) i j := by
  apply Relation.ReflTransGen.mono _ (D.toGraph.steps i j (D.irr.reach i j))
  rintro a b ⟨e,he,hf⟩
  change 0 < ∑ d, if D.src d=a ∧ D.dst d=b then D.mix δ d else 0
  exact (sum_pos_iff_of_nonneg (fun d _ => by split; exact (D.mix_pos hd _).le; exact le_rfl)).mpr
    ⟨e,mem_univ _,by rw [if_pos ⟨he,hf⟩]; exact D.mix_pos hd e⟩

theorem blended_apply (δ : ℝ) (v : S → ℝ) (i : S) :
    (D.blended δ *ᵥ v) i =
      ∑ e, if D.src e=i then D.mix δ e * v (D.dst e) else 0 := by
  simp only [blended,mulVec,dotProduct,of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : D.src e=i <;> simp [h,ite_mul]

def lift (M : ℕ) (v : S → ℝ) := D.dry M *ᵥ contract M v

theorem lift_pos (M : ℕ) {v : S → ℝ} (hv : ∀ i, 0 < v i) (j : Site S M) :
    0 < D.lift M v j := by
  rw [lift,D.dry_eq,apply]
  obtain ⟨e,he⟩ := D.irr.live j.1
  apply (sum_pos_iff_of_nonneg (fun a _ => by
    split; exact (mul_pos (D.menu.pos _) (hv _)).le; exact le_rfl)).mpr
  exact ⟨e,mem_univ _,by rw [if_pos ((D.active_legal ..).mpr he)]; exact mul_pos (D.menu.pos _) (hv _)⟩

include hd in
theorem lift_charge {v : S → ℝ} (hv : ∀ i, 0 < v i) (j : Site S M) :
    (1-δ)*D.lift M v j + δ*D.lift M v (clear M j.1) ≤
      (D.blended δ *ᵥ v) j.1 := by
  simp only [lift,D.dry_eq,apply,D.active_legal,mul_sum,←sum_add_distrib,D.blended_apply]
  refine sum_le_sum fun e _ => ?_
  simp only [clear,active,Fin.val_zero,lt_self_iff_false,decide_false]
  split
  · have hh : D.menu.p (active j,e) ≤ D.full.p e := by
      cases active j
      · exact D.blind_le e
      exact le_rfl
    change (1-δ)*(D.menu.p (active j,e)*v (D.dst e)) + δ*(D.p e*D.b*v (D.dst e)) ≤ _
    rw [mix,add_mul,mul_assoc (1-δ),mul_assoc δ (D.p e*D.b)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (hv _).le)
      (sub_nonneg.mpr hd.2)) _
  simp

theorem lift_less {v : S → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ}
    (hu : D.blended δ *ᵥ v ≤ r • v) (M : ℕ) :
    (D.flush M δ hd).matrix *ᵥ D.lift M v ≤ r • D.lift M v := by
  rw [D.flush_eq,←mulVec_smul,←mulVec_smul,←mulVec_add]
  conv => rhs; rw [lift,←mulVec_smul]
  exact monotone_vec (D.dry_nn M) (fun j => (D.lift_charge hd hv j).trans (hu _))

theorem lifted_upper [Nonempty S] (M : ℕ) :
    rho (D.flush M δ hd).matrix ≤ rho (D.blended δ) := by
  obtain ⟨v,_,hv,_,hu,_⟩ := Supply.irreducible (D.blended_nn hd) (D.blended_irred hd)
  exact Supply.sup (D.flush M δ hd).nn (D.lift_pos M hv) (peak_nn _ _) (D.lift_less hd hv hu.le M)

end RenewableSelfRevision.Supply.Drive
