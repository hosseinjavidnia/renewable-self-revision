import RenewableSelfRevision.Supply.Blended

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] [Nonempty S] (D : Drive S E) {M : ℕ}

abbrev H := (D.full.block 0 D.irreducible).eigen
def offered (i : S) := ∑ e, if (D.signal e).1 then D.Q.p i e else 0

theorem offered_bounds (i : S) : 0 ≤ D.offered i ∧ D.offered i ≤ 1 := by
  refine ⟨sum_nonneg fun e _ => by split; exact D.Q.nn ..; exact le_rfl,?_⟩
  rw [←D.Q.total i]
  exact sum_le_sum fun e _ => by split; exact le_rfl; exact D.Q.nn ..

theorem offered_pos {e : E} (he : (D.signal e).1 = true) : 0 < D.offered (D.src e) :=
  (sum_pos_iff_of_nonneg (fun a _ => by split; exact D.Q.nn ..; exact le_rfl)).mpr
    ⟨e,mem_univ _,by rw [if_pos he]; exact D.full.q_positive ..⟩

theorem paid_q (i : S) (e : E) :
    D.Q.p i e * (D.R * D.H.v i) =
      if D.src e=i then D.full.p e * D.H.v (D.dst e) else 0 := by
  change D.H.q i e * _ = _
  rw [Perron.Block.Eigen.q,div_mul_cancel₀ _ (mul_pos D.H.pos (D.H.positive _)).ne']
  have hh : (D.full.block 0 D.irreducible).p i e =
      if D.src e=i then D.full.p e else 0 := by simp [Graph.block,full]
  rw [hh,ite_mul,zero_mul]
  rfl

theorem mix_apply (δ : ℝ) (i : S) :
    (D.blended δ *ᵥ D.H.v) i = D.R*(1-δ*D.offered i*(1-D.b/D.v))*D.H.v i := by
  rw [D.blended_apply]
  have he (e : E) : (if D.src e=i then D.mix δ e * D.H.v (D.dst e) else 0) =
      (D.Q.p i e - δ*(if (D.signal e).1 then D.Q.p i e else 0)*(1-D.b/D.v)) *
        (D.R * D.H.v i) := by
    rw [sub_mul,mul_assoc (δ*_),
      mul_comm (1-D.b/D.v),←mul_assoc (δ*_),
      mul_assoc δ,ite_mul,D.paid_q]
    by_cases h : D.src e = i
    · have hp := D.powered
      cases hu : (D.signal e).1 <;> simp [h,mix,full,score,hu] <;> field_simp <;> ring_nf; simp
    simp [h]
  simp_rw [he]
  rw [←sum_mul,sum_sub_distrib,D.Q.total,←sum_mul,←mul_sum,offered]
  ring

omit [Fintype S] [Nonempty S] in
theorem discount : 0 < 1-D.b/D.v ∧ 1-D.b/D.v < 1 :=
  ⟨sub_pos.mpr ((div_lt_one D.powered).mpr D.useful),sub_lt_self _ (div_pos D.blind D.powered)⟩

variable {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)

theorem family_le : (D.family hd).rate ≤ rho (D.blended δ) :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr (D.lifted_upper hd))

theorem purge_gap (hp : 0 < δ) (he : ∃ e, (D.signal e).1 = true) :
    (D.family hd).rate < D.R := by
  refine (D.family_le hd).trans_lt (strict_super (D.blended_nn hd)
    (D.blended_irred hd) D.H.positive (fun i => ?_) ?_)
  · rw [D.mix_apply]
    have h := mul_nonneg (mul_nonneg hp.le (D.offered_bounds i).1) D.discount.1.le
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right D.H.pos.le (sub_le_self _ h))
      (D.H.positive _).le
  obtain ⟨e,he⟩ := he
  refine ⟨D.src e,?_⟩
  rw [D.mix_apply]
  exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right D.H.pos
    (sub_lt_self _ (mul_pos (mul_pos hp (D.offered_pos he)) D.discount.1))) (D.H.positive _)

theorem uniform_gap {m : ℝ} (hp : 0 < δ) (hm : 0 < m) (hu : ∀ i, m ≤ D.offered i) :
    (D.family hd).rate ≤ D.R*(1-δ*m*(1-D.b/D.v)) ∧
    D.R*(1-δ*m*(1-D.b/D.v)) ≤ D.R*sqrt (1-δ*m*(1-D.b/D.v)) ∧
    D.R*sqrt (1-δ*m*(1-D.b/D.v)) < D.R := by
  have hh : m ≤ 1 := (hu (Classical.arbitrary S)).trans (D.offered_bounds _).2
  have hq := mul_pos (mul_pos hp hm) D.discount.1
  have hv := (mul_le_of_le_one_left D.discount.1.le
    ((mul_le_of_le_one_right hp.le hh).trans hd.2)).trans_lt D.discount.2
  have ht := sub_pos.mpr hv
  have hx := sub_lt_self (1:ℝ) hq
  have hb : sqrt (1-δ*m*(1-D.b/D.v)) < 1 := by nlinarith [sq_sqrt ht.le]
  refine ⟨(D.family_le hd).trans (Supply.sup (D.blended_nn hd) D.H.positive
    (mul_pos D.H.pos ht).le ?_),mul_le_mul_of_nonneg_left ?_ D.H.pos.le,
    mul_lt_of_lt_one_right D.H.pos hb⟩
  · intro i
    rw [D.mix_apply]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i) hp.le)
        D.discount.1.le) _) D.H.pos.le) (D.H.positive _).le
  exact (le_sqrt ht.le (by positivity)).mpr (by nlinarith)

omit [Nonempty S] in
theorem always_blind (h : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) (M n : ℕ) (i : S) :
    (((D.flush M 1 h).matrix ^ n) *ᵥ 1) (clear M i) = D.b ^ n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,D.flush_eq]
    simp only [sub_self,zero_smul,zero_add,one_smul,ih]
    rw [show (fun _ : Site S M => D.b^n) = D.b^n • (1:Site S M → ℝ) by ext; simp,
      mulVec_smul,Pi.smul_apply,smul_eq_mul,D.dry_row,pow_succ]
    simp [active,clear]

theorem always_root (h : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) (M : ℕ) :
    rho (D.flush M 1 h).matrix = D.b := by
  have he (i : S) : (D.blended 1 *ᵥ 1) i = D.b := by
    trans D.toGraph.out D.p i * D.b
    swap
    · rw [D.total,one_mul]
    rw [D.blended_apply,out,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : D.src e=i <;> simp [he,mix]
  refine le_antisymm ((D.lifted_upper h M).trans
    (Supply.sup (D.blended_nn h) (v:=1) (fun _ => one_pos) D.blind.le ?_)) ?_
  · intro i
    simpa using (he i).le
  refine Supply.sub (w:=1) (D.flush M 1 h).nn ⟨clear M (Classical.arbitrary S),one_pos⟩ ?_
  rw [D.flush_eq]
  simp only [sub_self,zero_smul,zero_add,one_smul,Pi.one_apply]
  intro i
  have hh := D.dry_row M i
  change D.b * 1 ≤ (D.dry M *ᵥ 1) i
  rw [hh,mul_one]
  split
  · have hg := D.total i.1
    rw [←one_mul D.b,←hg,out,out,sum_mul]
    exact sum_le_sum fun e _ => by by_cases hs : D.src e=i.1 <;> simp [full,hs]
                                      ; exact D.blind_le _
  exact le_rfl

end RenewableSelfRevision.Supply.Drive
