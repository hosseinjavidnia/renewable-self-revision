import RenewableSelfRevision.Supply.MarkedSlot

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {S : Type*} [DecidableEq S] [Fintype S] {K J : Matrix S S ℝ}
  {b u q z v : ℝ} {ν : S → ℝ} {a : Bool → ℝ}

def tensor (a : Bool → ℝ) (x : S → ℝ) (i : Bool × S) := a i.1 * x i.2

theorem tensor_full (K J : Matrix S S ℝ) (b u z : ℝ) (hw : 0 < coeffWeight q a)
    (x : S → ℝ) (i : S) :
    (slotPrice K J b u q z *ᵥ tensor a x) (true,i) = (1-u)*b*a true*x i +
      u*coeffWeight q a * (reduced K J (penalty q z a) *ᵥ x) i := by
  rw [slotPrice_mul,slots_mul,if_pos rfl,if_pos rfl]
  have he (h) : (fun j => tensor a x (h,j)) = a h • x := rfl
  rw [he,he,mulVec_smul,mulVec_smul,mulVec_smul,reduced,sub_mulVec,smul_mulVec,penalty]
  simp only [tensor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  unfold coeffWeight
  ring

theorem one_vector (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hv : b < v) :
    ∃ a : Bool → ℝ, (∀ h, 0 < a h) ∧
    b*q*a true+b*(1-q)*a false = one_factor b u v q*a false ∧
    (1-u)*b*a true+u*coeffWeight q a*v = one_factor b u v q*a true := by
  obtain ⟨a,_,ha,_,he,_⟩ := Supply.irreducible (K:=one b u v q)
    (fun i j => (one_positive hb hu hv hq i j).le) (fun i j => .single (one_positive hb hu hv hq i j))
  refine ⟨a,ha,?_,?_⟩
  · simpa [one_factor,one,mulVec,dotProduct] using congrFun he false
  · have hh := congrFun he true
    simp [one_factor,one,mulVec,dotProduct,coeffWeight] at hh ⊢
    linarith

theorem slot_gap (nn : NN K) (hn : NN J) (hs : NN (K-J))
    (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    (hv : b < peak K ν) (hm : ∀ i, ((K-J) *ᵥ 1) i < peak K ν) :
    peak (slotPrice K J b u q z) (atFull ν) < one_factor b u (peak K ν) q := by
  obtain ⟨a,ha,h0,h1⟩ := one_vector hb hu hq hv
  obtain ⟨hw,hp⟩ := penalty_mem hq hz ha
  have hh := strict_discount nn hn hs hp (hb.trans hv) hm
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  obtain ⟨x,hx,h⟩ := majorant (reduced_nn hn hs hp.2) hr
  have hg (i : S) (hi : active K ν i) :
      (slotPrice K J b u q z *ᵥ tensor a x) (true,i) <
        one_factor b u (peak K ν) q * tensor a x (true,i) := by
    have hl := (h i (by
      obtain ⟨j,hj,hij⟩ := hi
      refine ⟨j,hj,ReflTransGen.mono ?_ hij⟩
      intro c d hcd
      have hh : penalty q z a < 1 := by
        apply (div_lt_one hw).mpr
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_pos hq.1 (ha true)).le
          (sub_le_self _ hz.1.le)).trans_lt (lt_add_of_pos_right _
            (mul_pos (sub_pos.mpr hq.2) (ha false)))
      change 0 < K c d - penalty q z a * J c d
      have hl := sub_nonneg.mp (hs c d)
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hl hp.1.le).trans_lt
        (mul_lt_of_lt_one_left hcd hh)))).trans_lt (mul_lt_mul_of_pos_right hr' (hx i))
    rw [tensor_full K J _ _ _ hw]
    change _ < _ * (a true*x i)
    rw [←mul_assoc _ (a true),←h1,add_mul,mul_assoc (u*_) _ _]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hl (mul_pos hu.1 hw)) _
  have he (i : S) : (slotPrice K J b u q z *ᵥ tensor a x) (false,i) =
      one_factor b u (peak K ν) q * tensor a x (false,i) := by
    rw [slotPrice_mul,slots_mul]
    simp only [tensor,Bool.false_eq_true,if_false,sub_zero]
    rw [←mul_assoc (one_factor b u (peak K ν) q) (a false),←h0]
    ring
  have hq' := Set.Ioo_subset_Icc_self hq
  have hnn := slotPrice_nn nn hn hs hb.le (Set.Ioo_subset_Icc_self hu) hq' hz.1.le
  apply peak_strict hnn (hb.trans (one_gap hb hu hv hq).1) (v:=tensor a x)
    (fun i => mul_pos (ha _) (hx _))
  · rintro ⟨_|_,i⟩ hi
    · exact (he _).le
    · exact (hg _ (slot_active hn hu.1.le hq' hz.2.le hi)).le
  rintro ⟨_|_,i⟩ hi
  · right
    exact ⟨(true,i),by simpa [slotPrice,slots,coin] using mul_pos hb hq.1,
      hg i (slot_active hn hu.1.le hq' hz.2.le hi)⟩
  exact Or.inl (hg i (slot_active hn hu.1.le hq' hz.2.le hi))

end RenewableSelfRevision.Supply
