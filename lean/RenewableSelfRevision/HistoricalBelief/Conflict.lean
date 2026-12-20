import RenewableSelfRevision.HistoricalBelief.Policy
import RenewableSelfRevision.Predictor.Observation
import RenewableSelfRevision.HistoricalInformation.Comparison
import RenewableSelfRevision.HistoricalInformation.Onset

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Conflict
open Finset
open scoped Classical
variable {H Q M : Type*} (s : H → Q → Bool → ℝ)

def better (x : H) (q : Q) := max (s x q false) (s x q true)
def opposed (x y : H) (q : Q) :=
  s x q false < s x q true ∧ s y q true < s y q false

def colors (c : H → M) := ∀ x y, c x = c y → ∀ q,¬opposed s x y q

theorem optimum (c : H → M) :
    colors s c ↔ ∃ d : M → Q → Bool,∀ x q, s x q (d (c x) q) = better s x q := by
  constructor
  · intro h
    let d := fun m q => decide (∃ x,c x=m ∧ s x q false < s x q true)
    refine ⟨d,fun x q => ?_⟩
    by_cases hw : ∃ y,c y=c x ∧ s y q false < s y q true
    · have h' : d (c x) q=true := decide_eq_true hw
      obtain ⟨y,hy,hg⟩ := hw
      rw [h',better,max_eq_right (not_lt.mp fun hn => h y x hy q ⟨hg,hn⟩)]
    have h' : d (c x) q=false := decide_eq_false hw
    rw [h',better,max_eq_left (not_lt.mp fun hn => hw ⟨x,rfl,hn⟩)]
  rintro ⟨d,hd⟩ x y he q ⟨hx,hy⟩
  have ha := hd x q
  have hb := hd y q
  rw [better,max_eq_right hx.le,he] at ha
  rw [better,max_eq_left hy.le] at hb
  cases h : d (c y) q
  · rw [h] at ha;exact hx.ne ha
  rw [h] at hb;exact hy.ne hb

variable (w : H → Q → ℝ)
def blend (u v p : ℝ) := (1-p)*u+p*v

def gap (x y : H) (q : Q) :=
  min (w x q*(s x q true-s x q false)) (w y q*(s y q false-s y q true))

def edge (x y : H) (q : Q) := opposed s x y q ∨ opposed s y x q

def penalty (x y : H) (q : Q) :=
  if opposed s x y q then gap s w x y q else gap s w y x q

def floor (β : ℝ) :=
  ∀ x y,(∃ q,edge s x y q) → ∃ q,edge s x y q ∧ β ≤ penalty s w x y q

variable [Fintype H] [Fintype Q]

omit [Fintype Q] in
theorem margin (hw : ∀ x q,0 < w x q) (e : H → H → Q)
    (he : ∀ x y,(∃ q,edge s x y q) → edge s x y (e x y))
    (hne : ∃ x y q,opposed s x y q) :
    ∃ β,0 < β ∧ floor s w β ∧
      IsLeast {r | ∃ x y,edge s x y (e x y) ∧ r=penalty s w x y (e x y)} β := by
  let G := {p : H × H | ∃ q,edge s p.1 p.2 q}
  obtain ⟨x,y,q,h⟩ := hne
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := G.toFinset.exists_min_image (fun p => penalty s w p.1 p.2 (e p.1 p.2))
    ⟨(x,y),Set.mem_toFinset.mpr ⟨q,Or.inl h⟩⟩
  have h0 : (a,b) ∈ G := Set.mem_toFinset.mp hab
  have hh := he a b h0
  have hx (i j : H) (t : Q) (hij : opposed s i j t) : 0 < gap s w i j t :=
    lt_min (mul_pos (hw _ _) (sub_pos.mpr hij.1)) (mul_pos (hw _ _) (sub_pos.mpr hij.2))
  have hg : 0 < penalty s w a b (e a b) := by
    unfold penalty
    split
    · next hu => exact hx _ _ _ hu
    next hu => exact hx _ _ _ (hh.resolve_left hu)
  exact ⟨_,hg,(fun i j hij => ⟨_,he i j hij,hmin (i,j) (Set.mem_toFinset.mpr hij)⟩),
    ⟨a,b,hh,rfl⟩,by rintro _ ⟨i,j,hij,rfl⟩;exact hmin (i,j) (Set.mem_toFinset.mpr ⟨_,hij⟩)⟩

omit [Fintype H] [Fintype Q] in
theorem collapse (c : H → M) {β : ℝ} (hb : floor s w β) (hc : ¬colors s c) :
    ∃ x y q,c x=c y ∧ opposed s x y q ∧ β ≤ gap s w x y q := by
  unfold colors at hc
  push Not at hc
  obtain ⟨x,y,hxy,q,hq⟩ := hc
  obtain ⟨t,ht,hu⟩ := hb x y ⟨q,Or.inl hq⟩
  unfold penalty at hu
  split at hu
  · next hy => exact ⟨x,y,t,hxy,hy,hu⟩
  next hy => exact ⟨y,x,t,hxy.symm,ht.resolve_left hy,hu⟩

def row (d : M → Q → ℝ) (x : H) (m : M) :=
  ∑ q,w x q * (better s x q-blend (s x q false) (s x q true) (d m q))

variable (d : M → Q → ℝ) (hw : ∀ x q,0 ≤ w x q)
    (hd : ∀ m q,d m q ∈ Set.Icc (0:ℝ) 1)

theorem blend_le (u v p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) :
    blend u v p ≤ max u v := by
  unfold blend
  rcases le_total u v with h'|h'
  · rw [max_eq_right h'];nlinarith [h.2]
  rw [max_eq_left h'];nlinarith [h.1]

include hw hd in
omit [Fintype H] in
theorem single (x : H) (m : M) (q : Q) :
    w x q * (better s x q-blend (s x q false) (s x q true) (d m q)) ≤ row s w d x m :=
  single_le_sum (f:=fun a => w x a*(better s x a-blend (s x a false) (s x a true) (d m a)))
    (fun _ _ => mul_nonneg (hw _ _) (sub_nonneg.mpr (blend_le _ _ _ (hd _ _)))) (mem_univ q)

include hw hd in
theorem deterministic (c : H → M) {β : ℝ} (hb : floor s w β) (hc : ¬colors s c) :
    β ≤ ∑ x,row s w d x (c x) := by
  obtain ⟨x,y,q,hxy,⟨hx,hy⟩,hg⟩ := collapse s w c hb hc
  have hn : x ≠ y := by rintro rfl;linarith
  have hs : row s w d x (c x) + row s w d y (c y) ≤ ∑ i,row s w d i (c i) := by
    rw [←sum_pair hn (f:=fun i => row s w d i (c i))]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    exact sum_nonneg fun _ _ => mul_nonneg (hw _ _) (sub_nonneg.mpr (blend_le _ _ _ (hd _ _)))
  apply le_trans _ hs
  apply le_trans _ (add_le_add (single s w d hw hd x (c x) q) (single s w d hw hd y (c y) q))
  rw [better,better,max_eq_right hx.le,max_eq_left hy.le,hxy,blend,blend]
  have h1 := mul_le_mul_of_nonneg_right (hg.trans (min_le_left _ _))
    (sub_nonneg.mpr (hd (c y) q).2)
  have h2 := mul_le_mul_of_nonneg_right (hg.trans (min_le_right _ _)) (hd (c y) q).1
  linarith

variable [Fintype M] [Nonempty M]
def randomized (e : H → M → ℝ) := ∑ x,∑ m,e x m * row s w d x m

theorem purify (e : H → M → ℝ) (he : ∀ x,Predictor.Law (e x)) :
    ∃ c : H → M, ∑ x,row s w d x (c x) ≤ randomized s w d e := by
  choose c _ hc using (fun x => univ.exists_min_image (row s w d x) univ_nonempty)
  refine ⟨c,sum_le_sum (fun x _ => ?_)⟩
  calc
    _ = ∑ m,e x m * row s w d x (c x) := by rw [←sum_mul,(he x).sum,one_mul]
    _ ≤ _ := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hc _ _ (mem_univ m)) ((he x).nn m)

include hw hd in
theorem loss (e : H → M → ℝ) (he : ∀ x,Predictor.Law (e x))
    {β : ℝ} (hb : floor s w β) (hk : ∀ c : H → M,¬colors s c) :
    β ≤ randomized s w d e := by
  obtain ⟨c,h⟩ := purify s w d e he
  exact (deterministic s w d hw hd c hb (hk c)).trans h

end RenewableSelfRevision.HistoricalBelief.Conflict
