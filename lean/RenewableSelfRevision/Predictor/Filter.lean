import RenewableSelfRevision.Predictor.Grid
import RenewableSelfRevision.Learning.Gate

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

variable {Θ B I : Type*}

abbrev Region (S Θ : Type*) := Set ((S → ℝ) × Θ)

def base (S : Type*) [Fintype S] (A : Set Θ) : Region S Θ :=
  {z | Law z.1 ∧ z.2 ∈ A}

def update (W : Region S Θ) (K : Θ → Matrix S S ℝ) (A : Set Θ) : Region S Θ :=
  {z | z.2 ∈ A ∧ ∃ ν, (ν,z.2) ∈ W ∧ 0 < alive ν (K z.2) ∧ z.1 = posterior ν (K z.2)}

theorem update_base {W : Region S Θ} {A : Set Θ} {K : Θ → Matrix S S ℝ}
    (hw : ∀ z ∈ W, Law z.1) (hk : ∀ θ ∈ A, Subkernel (K θ)) :
    update W K A ⊆ base S A := by
  rintro ⟨ν,θ⟩ ⟨ha,η,he,hp,hh⟩
  change ν = posterior η (K θ) at hh
  subst ν
  exact ⟨posterior_law (hw _ he) (hk _ ha) hp,ha⟩

theorem posterior_product {ν : S → ℝ} (hn : Law ν) (hp : Subkernel P)
    (h : 0 < alive ν (P*Q)) :
    0 < alive ν P ∧ 0 < alive (posterior ν P) Q ∧
      posterior ν (P*Q) = posterior (posterior ν P) Q := by
  rw [continuation hn hp] at h
  have hb := pos_of_mul_pos_right h (alive_range hn hp).1
  have ha := pos_of_mul_pos_left h hb.le
  refine ⟨ha,hb,?_⟩
  ext j
  rw [posterior,posterior,continuation hn hp,←Matrix.vecMul_vecMul]
  have hq : ((ν ᵥ* P) ᵥ* Q) j = alive ν P * (posterior ν P ᵥ* Q) j := by
    change (∑ k, (ν ᵥ* P) k * Q k j) = alive ν P * ∑ k, posterior ν P k * Q k j
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [←mul_assoc,bayes ha]
  rw [hq]
  field_simp

def jointPath (K : ℕ → Θ → Matrix S S ℝ) (θ : Θ) : ℕ → Matrix S S ℝ
  | 0 => 1
  | n+1 => jointPath K θ n * K n θ

theorem jointPath_subkernel {K : ℕ → Θ → Matrix S S ℝ} {θ : Θ}
    (hk : ∀ n, Subkernel (K n θ)) (n : ℕ) : Subkernel (jointPath K θ n) := by
  induction n with
  | zero => exact Subkernel.id
  | succ n ih => exact ih.mul (hk _)

theorem filter_containment {ν : S → ℝ} {θ : Θ} {A : ℕ → Set Θ}
    {W : ℕ → Region S Θ} {K : ℕ → Θ → Matrix S S ℝ} (hn : Law ν)
    (hw : (ν,θ) ∈ W 0) (hk : ∀ n, Subkernel (K n θ))
    (hr : ∀ n, update (W n) (K n) (A n) ⊆ W (n+1)) (n : ℕ)
    (hc : ∀ k < n, θ ∈ A k) (hs : 0 < alive ν (jointPath K θ n)) :
    (posterior ν (jointPath K θ n), θ) ∈ W n := by
  induction n with
  | zero =>
    have he : posterior ν 1 = ν := by ext j; simp [posterior,alive,hn.sum]
    rwa [jointPath,he]
  | succ n ih =>
    rw [jointPath] at hs ⊢
    obtain ⟨ha,hb,he⟩ := posterior_product hn (jointPath_subkernel hk n) hs
    exact hr n ⟨hc n (by omega),_,ih (fun k h => hc k (by omega)) ha,hb,he⟩

def survival (t : ℝ) (Q : Θ → Matrix S S ℝ) (z : (S → ℝ) × Θ) :=
  alive z.1 (flow (Q z.2) t)

def lower (t : ℝ) (W : Region S Θ) (Q : Θ → Matrix S S ℝ) :=
  sInf (survival t Q '' W)

def upper (t : ℝ) (W : Region S Θ) (Q : Θ → Matrix S S ℝ) :=
  sSup (survival t Q '' W)

theorem robust {W : Region S Θ} {Q : Θ → Matrix S S ℝ} {z : (S → ℝ) × Θ}
    (ht : 0 ≤ t) (hw : ∀ z ∈ W, Law z.1) (hq : ∀ z ∈ W, Killed (Q z.2)) (hz : z ∈ W) :
    survival t Q z ∈ Icc (lower t W Q) (upper t W Q) := by
  have hh : ∀ v ∈ survival t Q '' W, v ∈ Icc (0:ℝ) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact alive_range (hw _ hx) ((hq _ hx).subkernel ht)
  exact ⟨csInf_le ⟨0,fun _ h => (hh _ h).1⟩ (mem_image_of_mem _ hz),
    le_csSup ⟨1,fun _ h => (hh _ h).2⟩ (mem_image_of_mem _ hz)⟩



open RenewableSelfRevision.Learning

def gain (v : B → ℝ) (u : ℝ) : Option B → ℝ
  | none => 0
  | some b => v b-u

theorem action_gate (paid : B → Prop) (s S' : B → ℝ) (u v : ℝ) (f : B → I → ℝ)
    (l : List B) (h0 : v ≤ u) (hs : ∀ b ∈ l, s b ≤ S' b) :
    let b := chooseBundle (gate paid s u f) s l
    0 ≤ gain s u b ∧ gain s u b ≤ gain S' v b ∧
      (0 < gain S' v b ↔ b ≠ none) := by
  dsimp only
  have hh := chosen_spec (gate paid s u f) s l
  cases hb : chooseBundle (gate paid s u f) s l with
  | none => simp [gain]
  | some b =>
    rw [hb,chosen] at hh
    have hg := hh.2.1.2.1
    have h := hs _ hh.1
    simp only [gain,ne_eq,reduceCtorEq,not_false_eq_true,iff_true]
    exact ⟨sub_nonneg.mpr hg.le,sub_le_sub h h0,sub_pos.mpr (h0.trans_lt (hg.trans_le h))⟩

theorem filtered_gate {W : Region S Θ} {z : (S → ℝ) × Θ} (Q : Option B → Θ → Matrix S S ℝ)
    (paid : B → Prop) (f : B → I → ℝ) (l : List B)
    (ht : 0 ≤ t) (hw : ∀ z ∈ W, Law z.1) (hq : ∀ b, ∀ z ∈ W, Killed (Q b z.2)) (hz : z ∈ W) :
    let s := fun b => lower t W (Q (some b))
    let u := upper t W (Q none)
    let b := chooseBundle (gate paid s u f) s l
    0 ≤ gain s u b ∧ gain s u b ≤ survival t (Q b) z - survival t (Q none) z ∧
      (survival t (Q none) z < survival t (Q b) z ↔ b ≠ none) := by
  let s := fun b => lower t W (Q (some b))
  let u := upper t W (Q none)
  have he := action_gate paid s (fun b => survival t (Q (some b)) z) u
    (survival t (Q none) z) f l (robust ht hw (hq none) hz).2
    (fun b _ => (robust ht hw (hq (some b)) hz).1)
  dsimp only at he ⊢
  cases hb : chooseBundle (gate paid s u f) s l with
  | none =>
    simp [gain]
  | some b =>
    rw [hb] at he
    simpa [gain,s,u] using he

end RenewableSelfRevision.Predictor
