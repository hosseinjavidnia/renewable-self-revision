import RenewableSelfRevision.Supply.Itinerary

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Filter Topology
open scoped Classical

def degree (m : ℕ) (f : ℝ⟦X⟧) := ∃ a : ℝ, 0 ≤ a ∧ pole m f a
def lead (m : ℕ) (f : ℝ⟦X⟧) := ∃ a : ℝ, 0 < a ∧ pole m f a

variable {m k : ℕ} {f g : ℝ⟦X⟧} {a : ℝ} {S : Type*}

theorem lead.bound (h : lead m f) : degree m f := h.imp fun _ hu => ⟨hu.1.le,hu.2⟩

theorem degree.zero (m : ℕ) : degree m 0 := ⟨0,le_rfl,pole.zero _⟩

theorem lead.one : lead 0 1 := ⟨1,one_pos,pole.one⟩

theorem degree.inc (h : degree m f) (hk : m ≤ k) : degree k f := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨_,by split <;> simp [ha],h.increase hk⟩

theorem degree.add (h : degree m f) (l : degree m g) : degree m (f+g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  exact ⟨_,add_nonneg ha hb,h.add l⟩

theorem lead.add (h : lead m f) (l : degree m g) : lead m (f+g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  exact ⟨_,add_pos_of_pos_of_nonneg ha hb,h.add l⟩

theorem degree.product (h : degree m f) (l : degree k g) : degree (m+k) (f*g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  exact ⟨_,mul_nonneg ha hb,h.product l⟩

theorem lead.product (h : lead m f) (l : lead k g) : lead (m+k) (f*g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  exact ⟨_,mul_pos ha hb,h.product l⟩

theorem degree.scale (h : degree m f) (ha : 0 ≤ a) : degree m (C a * f) := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨_,mul_nonneg ha hb,h.scale a⟩

theorem lead.scale (h : lead m f) (ha : 0 < a) : lead m (C a * f) := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨_,mul_pos ha hb,h.scale a⟩

theorem degree.constant (ha : 0 ≤ a) (k : ℕ) : degree k (C a) := by
  simpa only [mul_one] using (lead.one.bound.scale ha).inc (Nat.zero_le k)

theorem lead.constant (ha : 0 < a) : lead 0 (C a) := by
  simpa only [mul_one] using lead.one.scale ha

theorem degree.delay (h : degree m f) : degree m (X*f) :=
  h.imp fun _ hh => ⟨hh.1,hh.2.delay⟩

theorem lead.delay (h : lead m f) : lead m (X*f) :=
  h.imp fun _ hh => ⟨hh.1,hh.2.delay⟩

theorem degree.sum [Fintype S] {u : S → ℝ⟦X⟧} (h : ∀ i, degree m (u i)) :
    degree m (∑ i, u i) := by
  choose a ha hp using h
  exact ⟨_,sum_nonneg (fun i _ => ha i),pole.sum univ (fun i _ => hp i)⟩

theorem lead.sum [Fintype S] {u : S → ℝ⟦X⟧} (h : ∀ i, degree m (u i))
    {i : S} (hi : lead m (u i)) : lead m (∑ i, u i) := by
  choose a ha hp using h
  obtain ⟨b,hb,hb'⟩ := hi
  have he : b = a i := HasSum.unique hb' (hp i)
  exact ⟨_,sum_pos' (fun j _ => ha j) ⟨i,mem_univ _,he ▸ hb⟩,pole.sum univ (fun i _ => hp i)⟩

theorem lead.transfer (hf : lead (k+1) f) (hg : degree (k+1) g)
    (h : ∀ n, coeff n f ≤ coeff (n+m) g) : lead (k+1) g := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,_,hg⟩ := hg
  exact ⟨b,ha.trans_le (hf.promoted hg h),hg⟩

end RenewableSelfRevision.Supply
