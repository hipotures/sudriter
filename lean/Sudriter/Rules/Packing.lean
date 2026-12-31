module
public import Sudriter.Rules.Contraction
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace Sudriter
open Finset Module
variable {A B C : Type} [Fintype A] [Fintype B]

/-- After puncturing at most k coordinates, a mask and at most one flipped
coordinate can still be recovered uniquely. The distance follows from the
minimum matrix rank over all nonzero contractions. -/
theorem packing (T : TensorF2 A B C) (r k : ℕ)
    (distance : ∀ h : Vec A, h ≠ 0 →
      k + 3 ≤ finrank K (colSpan (Contraction T h)))
    (space : ∀ m ≤ r - k, 2^m < 2^(Fintype.card A) * (m + 1)) :
    Exclusion T r := by
  classical
  rintro ⟨s, p, hs, rfl⟩
  obtain ⟨u, us, hu⟩ := exists_subset_card_eq (min_le_left s.card (r - k))
  let encode : (Vec A × Option ↥u) → (↥u → K) :=
    fun z i => dot z.1 (p i).x + if z.2 = some i then 1 else 0
  have inj : Function.Injective encode := by
    rintro ⟨h, a⟩ ⟨g, b⟩ he
    have eq : h = g := by
      by_contra ne
      have lo := (distance (h - g) (sub_ne_zero.mpr ne)).trans
        (contraction s p (h - g))
      let idx : Option ↥u → ℕ := fun o => (o.map Subtype.val).getD 0
      have sub : active s p (h - g) ⊆ insert (idx a) (insert (idx b) (s \ u)) := by
        intro i hi
        obtain ⟨mem, nz⟩ := mem_filter.mp hi
        by_cases inside : i ∈ u
        · let j : ↥u := ⟨i, inside⟩
          by_cases ha : a = some j
          · simp [ha, idx, j]
          by_cases hb : b = some j
          · simp [hb, idx, j]
          have e := congrFun he j
          simp only [encode, ha, hb, ite_false, add_zero] at e
          exfalso
          apply nz
          change dot (h - g) (p j).x = 0
          unfold dot at *
          simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, e, sub_self]
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem, inside⟩))
      have hi := lo.trans (card_le_card sub)
      have h1 := card_insert_le (idx a) (insert (idx b) (s \ u))
      have h2 := card_insert_le (idx b) (s \ u)
      rw [card_sdiff_of_subset us] at h2
      omega
    subst g
    have same : a = b := by
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => simpa [encode] using congrFun he j
      | some j =>
        by_contra ne
        have en : b ≠ some j := Ne.symm ne
        simpa [encode, en] using congrFun he j
    rw [same]
  have count := Fintype.card_le_of_injective encode inj
  have contradiction := space u.card (by omega)
  simp only [Vec, K, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_coe, ZMod.card] at count
  exact contradiction.not_ge count
end Sudriter
