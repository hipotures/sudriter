module
public import Sudriter.ProjectionMoments.Strips

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule Matrix
open scoped Classical

variable {a b n r u v m w x y j k : ℕ}

/-- A numerical predicate on repetition, joint dimensions, test dimension
and available length. -/
abbrev Price := ℕ → ℕ → ℕ → ℕ → ℕ → Prop
def Valid (C : Price) : Prop :=
  ∀ {n a b r : ℕ} {S : Submodule K (Mat a b)}, 0 < n → Concise S →
    Realizes n S r → C n a b (finrank K S) r

def anySpan (C : Price) (n a b k r : ℕ) : Prop :=
  k = 0 ∨ ∃ x y, 0 < x ∧ x ≤ a ∧ 0 < y ∧ y ≤ b ∧ k ≤ x*y ∧ C n x y k r

theorem support_dims {S : Submodule K (Mat a b)} (p : Frame (ann S) x)
    (q : Frame (ann (tr S)) y) :
    finrank K S ≤ x*y ∧ (finrank K S = 0 → x = 0 ∧ y = 0) := by
  constructor
  · rw [← compressed_dim p q]
    exact (compressed p q).finrank_le.trans_eq (dim_mat _ _)
  · intro h
    have hc := compressed_concise p q
    rw [Submodule.finrank_eq_zero.mp ((compressed_dim p q).trans h)] at hc
    have he (a b : ℕ) (h : ann (⊥ : Submodule K (Mat a b)) = ⊥) : a = 0 := by
      have ht : ann (⊥ : Submodule K (Mat a b)) = ⊤ := by
        apply top_unique
        intro u _
        apply mem_ann.mpr
        intro X hx
        rw [show X = 0 from hx, transpose_zero, zero_mulVec]
      have hd := Submodule.finrank_eq_zero.mpr h
      rw [ht,finrank_top,finrank_pi,Fintype.card_fin] at hd
      exact hd
    exact ⟨he _ _ hc.1,he y x (by simpa [tr] using hc.2)⟩

lemma frames (S : Submodule K (Mat a b)) :
    ∃ x y, x + finrank K (ann S) = a ∧ y + finrank K (ann (tr S)) = b ∧
      Nonempty (Frame (ann S) x) ∧ Nonempty (Frame (ann (tr S)) y) := by
  have H (a : ℕ) (P : Submodule K (Vec (Fin a))) :
      (a-finrank K P) + finrank K P = a := Nat.sub_add_cancel (by simpa using P.finrank_le)
  exact ⟨_,_,H _ _,H _ _,frame _ (H _ _),frame _ (H _ _)⟩

lemma anySpan_valid {C : Price} (hc : Valid C) {S : Submodule K (Mat a b)} (hn : 0 < n)
    (h : Realizes n S r) : anySpan C n a b (finrank K S) r := by
  obtain ⟨x,y,hx,hy,⟨p⟩,⟨q⟩⟩ := frames S
  have hd := (support_dims p q).1
  by_cases hz : finrank K S = 0
  · exact Or.inl hz
  have hp := Nat.pos_of_ne_zero hz
  refine Or.inr ⟨x,y,?_,by omega,?_,by omega,hd,?_⟩
  · exact Nat.pos_of_mul_pos_right (hp.trans_le hd)
  · exact Nat.pos_of_mul_pos_left (hp.trans_le hd)
  · have H := hc hn (compressed_concise p q) (compress_realizes p q h)
    rwa [compressed_dim] at H

def loss (C : Price) (n a b m w : ℕ) :=
  ((range (a*b+1)).filter fun k => griesmer k m ≤ w ∧ anySpan C n a b k w).sup id

lemma loss_le (C : Price) (n a b m w : ℕ) : loss C n a b m w ≤ a*b := by
  apply Finset.sup_le
  intro i hi
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

lemma loss_valid {C : Price} (hc : Valid C) (hn : 0 < n) :
    LossBound n a b m w (loss C n a b m w) := by
  rintro k hk hg ⟨S,rfl,hS⟩
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),hg,anySpan_valid hc hn hS⟩)

def thirdFloor (n b v m : ℕ) := stripFloor b v (if b = n then m else b)

def keepA (C : Price) (n a u m w : ℕ) :=
  a*u - loss C n a u (stripFloor n u m) w

def keepA₀ (C : Price) (n a u m w : ℕ) :=
  a*u - min (loss C n a u (stripFloor n u m) w) (if w < 2*stripFloor n u m then 1 else a*u)

def keepC (C : Price) (n a b v m w : ℕ) :=
  a*v - loss C b a v (thirdFloor n b v m) w

def pivots (C : Price) (n a b u v m w : ℕ) :=
  let l := keepA₀ C n a u m w
  let s := keepC C n a b v m w
  max (l + keepC C n a b v m (w+l)) (s + keepA C n a u m (w+s))

variable {C : Price} {d : Scheme n a b r}

theorem two_orders (hc : Valid C) (hn : 0 < n) (hb : 0 < b) (h : d.Full) (hm : Floor n a b r m)
    {X : Mat a b} (hx : X.rank = 1) {S : Submodule K (Mat b n)}
    (hs : S = away (active (d.x X)) d.y) (p : Strip (ann S) u) (q : Strip (ann (tr S)) v) :
    let w := (active (d.x X)).card
    let k := pivots C n a b u v m w
    w+k ≤ r ∧ Realizes a S (r-(w+k)) := by
  let I := active (d.x X)
  let f := (p.cut d).x
  let g := (q.cut d.flip.rot).x
  have hf := floor_strip p h hm
  have h₃ : Floor b a n r (if b = n then m else b) := by
    split
    · subst b; exact hm
    · exact Floor.basic _ _ _ _
  have hg := floor_strip q h.flip.rot h₃
  have hA (J : Finset (Fin r)) :
      finrank K (supported J f) ≤ loss C n a u (stripFloor n u m) J.card :=
    loss_bound (p.full h) J hf (loss_valid hc hn)
  have hC (J : Finset (Fin r)) :
      finrank K (supported J g) ≤ loss C b a v (thirdFloor n b v m) J.card :=
    loss_bound (q.full h.flip.rot) J hg (loss_valid hc hb)
  let l := keepA₀ C n a u m I.card
  let s := keepC C n a b v m I.card
  have h₀ : l + finrank K (supported I f) ≤ a*u := by
    have hcap : finrank K (supported I f) ≤ if I.card < 2*stripFloor n u m then 1 else a*u := by
      split
      next hw =>
        obtain ⟨U,hu⟩ := p.contains (X := X) fun Y hY =>
          Scheme.On.zero_product h mem_top (hs ▸ hY)
        have hne : U ≠ 0 := by
          intro e
          rw [e,map_zero] at hu
          have := (rank_zero_iff X).mpr hu.symm
          omega
        have eq : I = active (f U) := by change _ = active (d.x (p.put a U)); rw [hu]
        rw [eq] at hw ⊢
        exact loss_one hne hf hw
      next => exact (supported I f).finrank_le.trans_eq (dim_mat _ _)
    have := hA I
    have := (supported I f).finrank_le.trans_eq (dim_mat _ _)
    unfold l keepA₀
    omega
  have hc' (J : Finset (Fin r)) :
      keepC C n a b v m J.card + finrank K (supported J g) ≤ a*v := by
    unfold keepC
    have := hC J
    have := (supported J g).finrank_le.trans_eq (dim_mat _ _)
    omega
  have finish (H : Finset (Fin r)) (t : ℕ) (ht : H.card = I.card+t)
      (he : Realizes a S Hᶜ.card) : I.card+t ≤ r ∧ Realizes a S (r-(I.card+t)) := by
    have ht' := card_le_univ H
    rw [ht,Fintype.card_fin] at ht'
    rw [card_compl,ht,Fintype.card_fin] at he
    exact ⟨ht',he⟩
  change I.card + max (l+keepC C n a b v m (I.card+l)) (s+keepA C n a u m (I.card+s)) ≤ r ∧ _
  dsimp only [pivots]
  by_cases hle : s+keepA C n a u m (I.card+s) ≤ l+keepC C n a b v m (I.card+l)
  · rw [max_eq_left hle]
    obtain ⟨J,A,hIJ,hJ,eA,hA'⟩ := select I d.x (p.put a) h₀
    obtain ⟨H,D,hJH,hH,eD,hD⟩ := select J d.flip.rot.x (q.put a) (hc' J)
    refine finish H _ (by rw [hH,hJ,add_assoc]) (pivot_count h I hs p q H A D eA eD ?_)
    intro i hi hne
    by_cases hj : i ∈ J
    · exact Or.inl (hA' i hj hne)
    · exact Or.inr (hD i hi hj)
  · rw [max_eq_right (not_le.mp hle).le]
    obtain ⟨J,D,hIJ,hJ,eD,hD⟩ := select I d.flip.rot.x (q.put a) (hc' I)
    have hk : keepA C n a u m J.card + finrank K (supported J f) ≤ a*u := by
      unfold keepA
      have := hA J
      have := (supported J f).finrank_le.trans_eq (dim_mat _ _)
      omega
    obtain ⟨H,A,hJH,hH,eA,hA'⟩ := select J d.x (p.put a) hk
    refine finish H _ (by rw [hH,hJ,add_assoc]) (pivot_count h I hs p q H A D eA eD ?_)
    intro i hi hne
    by_cases hj : i ∈ J
    · exact Or.inr (hD i hj hne)
    · exact Or.inl (hA' i hi hj)

end Sudriter.ProjectionMoments
