module
public import Sudriter.ProjectionMoments.Options

@[expose] public section
noncomputable section
namespace Sudriter.ProjectionMoments
open Module Finset Submodule
open scoped Matrix Classical

variable {a b n r m k w x y j B : ℕ} {C : Price}

structure OptionRow (C : Price) (n a b r m w k x y : ℕ) : Prop where
  left : x < b
  right : y ≤ n
  zero : x = 0 ↔ y = 0
  nonzero : x ≠ 0 → 0 < k
  ambient : k ≤ x*y
  lower : b*n ≤ w+k
  budget : w + pivots C n a b (b-x) (n-y) m w ≤ r
  cost : x ≠ 0 → C a x y k (r-(w + pivots C n a b (b-x) (n-y) m w))

theorem options (hc : Valid C) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    {d : Scheme n a b r} (h : d.Full) (hm : Floor n a b r m)
    {X : Mat a b} (hx : X.rank = 1) :
    let S := away (active (d.x X)) d.y
    ∃ x y, OptionRow C n a b r m (active (d.x X)).card (finrank K S) x y ∧
      ∃ U : Submodule K (Mat x y), finrank K U = finrank K S ∧
        ∀ j, population S j = population U j := by
  intro S
  obtain ⟨x,y,hx',hy',⟨p⟩,⟨q⟩⟩ := frames S
  obtain ⟨p'⟩ := strip (ann S)
  obtain ⟨q'⟩ := strip (ann (tr S))
  obtain ⟨U,hu⟩ := p'.contains (X := X) fun _ hY => Scheme.On.zero_product h mem_top hY
  have hr := rank_bound U
  rw [← p'.put_rank,hu,hx] at hr
  have he := hr.trans (min_le_right _ _)
  have ht := two_orders hc hn hb h hm hx (S := S) rfl p' q'
  dsimp only at ht
  rw [show finrank K (ann S) = b-x by omega,
    show finrank K (ann (tr S)) = n-y by omega] at ht
  obtain ⟨hd,hz⟩ := support_dims p q
  refine ⟨x,y,⟨by omega,by omega,?_,?_,hd,away_dim _ _,ht.1,?_⟩,
    compressed p q,compressed_dim p q,compressed_population p q⟩
  · constructor
    · intro h0; rw [h0,zero_mul] at hd; exact (hz (by omega)).2
    · intro h0; rw [h0,mul_zero] at hd; exact (hz (by omega)).1
  · intro hn'; exact Nat.pos_of_ne_zero (fun e => hn' (hz e).1)
  · intro _
    have H := hc ha (compressed_concise p q) (compress_realizes p q ht.2)
    rwa [compressed_dim] at H

def Compatible (C : Price) (n a b r m w k x y l u v : ℕ) : Prop :=
  OptionRow C n a b r m w k x y ∧ OptionRow C n b a r m w l u v ∧
  (a+b-1)*n ≤ w+k+l

def Row (C : Price) (n a b r m w : ℕ) : Prop :=
  m ≤ w ∧ w ≤ r ∧ ∃ k x y l u v, Compatible C n a b r m w k x y l u v

lemma spectrum_row (hc : Valid C) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    {d : Scheme n a b r} (h : d.Full) (hm : Floor n a b r m)
    {X : Mat a b} (hx : X.rank = 1) :
    let S := away (active (d.x X)) d.y
    let T := away (active (d.x X)) d.z
    ∃ x y u v, Compatible C n a b r m (active (d.x X)).card (finrank K S) x y
        (finrank K T) u v ∧
      (∃ U : Submodule K (Mat x y), finrank K U = finrank K S ∧
        ∀ j, population S j = population U j) ∧
      (∃ V : Submodule K (Mat u v), finrank K V = finrank K T ∧
        ∀ j, population T j = population V j) := by
  intro S T
  have ht : away (active (d.flip.x Xᵀ)) d.flip.y = tr T := by
    ext Z
    rw [mem_tr,mem_away,mem_away]
    rfl
  obtain ⟨x,y,h₁,H₁⟩ := options hc hn ha hb h hm hx
  have H := options hc hn hb ha h.flip hm.flip (X.rank_transpose.trans hx)
  dsimp only at H
  rw [ht,tr_dim T] at H
  obtain ⟨u,v,h₂,V,hV,e⟩ := H
  refine ⟨x,y,u,v,⟨h₁,h₂,?_⟩,H₁,V,hV,fun j => ?_⟩
  · have hs := Scheme.On.sylvester h (mem_top (x := X))
    rw [hx,mul_one,mul_comm n a] at hs
    rw [Nat.sub_mul,one_mul,add_mul]
    unfold S T
    omega
  · rw [← e,← ht,← partners_eq,← partners_eq]
    exact (partners_transpose j (d.x X) d.z).symm

/-- Only lower bounds uniform over every expansion may be iterated. -/
inductive Reached (C : Price) (n a b r : ℕ) : ℕ → Prop where
  | start : Reached C n a b r n
  | raise {m l} (before : Reached C n a b r m) (strict : m < l)
      (check : ∀ w, Row C n a b r m w → l ≤ w) : Reached C n a b r l

lemma weight_row (hc : Valid C) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    {d : Scheme n a b r} (h : d.Full) (hm : Floor n a b r m)
    {X : Mat a b} (hx : X.rank = 1) : Row C n a b r m (active (d.x X)).card := by
  obtain ⟨x,y,u,v,H,_⟩ := spectrum_row hc hn ha hb h hm hx
  exact ⟨hm d h X hx,active_bound _,_,x,y,_,u,v,H⟩

theorem Reached.floor (hc : Valid C) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : Reached C n a b r m) : Floor n a b r m := by
  induction h with
  | start => exact Floor.basic _ _ _ _
  | raise _ _ check ih => exact fun _ hd _ hx => check _ (weight_row hc hn ha hb hd ih hx)

/-- An upper envelope on pairs. Separate maxima over partner-compatible
rows, as in the verifier, also suffice for this joint comparison. -/
def PairBound (C : Price) (n r m B : ℕ) : Prop :=
  ∀ w k x y l u v, m ≤ w → w ≤ r → Compatible C n n n r m w k x y l u v →
    ∃ c e, Capacity x y k (n-1) c ∧ Capacity u v l (n-1) e ∧ c+e ≤ B

theorem forward_pairs (hc : Valid C) (hn : 3 ≤ n) (hn' : n ≤ 7)
    {d : Scheme n n n r} (h : d.Full) (hm : Floor n n n r m)
    (hb : PairBound C n r m B) : Forward B d.x d.y d.z := by
  intro X hx
  have hp : 0 < n := by omega
  obtain ⟨x,y,u,v,H,⟨U,hU,e⟩,⟨V,hV,e'⟩⟩ := spectrum_row hc hp hp hp h hm hx
  obtain ⟨c,b,hc',hb',he⟩ := hb _ _ _ _ _ _ _ (hm d h X hx) (active_bound _) H
  rw [partners_eq,partners_eq,e,e']
  rw [← hU] at hc'
  rw [← hV] at hb'
  obtain ⟨h₁,h₂,_⟩ := H
  have hj : 0 < n-1 := by omega
  exact (Nat.add_le_add (capacity_bound U (h₁.left.le.trans hn') (h₁.right.trans hn') hj hc')
    (capacity_bound V (h₂.left.le.trans hn') (h₂.right.trans hn') hj hb')).trans he

def SlotClose (C : Price) (n a b r : ℕ) : Prop :=
  0 < n ∧ 2 ≤ a ∧ a ≤ b ∧ b ≤ 7 ∧ ∃ m, Reached C n a b r m ∧
    ((∀ w, ¬ Row C n a b r m w) ∨ MeanClose a b r m ∨
      (n = a ∧ a = b ∧ ∃ B, PairBound C n r m B ∧ MomentClose n r B))

lemma moment_slot (hc : Valid C) (hn : n ≤ 7) {d : Scheme n n n r} (h : d.Full)
    (floor : Floor n n n r m) (pair : PairBound C n r m B) (quad : MomentClose n r B) : False := by
  have H := quad.1
  have h₁ := forward_pairs hc H hn h floor pair
  have h₂ := forward_pairs hc H hn h.rot floor pair
  have h₃ := forward_pairs hc H hn h.rot.rot floor pair
  have r₁ := reverse_pairs h
  have r₂ := reverse_pairs h.rot
  have r₃ := reverse_pairs h.rot.rot
  simp only [Scheme.rot] at h₂ h₃ r₂ r₃
  exact moment hn d.x d.y d.z h₁ h₂ h₃ r₁ r₂ r₃ quad

theorem slot_sound (hc : Valid C) (e : SlotClose C n a b r) : ¬ Grid n a b r := by
  rintro ⟨d,h⟩
  obtain ⟨hn,ha,hab,hb,m,hm,close⟩ := e
  have floor := hm.floor hc hn (by omega) (by omega)
  rcases close with empty | avg | ⟨rfl,rfl,B,pair,quad⟩
  · have he := rankSet_card (hab.trans hb) hb (by omega : 1 ≤ a)
    have hpos : 0 < number a b 1 := by
      simp [number,gaussian,listsCount]
      omega
    obtain ⟨X,hX⟩ := card_pos.mp (hpos.trans_eq he.symm)
    exact empty _ (weight_row hc hn (by omega) (by omega) h floor (mem_rankSet.mp hX))
  · exact mean (hab.trans hb) hb (by omega) d.x (floor d h) avg
  · exact moment_slot hc hb h floor pair quad

end Sudriter.ProjectionMoments
