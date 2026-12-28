import Audit.PriceRow
open Finset SemiprimeEgypt
namespace Audit.Cpp
open Exec

def InRange (q : ℕ) (s : Node) : Prop :=
  q < s.rem.size ∧ ∀ p ∈ primes q, s.atP p < p

theorem represented_range {t q : ℕ} {S : SetN} {s : Node}
    (h : Represents S t s) (hq : q < t) : InRange q s := by
  refine ⟨hq.trans_le h.length,fun p hp => ?_⟩
  obtain ⟨h1,h2⟩ := mem_primes.mp hp
  haveI : NeZero p := ⟨h1.ne_zero⟩
  rw [h.rem _ (mem_primes.mpr ⟨h1,h2.trans hq⟩)]
  exact ZMod.val_lt _

def takeMove (x : Move) (s : Node) :=
  put s x.p x.q x.d x.value (x.rp (s.atP x.p)) (x.rq (s.atP x.q))

theorem after_move {q : ℕ} {s : Node} (h : InRange q s)
    {x : Move} (hx : x.q = q) :
    InRange q (takeMove x s) ∧ (takeMove x s).atP q = x.rq (s.atP x.q) := by
  have hr : ∀ i, i ≤ q → (takeMove x s).atP i =
      if q = i then x.rq (s.atP x.q)
      else if x.p = i then x.rp (s.atP x.p) else s.atP i := by
    intro i hi
    have hu := hi.trans_lt h.1
    unfold takeMove Node.atP put
    rw [read_set _ _ (by simpa using hu),read_set _ _ hu,hx]
  refine ⟨⟨by simpa [takeMove,put] using h.1,?_⟩,by rw [hr _ le_rfl,ite_eq_left rfl]⟩
  intro i hi
  have ih := mem_primes.mp hi
  rw [hr i ih.2.le,ite_eq_right ih.2.ne']
  split
  · next he =>
    subst i
    exact Nat.mod_lt _ ih.1.pos
  · exact h.2 _ hi

/-- The higher endpoint q stays fixed down an entire row. -/
def Aligned (q : ℕ) (w : Weights) : Row → List Move → Prop
  | _,[] => True
  | y,x::xs =>
    x.q = q ∧ x.p ∈ primes q ∧ y = x.oldQ ∧
    x.oldP = bump x.p x.ip (w x.p q) x.nextP ∧
    x.cost = w x.p q + w q x.p ∧ Aligned q w x.nextQ xs

theorem assembly_size (a : ℤ) (w : Weights) (m : Sheet) (es : List Edge) :
    (assemble a w m es).top.size = m.size := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    simp only [assemble,grow_size,ih]

theorem aligns (a : ℤ) (w : Weights) (m : Sheet) (q : ℕ) (es : List Edge)
    (hm : q < m.size) (he : ∀ e ∈ es, e.1 ∈ primes q ∧ e.2 = q)
    (hw : ∀ p < q, w p q + w q p = score a (p*q)) :
    let b := assemble a w m es
    Aligned q w (lookup b.top q) b.data := by
  induction es with
  | nil => exact True.intro
  | cons e es ih =>
    obtain ⟨p,j⟩ := e
    have hh : p ∈ primes q ∧ j = q := he _ List.mem_cons_self
    obtain ⟨hp,rfl⟩ := hh
    dsimp only [assemble]
    rw [Aligned]
    have hn : j < (assemble a w m es).top.size := by rw [assembly_size];exact hm
    refine ⟨rfl,hp,?_,rfl,(hw p (mem_primes.mp hp).2).symm,
      ih (fun u hu => he u (List.mem_cons_of_mem _ hu))⟩
    rw [read_grow _ hn,ite_eq_left rfl]
    rfl

theorem aligned_core {t q : ℕ} (ht : q < t) (a : ℤ) (qs : List ℕ) :
    let w := mirror a (balance q a (start t a 0))
    let m := (assemble a w (start t a 0) (blocks qs)).top
    Aligned q w (lookup (assemble a w m (strip q)).top q) (coreOffer t q qs a).data := by
  dsimp only [coreOffer,offer]
  apply aligns
  · rw [assembly_size];simpa [start] using ht
  · intro e he
    exact mem_strip.mp he
  · intro p hp
    exact mirror_eq _ _ hp

end Audit.Cpp
