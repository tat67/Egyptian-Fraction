import Audit.Move

open Finset SemiprimeEgypt
namespace Audit.Exec

abbrev Weights := ℕ → ℕ → ℤ

structure Packet where
  top : Sheet
  data : List Move
deriving Inhabited

def endpoint (e : Edge) := e.1 * e.2
def covered (F : SetN) : List Edge → SetN
  | [] => F
  | e::es => insert (endpoint e) (covered F es)

@[simp] theorem mem_covered {F : SetN} {d : ℕ} {es : List Edge} :
    d ∈ covered F es ↔ d ∈ F ∨ d ∈ es.map endpoint := by
  induction es with
  | nil => simp [covered]
  | cons x xs ih =>
    simp only [covered,List.map_cons,List.mem_cons,mem_insert,ih]
    tauto

def assemble (a : ℤ) (w : Weights) (m : Sheet) : List Edge → Packet
  | [] => ⟨m,[]⟩
  | (p,q)::es =>
    let b := assemble a w m es
    ⟨grow w b.top p q, mkMove a w b.top p q :: b.data⟩

structure Pieces (t : ℕ) (F : SetN) (es : List Edge) : Prop where
  shape : ∀ e ∈ es, GoodEdge t e.1 e.2
  distinct : (es.map endpoint).Nodup
  apart : ∀ e ∈ es, endpoint e ∉ F

def Conserves (a : ℤ) (w : Weights) (es : List Edge) : Prop :=
  ∀ e ∈ es, w e.1 e.2 + w e.2 e.1 = score a (endpoint e)

structure Window (t : ℕ) (P : SetN) (mode : Bool) (F : SetN) (es : List Edge)
    : Prop extends Pieces t F es where
  low : P ⊆ primes t
  sealed : Sealed P (covered F es)
  charged : ∀ e ∈ es, e.1 ∈ P ↔ mode = true
  high : ∀ e ∈ es, e.2 ∉ P

structure Ready (cap t : ℕ) (F S : SetN) (s : Node) : Prop where
  width : t ≤ cap
  rep : Represents S cap s
  legal : Legal S
  inside : Inside S t
  free : Disjoint S F

variable {t cap p q : ℕ} {F P S : SetN} {mode : Bool} {s : Node}
  {es : List Edge} {e : Edge} {a : ℤ} {w : Weights} {m : Sheet}

theorem Pieces.tail (h : Pieces t F (e::es)) : Pieces t F es :=
  ⟨fun _ hi => h.shape _ (List.mem_cons_of_mem _ hi),
    (List.nodup_cons.mp h.distinct).2, fun _ hi => h.apart _ (List.mem_cons_of_mem _ hi)⟩

theorem Pieces.head (h : Pieces t F (e::es)) : endpoint e ∉ covered F es := by
  rw [mem_covered,not_or]
  exact ⟨h.apart _ List.mem_cons_self,(List.nodup_cons.mp h.distinct).1⟩

theorem Conserves.tail (h : Conserves a w (e::es)) : Conserves a w es :=
  fun _ hi => h _ (List.mem_cons_of_mem _ hi)

theorem Window.next (h : Window t P mode F (e::es)) : Window t P mode F es :=
  ⟨h.tail,h.low,fun _ hi _ hj hm => h.sealed _ hi _ hj (mem_insert_of_mem hm),
    fun _ hi => h.charged _ (List.mem_cons_of_mem _ hi),
    fun _ hi => h.high _ (List.mem_cons_of_mem _ hi)⟩

theorem Ready.down (h : Ready cap t (covered F (e::es)) S s) :
    Ready cap t (covered F es) S s :=
  ⟨h.width,h.rep,h.legal,h.inside,(disjoint_insert_right.mp h.free).2⟩

theorem Ready.missing (h : Ready cap t (covered F (e::es)) S s) :
    endpoint e ∉ S := (disjoint_insert_right.mp h.free).1

theorem Ready.here (h : Ready cap t F S s) : Represents S t s := h.rep.shrink h.width

theorem Ready.take (h : Ready cap t (covered F ((p,q)::es)) S s)
    (hp : Pieces t F ((p,q)::es)) : Ready cap t (covered F es) (insert (p*q) S) (useEdge s p q) := by
  have he : GoodEdge t p q := hp.shape _ List.mem_cons_self
  have hm : primes t ⊆ primes cap := fun _ hh =>
    mem_primes.mpr ⟨(mem_primes.mp hh).1,(mem_primes.mp hh).2.trans_le h.width⟩
  exact ⟨h.width,h.rep.take (hm he.mem₁) (hm he.mem₂) he.2.2.1.ne h.missing,
    h.legal.add he.internal,he.internal.add h.inside,
    disjoint_insert_left.mpr ⟨hp.head,h.down.free⟩⟩

theorem assemble_ok (hm : Valid t F a w m) (hp : Pieces t F es) (hw : Conserves a w es) :
    Valid t (covered F es) a w (assemble a w m es).top := by
  induction es with
  | nil => exact hm
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    exact (ih hp.tail hw.tail).grow (hp.shape _ List.mem_cons_self) (hw _ List.mem_cons_self)

theorem Window.full (h : Window t P false F ((p,q)::es))
    (hh : S.card + countCost S P = 48)
    {W : SetN} (he : Ext S W) (hw : OpenAt t (covered F ((p,q)::es)) W) :
    p*q ∉ W := by
  intro hm
  have hg : GoodEdge t p q := h.shape _ List.mem_cons_self
  have hh1 : p ∉ P := fun hv => Bool.false_ne_true ((h.charged _ List.mem_cons_self).mp hv)
  have hh2 : q ∉ P := h.high _ List.mem_cons_self
  have hpr : ∀ i ∈ P, Nat.Prime i := fun _ hi => (mem_primes.mp (h.low hi)).1
  have hne : ∀ i ∈ P, ¬ i ∣ p*q := by
    intro i hi hd
    rcases prime_dvd_sp hg.1 hg.2.1 (hpr i hi) hd with hi' | hi'
    · exact hh1 (hi' ▸ hi)
    · exact hh2 (hi' ▸ hi)
  exact (core_stop he hpr (hw.sealed h.low h.sealed) hm hne).ne hh

end Audit.Exec
