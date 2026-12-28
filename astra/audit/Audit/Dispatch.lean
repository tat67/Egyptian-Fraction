import Audit.Front

open Finset SemiprimeEgypt
namespace Audit

abbrev SetN := Finset ℕ
abbrev Route := ℕ × SetN
abbrev Paths := List SetN

def Safe (S : SetN) (t : ℕ) : Prop := S.card + (act S t).card ≤ 48 ∧ -48 ≤ need S
def Entry (t : ℕ) (x : Route) := x.1.Prime ∧ t ≤ x.1 ∧ x.2 ⊆ primes x.1
def takeRow (S : SetN) (x : Route) := S ∪ Star.block x.2 x.1
def dispatch (S : SetN) (L : List Route) (go : SetN → ℕ → Paths) : Paths :=
  L.flatMap fun x => (go (takeRow S x) (x.1+1)).map (Star.block x.2 x.1 ∪ ·)

structure Exact (S : SetN) (t : ℕ) (l : Paths) : Prop where
  raw : l.Nodup
  spec : ∀ W, W ∈ l ↔ Ext S W ∧ Beyond W t

structure Routes (S : SetN) (t : ℕ) (L : List Route) : Prop where
  nodup : L.Nodup
  shape : ∀ x ∈ L, Entry t x
  first : ∀ x ∈ L, ∀ y ∈ L, x.1 < y.1 → x.2.Nonempty
  covers : ∀ W, Ext S W → Beyond W t → ∃ q, Beyond W q ∧ (q,row W q) ∈ L

variable {S W V U' : SetN} {t : ℕ} {L : List Route} {x y : Route} {go : SetN → ℕ → Paths}

theorem Ext.safe (h : Ext S W) (hw : Beyond W t) : Safe S t := ⟨h.act_bound hw,h.need.1⟩

theorem Entry.inside (he : Entry t x) (hs : Inside S t) :
    Inside (takeRow S x) (x.1+1) := (hs.mono he.2.1).block he.2.2 he.1

theorem Entry.legal (he : Entry t x) (hl : Legal S) :
    Legal (takeRow S x) := hl.append he.2.2 he.1

theorem Entry.increase (he : Entry t x) (hs : Inside S t) (hn : x.2.Nonempty) :
    S.card < (takeRow S x).card := by
  rw [takeRow,card_union_of_disjoint ((hs.mono he.2.1).disjoint _ he.1)]
  exact Nat.lt_add_of_pos_right (card_pos.mpr (block_subset _ hn he.1).1)

theorem Entry.returns (he : Entry t x) (hs : Inside S t) (h : Ext (takeRow S x) V)
    (hv : Beyond V (x.1+1)) :
    Ext S (Star.block x.2 x.1 ∪ V) ∧ Beyond (Star.block x.2 x.1 ∪ V) t :=
  ⟨h.back ((hs.mono he.2.1).disjoint _ he.1),(hv.restore _ he.1).mono he.2.1⟩

theorem Routes.decode (h : Routes S t L) (hx : x ∈ L) (hy : y ∈ L)
    (hv : Beyond V (x.1+1)) (hw : Beyond W (y.1+1))
    (he : Star.block x.2 x.1 ∪ V = Star.block y.2 y.1 ∪ W) :
    x = y ∧ V = W := by
  have ax := h.shape x hx
  have ay := h.shape y hy
  have hr := hv.decode ax.2.2 ax.1
  have hh := hw.decode ay.2.2 ay.1
  have hq : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with hl|hl|hl
    · have hn := h.first x hx y hy hl
      rw [← hr,he] at hn
      exact (hl.not_ge ((hw.restore _ ay.1).minimal ax.1 hn)).elim
    · exact hl
    · have hn := h.first y hy x hx hl
      rw [← hh,← he] at hn
      exact (hl.not_ge ((hv.restore _ ax.1).minimal ay.1 hn)).elim
  have hb : x.2 = y.2 := by rw [← hr,← hh,he,hq]
  have eq := Prod.ext hq hb
  subst y
  refine ⟨rfl,?_⟩
  rw [← union_sdiff_cancel_left (hv.disjoint ax.2.2 ax.1),he,
    union_sdiff_cancel_left (hw.disjoint ax.2.2 ax.1)]

theorem Routes.exact (h : Routes S t L) (hs : Inside S t)
    (hg : ∀ x ∈ L, Exact (takeRow S x) (x.1+1) (go (takeRow S x) (x.1+1))) :
    Exact S t (dispatch S L go) := by
  constructor
  · apply apart_flat h.nodup
    · intro x hx
      apply List.Nodup.map_on _ (hg x hx).raw
      intro U hu V hv he
      exact (h.decode hx hx (((hg x hx).spec U).mp hu).2 (((hg x hx).spec V).mp hv).2 he).2
    · intro x hx y hy Z hx' hy'
      obtain ⟨U,hu,he⟩ := List.mem_map.mp hx'
      obtain ⟨V,hv,hv'⟩ := List.mem_map.mp hy'
      exact (h.decode hx hy (((hg x hx).spec U).mp hu).2 (((hg y hy).spec V).mp hv).2
        (he.trans hv'.symm)).1
  · intro Z
    constructor
    · intro hm
      obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hm
      obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hh
      obtain ⟨h1,h2⟩ := ((hg x hx).spec V).mp hv
      exact (h.shape x hx).returns hs h1 h2
    · rintro ⟨he,hw⟩
      obtain ⟨q,hq,hm⟩ := h.covers Z he hw
      apply List.mem_flatMap.mpr
      refine ⟨_,hm,List.mem_map.mpr ⟨Z \ Star.block (row Z q) q,?_,union_sdiff_of_subset (row_block _ _)⟩⟩
      exact ((hg _ hm).spec _).mpr ⟨he.shift (row_block _ _),hq.strip he.right⟩

theorem Exact.reject (hn : ¬ ∃ W, Ext S W ∧ Beyond W t) : Exact S t [] :=
  ⟨by simp,fun W => ⟨fun h => by contradiction,fun h => (hn ⟨W,h⟩).elim⟩⟩

theorem Exact.fail (hn : ¬ Safe S t) : Exact S t [] :=
  reject (fun ⟨_,h,hw⟩ => hn (h.safe hw))

theorem Exact.report (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t)
    (hc : Safe S t) (hz : act S t = ∅) : Exact S t (if need S ≤ 0 then [∅] else []) := by
  constructor
  · split <;> simp
  · intro Z
    constructor
    · intro hm
      split at hm
      · next hn =>
          have he := hl.emit (by have := hc.1; omega) hs hz hn
          simp only [List.mem_singleton] at hm
          subst Z
          exact ⟨⟨disjoint_empty_right _,by simpa using he⟩,fun _ _ _ _ h => notMem_empty _ h⟩
      · contradiction
    · rintro ⟨h,hw⟩
      obtain ⟨rfl,hn⟩ := h.emit_iff hs hw ht hz
      simp [hn]

end Audit
