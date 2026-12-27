import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert013446
namespace Q7.Orbit013446
open Cert013446
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115489988768) (lf 202317522370640) (lf 126455917625396)) (node (lf 1220629) (lf 6241755205) (lf 3195139) (lf 17046683734)) (node (lf 8117414155484147122316) (lf 1810651) (lf 3375433) (lf 8117414155484147122316)) (node (lf 15436464290) (lf 1603340847750594628) (lf 3424633) (lf 15436464290))) (node (node (lf 7231862348606289805445) (lf 97926681079912863791333380) (lf 2039929) (lf 13422362691)) (node (lf 46732801122309) (lf 1827023) (lf 3326221) (lf 46732801122309)) (node (lf 35736342732825) (lf 123709890977949) (lf 3424597) (lf 35736342732825)) (node (lf 1433647) (lf 131407277777095) (lf 13422362631) (lf 1433647))) (node (node (lf 1946296333) (lf 13826064583) (lf 140754468831452) (lf 126457259802696)) (node (lf 1294488) (lf 186923151433796) (lf 3178785) (lf 1294488)) (node (lf 106113677893785) (lf 69825498701915) (lf 3408225) (lf 106113677893785)) (node (lf 1387137825643986964) (lf 16040943787) (lf 13892780056) (lf 1387137825643986964))) (node (node (lf 1695903) (lf 8560262142083443753096) (lf 17114710238) (lf 2064463)) (node (lf 14698127515) (lf 123709622493385) (lf 3473717) (lf 14698127515)) (node (lf 3557072931) (lf 12986944728738600452128) (lf 3506535) (lf 3557072931)) (node (lf 12685058205) (lf 1957999) (lf 10469687324) (lf 12685058205)))) (node (node (node (lf 872488965) (lf 140750441808032) (lf 1007735) (lf 12885450816)) (node (lf 29139004465171) (lf 7315496973) (lf 3350935) (lf 16913268832)) (node (lf 4228112411) (lf 1794203) (lf 3490121) (lf 4228112411)) (node (lf 2424840) (lf 1603340847750348836) (lf 3539321) (lf 2424840))) (node (node (lf 1677795333) (lf 112713432342661) (lf 25233924214) (lf 15033172035)) (node (lf 117108525703317) (lf 6510223437) (lf 3260687) (lf 117108525703317)) (node (lf 53330676293661) (lf 123709890928797) (lf 3359063) (lf 53330676293661)) (node (lf 16040468655) (lf 128108608659657) (lf 15033171975) (lf 16040468655))) (node (node (lf 86321394720901) (lf 40136939708425) (lf 139104060407996) (lf 14227767375)) (node (lf 153933775577108) (lf 1531274456545656852) (lf 3424553) (lf 153933775577108)) (node (lf 106113677861009) (lf 69825364451415) (lf 3514795) (lf 106113677861009)) (node (lf 103366241058964) (lf 893035) (lf 125354526933016) (lf 103366241058964))) (node (node (lf 1140957193) (lf 876623) (lf 141304358969569) (lf 14227783764)) (node (lf 51129505521677) (lf 119311307448473) (lf 3277119) (lf 51129505521677)) (node (lf 3557072901) (lf 141302345375905) (lf 3285391) (lf 3557072901)) (node (lf 139101174472885) (lf 7449927727) (lf 136349911810076) (lf 139101174472885)))) (node (node (node (lf 1409392645) (lf 811075) (lf 1007667) (lf 116561118134336)) (node (lf 29139004497941) (lf 15906611405) (lf 3514795) (lf 16913301604)) (node (lf 1302683) (lf 51133398294557) (lf 3244363) (lf 1302683)) (node (lf 11745452195) (lf 129757943210148) (lf 3359103) (lf 11745452195))) (node (node (lf 4899151881) (lf 125908377247941) (lf 17181909224) (lf 2064451)) (node (lf 99516339626117) (lf 6510223377) (lf 3375385) (lf 99516339626117)) (node (lf 53330676293649) (lf 139103053717709) (lf 3490135) (lf 53330676293649)) (node (lf 12886352046) (lf 128108541542600) (lf 2064391) (lf 12886352046))) (node (node (lf 647185) (lf 1477220814650114056) (lf 14093884496544902529086) (lf 15033172047)) (node (lf 10805780629) (lf 14832803989) (lf 3244331) (lf 10805780629)) (node (lf 1335331) (lf 1008928926708908190) (lf 3424613) (lf 1335331)) (node (lf 103366241058964) (lf 893005) (lf 139648178307096) (lf 103366241058964))) (node (node (lf 5436088337) (lf 1925325) (lf 141304224751809) (lf 136353669906516)) (node (lf 121506840682651) (lf 136904298930329) (lf 3440961) (lf 121506840682651)) (node (lf 55528894275589) (lf 9445746397715736690848) (lf 3441009) (lf 55528894275589)) (node (lf 69823350956079) (lf 110621361574202983892762670) (lf 12080144436) (lf 69823350956079)))) (node (node (node (lf 11074084997) (lf 55530236715013) (lf 8121147479) (lf 126456722931776)) (node (lf 46732801155093) (lf 778319) (lf 3211529) (lf 139653412798566)) (node (lf 35736342749213) (lf 12839366271999406604316) (lf 3211601) (lf 35736342749213)) (node (lf 164929563033612) (lf 13208400242012121219142) (lf 10200743943) (lf 164929563033612))) (node (node (lf 110511187435657) (lf 1630279) (lf 8523833451) (lf 116561655005256)) (node (lf 954848893111279748) (lf 941365585509941392) (lf 3490073) (lf 954848893111279748)) (node (lf 106113677910169) (lf 9298167940976811278492) (lf 3244381) (lf 106113677910169)) (node (lf 3557187603) (lf 7449976939) (lf 105563317338136) (lf 3557187603))) (node (node (lf 1302673) (lf 8560262142083443769540) (lf 140754603065566) (lf 15435874383)) (node (lf 88520954912905) (lf 1540295950055694406) (lf 3522861) (lf 88520954912905)) (node (lf 1351717) (lf 53332690051105) (lf 3359079) (lf 1351717)) (node (lf 1392794) (lf 138554371817700) (lf 109961632350236) (lf 1392794))) (node (node (lf 14027071633) (lf 128657491869900) (lf 1157564758855778496) (lf 15301640278)) (node (lf 103914654638229) (lf 1794139) (lf 3547567) (lf 103914654638229)) (node (lf 125355399856260) (lf 6778806307) (lf 3539313) (lf 125355399856260)) (node (lf 21475369022) (lf 1144045712696787118) (lf 116560312827956) (lf 21475369022))))) (node (node (node (node (lf 1335429) (lf 140750441906352) (lf 202317522370640) (lf 136351522422836)) (node (lf 15944596496403) (lf 7315497029) (lf 3227907) (lf 125359358771296)) (node (lf 8117414157133615890572) (lf 14832853147) (lf 3408201) (lf 8117414157133615890572)) (node (lf 19864518664) (lf 1603340847750594596) (lf 3449251) (lf 19864518664))) (node (node (lf 73735) (lf 97926681115943859833552900) (lf 25233924214) (lf 1695811)) (node (lf 83418980732527781374738436) (lf 1958095) (lf 3162383) (lf 83418980732527781374738436)) (node (lf 53328528777241) (lf 139103053766869) (lf 3473749) (lf 53328528777241)) (node (lf 4228243499) (lf 16040927463) (lf 1695751) (lf 4228243499))) (node (node (lf 1946263557) (lf 15436726471) (lf 140754468831420) (lf 136352864600136)) (node (lf 1253401) (lf 1531274456545656852) (lf 3277089) (lf 1253401)) (node (lf 123705863938201) (lf 69825498701911) (lf 3440993) (lf 123705863938201)) (node (lf 1387137825643986964) (lf 130857723322538) (lf 116558433779736) (lf 1387137825643986964))) (node (node (lf 1695919) (lf 647245) (lf 141304359002361) (lf 2064591)) (node (lf 119857371906203) (lf 136904298930389) (lf 3506485) (lf 119857371906203)) (node (lf 434213) (lf 1585320401457250336) (lf 3539303) (lf 434213)) (node (lf 16980091061) (lf 7449960551) (lf 123155772080156) (lf 16980091061)))) (node (node (node (lf 1409359877) (lf 1153027620096835744) (lf 974947) (lf 109964048269376)) (node (lf 46731190509587) (lf 15906513101) (lf 3416479) (lf 139653010145376)) (node (lf 6375858207) (lf 1810525) (lf 3539273) (lf 6375858207)) (node (lf 19864518664) (lf 130307766132933) (lf 3187075) (lf 19864518664))) (node (node (lf 4899020805) (lf 125908377215173) (lf 3080313) (lf 15301640259)) (node (lf 99516071190661) (lf 6510223433) (lf 3326223) (lf 99516071190661)) (node (lf 35736342700049) (lf 139103322218701) (lf 3408215) (lf 35736342700049)) (node (lf 1433771) (lf 136904835915977) (lf 15301640199) (lf 1433771))) (node (node (lf 112710479126669) (lf 44535120453641) (lf 2089087) (lf 14228774996)) (node (lf 153933305774088) (lf 14832836821) (lf 3457321) (lf 153933305774088)) (node (lf 123705863905425) (lf 69825364418591) (lf 3539297) (lf 123705863905425)) (node (lf 12617949348) (lf 7315742821) (lf 126454038577176) (lf 12617949348))) (node (node (lf 2214731789) (lf 12175328519692063703106) (lf 141304358969537) (lf 123159530176596)) (node (lf 51129237020685) (lf 136903762026649) (lf 3350935) (lf 51129237020685)) (node (lf 6778429477) (lf 9445746397716005191888) (lf 3342703) (lf 6778429477)) (node (lf 139101174472861) (lf 8523735087) (lf 16912711708) (lf 139101174472861)))) (node (node (node (lf 4630618117) (lf 1613893) (lf 811059) (lf 12885606464)) (node (lf 46731190542357) (lf 1695823) (lf 3547567) (lf 139653278580836)) (node (lf 14966579355) (lf 53332555767885) (lf 3260747) (lf 14966579355)) (node (lf 15772016811) (lf 127558718357668) (lf 3383707) (lf 15772016811))) (node (node (lf 79791760533807327459983364) (lf 125908377182341) (lf 17181909208) (lf 17046683715)) (node (lf 117108525670533) (lf 101553310987325458780586000) (lf 3408153) (lf 117108525670533)) (node (lf 87046200935750735069642768) (lf 139103053717661) (lf 3539287) (lf 87046200935750735069642768)) (node (lf 11879694480) (lf 136355080093896) (lf 17046683655) (lf 11879694480))) (node (node (lf 647199) (lf 1477224663142154248) (lf 14093884496544902398014) (lf 15034081376)) (node (lf 14563877013) (lf 14295802005) (lf 3391789) (lf 14563877013)) (node (lf 1351843) (lf 1144036915530023070) (lf 3457381) (lf 1351843)) (node (lf 1540266) (lf 7315693645) (lf 98966515908636) (lf 1540266))) (node (node (lf 11879456905) (lf 1794255) (lf 141304224555201) (lf 16913170516)) (node (lf 103914386186389) (lf 136903761928345) (lf 3473729) (lf 103914386186389)) (node (lf 125906229436579) (lf 9445746396616225063072) (lf 3457393) (lf 125906229436579)) (node (lf 69823350956063) (lf 140203773485287) (lf 109963242962996) (lf 69823350956063)))) (node (node (node (lf 13221568645) (lf 55531042086981) (lf 8523800679) (lf 136352327729216)) (node (lf 29139004465157) (lf 909391) (lf 3227913) (lf 16913465464)) (node (lf 35736342749209) (lf 12839352759550854397980) (lf 3244369) (lf 35736342749209)) (node (lf 164933992267812) (lf 1612353545167495266) (lf 10469212167) (lf 164933992267812))) (node (node (lf 83572548509828) (lf 56630687899719) (lf 8523833435) (lf 13422477384)) (node (lf 954862087519273109) (lf 1794261) (lf 3522841) (lf 954862087519273109)) (node (lf 123705863954585) (lf 9298154428528259072156) (lf 3277149) (lf 123705863954585)) (node (lf 1482805) (lf 109412288176133265261609002) (lf 10201096216) (lf 1482805))) (node (node (lf 1433745) (lf 7969930299079227113608) (lf 17181958382) (lf 15436734566)) (node (lf 972865490711117960) (lf 188024407965783) (lf 3375413) (lf 972865490711117960)) (node (lf 303139) (lf 1585320401457348688) (lf 3408231) (lf 303139)) (node (lf 12953559221) (lf 130307833233612) (lf 10469629980) (lf 12953559221))) (node (node (lf 7674638256168252833928) (lf 5436448837) (lf 1157563659344150720) (lf 15435874390)) (node (lf 121508719763613) (lf 6376104027) (lf 3178821) (lf 121508719763613)) (node (lf 125356406513796) (lf 7181492323) (lf 3252619) (lf 125356406513796)) (node (lf 175926223028256) (lf 1144045712428351662) (lf 12080300084) (lf 175926223028256))))) (node (node (node (node (lf 1327236) (lf 140750441906336) (lf 24696963152) (lf 16912908340)) (node (lf 29138736029715) (lf 5167947789) (lf 3252619) (lf 126458870415456)) (node (lf 4228128799) (lf 1827035) (lf 3424585) (lf 4228128799)) (node (lf 2424868) (lf 1603336999258325028) (lf 3473785) (lf 2424868))) (node (node (lf 581639) (lf 117111747322053) (lf 25233924214) (lf 14227767363)) (node (lf 86321931657349) (lf 1712209) (lf 3211535) (lf 86321931657349)) (node (lf 35736342732817) (lf 139103053766813) (lf 3490133) (lf 35736342732817)) (node (lf 7449600047) (lf 130857454854342) (lf 14227767303) (lf 7449600047))) (node (node (lf 5167620109) (lf 1646665) (lf 140754468700348) (lf 16913072200)) (node (lf 18143619751945) (lf 186923151433748) (lf 3375401) (lf 18143619751945)) (node (lf 106113677893777) (lf 53332690001951) (lf 3473761) (lf 106113677893777)) (node (lf 169328347742228) (lf 1941613) (lf 10201251864) (lf 169328347742228))) (node (node (lf 113261375897744) (lf 745549) (lf 141304359002337) (lf 17046683727)) (node (lf 1286173) (lf 123709622493337) (lf 3522869) (lf 1286173)) (node (lf 303109) (lf 1585320401323032608) (lf 3539307) (lf 303109)) (node (lf 16980091037) (lf 8523735147) (lf 125354795368476) (lf 16980091037)))) (node (node (node (lf 2483101701) (lf 565315) (lf 974899) (lf 12885549120)) (node (lf 46732801122323) (lf 14832738501) (lf 3449251) (lf 126459138850916)) (node (lf 1319071) (lf 53332555817045) (lf 3162443) (lf 1319071)) (node (lf 1400875) (lf 130307766132901) (lf 3219847) (lf 1400875))) (node (node (lf 1677860873) (lf 117111478853765) (lf 141303956185305) (lf 15435874371)) (node (lf 117108257235077) (lf 53331750363153) (lf 3490067) (lf 117108257235077)) (node (lf 53328528744465) (lf 123709890863261) (lf 3424599) (lf 53328528744465)) (node (lf 16040452267) (lf 136904835899593) (lf 15435874311) (lf 16040452267))) (node (node (lf 112710479093893) (lf 44535120437257) (lf 69826438225983) (lf 704591)) (node (lf 153933775577096) (lf 14564368581) (lf 3506473) (lf 153933775577096)) (node (lf 123708011454617) (lf 140202833862875) (lf 3375461) (lf 123708011454617)) (node (lf 12617949332) (lf 7315693645) (lf 136349643374616) (lf 12617949332))) (node (node (lf 2214731785) (lf 1695949) (lf 141304358772929) (lf 125358553464916)) (node (lf 10477894764999764770828) (lf 136904298930377) (lf 3375425) (lf 10477894764999764770828)) (node (lf 3557072901) (lf 9445746397716005191840) (lf 3375473) (lf 3557072901)) (node (lf 139100905971869) (lf 69826438324327) (lf 139648446742556) (lf 139100905971869)))) (node (node (node (lf 4630683653) (lf 46734412161093) (lf 8523817079) (lf 123158187999296)) (node (lf 29138736029701) (lf 663631) (lf 3383707) (lf 136354877866086)) (node (lf 1826975) (lf 53332555767837) (lf 3342667) (lf 1826975)) (node (lf 15771984035) (lf 129757741613220) (lf 3441023) (lf 15771984035))) (node (node (lf 84122371432581) (lf 954875284611965060) (lf 16712007896) (lf 13422420040)) (node (lf 117110136348821) (lf 123709085556937) (lf 3424537) (lf 117110136348821)) (node (lf 88521357631641) (lf 139103053652125) (lf 3359067) (lf 88521357631641)) (node (lf 12886352016) (lf 136355080077512) (lf 85772107743256) (lf 12886352016))) (node (node (lf 647215) (lf 1477224663142137864) (lf 14093884496544365527102) (lf 15301640271)) (node (lf 10805780617) (lf 121510599237781) (lf 3440941) (lf 10805780617)) (node (lf 11476967587) (lf 1843297) (lf 3506533) (lf 11476967587)) (node (lf 1540250) (lf 139104127639781) (lf 105563585773596) (lf 1540250))) (node (node (lf 14026940553) (lf 1925327) (lf 141303956119745) (lf 139652204838996)) (node (lf 121506572230805) (lf 1117015867454554312) (lf 3506497) (lf 121506572230805)) (node (lf 125906229436549) (lf 6913040483) (lf 3482023) (lf 125906229436549)) (node (lf 1432213954964602910) (lf 140203773452463) (lf 12080242740) (lf 1432213954964602910)))) (node (node (node (lf 11074183301) (lf 55531042021381) (lf 8523800663) (lf 16913006656)) (node (lf 46731190509573) (lf 1712335) (lf 3178765) (lf 139654620758136)) (node (lf 53330676293663) (lf 12839366271999003951132) (lf 3342673) (lf 53330676293663)) (node (lf 164933992267788) (lf 1612353544697692230) (lf 12080021511) (lf 164933992267788))) (node (node (lf 109960827576452) (lf 98530627489893313900199942) (lf 141304224653501) (lf 123158724870216)) (node (lf 954862087250813060) (lf 1786068) (lf 3391773) (lf 954862087250813060)) (node (lf 123708011454623) (lf 1826911) (lf 3342685) (lf 123708011454623)) (node (lf 169328347856932) (lf 16040960235) (lf 109961363914776) (lf 169328347856932))) (node (node (lf 1695889) (lf 8560262138234951729288) (lf 17181958366) (lf 16643981391)) (node (lf 1269787) (lf 188024407908422) (lf 3391797) (lf 1269787)) (node (lf 3557072931) (lf 12986944728738600452128) (lf 3424615) (lf 3557072931)) (node (lf 12953559197) (lf 138554371817676) (lf 13892812828) (lf 12953559197))) (node (node (lf 3422724115) (lf 6241787981) (lf 3162371) (lf 16643981398)) (node (lf 8117414157133615939732) (lf 12765696389844770185242) (lf 3227973) (lf 8117414157133615939732)) (node (lf 1892515) (lf 1876069) (lf 3375481) (lf 1892515)) (node (lf 175926223028256) (lf 202317522370640) (lf 123157382692916) (lf 175926223028256))))) (node (node (node (node (lf 1089541) (lf 1153027620096835744) (lf 24696946768) (lf 139650057355316)) (node (lf 46730922074131) (lf 7315628109) (lf 3285391) (lf 136354475212896)) (node (lf 6375612447) (lf 14967070875) (lf 3457353) (lf 6375612447)) (node (lf 19864518664) (lf 13134568224772871192612) (lf 3506553) (lf 19864518664))) (node (node (lf 1122313) (lf 125907840344261) (lf 25233924214) (lf 704579)) (node (lf 99516339658901) (lf 5436448841) (lf 3244303) (lf 99516339658901)) (node (lf 53328528777233) (lf 139103322218709) (lf 3539285) (lf 53328528777233)) (node (lf 1450159) (lf 136904835916005) (lf 704519) (lf 1450159))) (node (node (lf 9887797112474236461060) (lf 44535120453701) (lf 1153060608667254972) (lf 139651399532616)) (node (lf 1261025489527668744) (lf 186922681532436) (lf 3408169) (lf 1261025489527668744)) (node (lf 123708011454621) (lf 69825498701855) (lf 3490145) (lf 123708011454621)) (node (lf 103915996881045) (lf 7315742821) (lf 123155503644696) (lf 103915996881045))) (node (node (lf 1187857) (lf 745551) (lf 141304359002305) (lf 17047347326)) (node (lf 51129505521685) (lf 136903762026697) (lf 3244351) (lf 51129505521685)) (node (lf 827429) (lf 123710025212121) (lf 3211631) (lf 827429)) (node (lf 106115557138589) (lf 8523735143) (lf 126454307012636) (lf 106115557138589)))) (node (node (node (lf 4630585349) (lf 581699) (lf 1007715) (lf 13893107776)) (node (lf 15944596496389) (lf 15906480325) (lf 3482023) (lf 136354743648356)) (node (lf 14966595743) (lf 53332555816989) (lf 3195211) (lf 14966595743)) (node (lf 1342130966160039970) (lf 129757943210180) (lf 3416479) (lf 1342130966160039970))) (node (node (lf 4899086345) (lf 125907571875973) (lf 140754200363224) (lf 16643981379)) (node (lf 117110136316053) (lf 5436416017) (lf 3178773) (lf 117110136316053)) (node (lf 53330676293657) (lf 139103322218653) (lf 3473751) (lf 53330676293657)) (node (lf 1958063) (lf 136355080093924) (lf 16643981319) (lf 1958063))) (node (node (lf 385041) (lf 1477224663142154308) (lf 14093884496544902529118) (lf 1695830)) (node (lf 1261025489527668744) (lf 14564368533) (lf 3522857) (lf 1261025489527668744)) (node (lf 8265006124671624773776) (lf 140202833862815) (lf 3391845) (lf 8265006124671624773776)) (node (lf 12148048020) (lf 893029) (lf 16912678936) (lf 12148048020))) (node (node (lf 5435957257) (lf 1794253) (lf 141304224751841) (lf 126458065109076)) (node (lf 10478164982626875818004) (lf 123709622395033) (lf 3408193) (lf 10478164982626875818004)) (node (lf 6778429477) (lf 9445746397716005126304) (lf 3408241) (lf 6778429477)) (node (lf 1135012671898681500) (lf 69826438291503) (lf 105565196386356) (lf 1135012671898681500)))) (node (node (node (lf 4630814725) (lf 55531042054213) (lf 8121147495) (lf 125357211287616)) (node (lf 46730922074117) (lf 647239) (lf 3178761) (lf 16913317990)) (node (lf 1318945) (lf 53332555702301) (lf 3178833) (lf 1318945)) (node (lf 128654538793122) (lf 1892455) (lf 3539327) (lf 128654538793122))) (node (node (lf 110511187370117) (lf 1026937276964839556) (lf 140754200363224) (lf 13893173320)) (node (lf 117110136283269) (lf 123709085524113) (lf 3473689) (lf 117110136283269)) (node (lf 106113677910173) (lf 8265136760400524181660) (lf 3178845) (lf 106113677910173)) (node (lf 3557187619) (lf 1925227) (lf 98966247473176) (lf 3557187619))) (node (node (lf 9961593105864873607174) (lf 128106595131529) (lf 14093884494345342271550) (lf 15302516836)) (node (lf 14563942553) (lf 990910679573102740) (lf 3457325) (lf 14563942553)) (node (lf 1400995) (lf 53332690051153) (lf 3539301) (lf 1400995)) (node (lf 12617859226) (lf 139104127590605) (lf 10469531676) (lf 12617859226))) (node (node (lf 11879587985) (lf 1925339) (lf 1157564759124213952) (lf 15033172054)) (node (lf 121506572230797) (lf 1008925627771322520) (lf 3522881) (lf 121506572230797)) (node (lf 125356406513826) (lf 7181475939) (lf 3506545) (lf 125356406513826)) (node (lf 1581121) (lf 1076488969238724782) (lf 13893009460) (lf 1581121)))) (node (node (node (lf 13221798021) (lf 97926090784102505085681668) (lf 7986798679) (lf 139650862661696)) (node (lf 46732801187861) (lf 1695943) (lf 3244301) (lf 17047715966)) (node (lf 18143888220177) (lf 139103322218715) (lf 3391829) (lf 18143888220177)) (node (lf 164933992218636) (lf 1612353545167495238) (lf 12885426183) (lf 164933992218636))) (node (node (lf 1155085) (lf 98531217785703672605851654) (lf 141304224522429) (lf 125357748158536)) (node (lf 1302681) (lf 1744981) (lf 3522845) (lf 1302681)) (node (lf 88521223381137) (lf 53332690034775) (lf 3375457) (lf 88521223381137)) (node (lf 169328347856916) (lf 15906726059) (lf 10201194520) (lf 169328347856916))) (node (node (lf 1433759) (lf 8560262142083443769480) (lf 140754603065566) (lf 16644694136)) (node (lf 10671595675) (lf 1540295950055694406) (lf 3424565) (lf 10671595675)) (node (lf 6778298403) (lf 1585320401457348640) (lf 3457383) (lf 6778298403)) (node (lf 16980123837) (lf 138554371768524) (lf 116558702215196) (lf 16980123837))) (node (node (lf 1234013787435204627) (lf 7315529805) (lf 3187075) (lf 2064470)) (node (lf 8117414157133615939724) (lf 14967087323) (lf 3227975) (lf 8117414157133615939724)) (node (lf 1892527) (lf 59930162274341) (lf 3408249) (lf 1892527)) (node (lf 21475368992) (lf 24696963180) (lf 125356405981236) (lf 21475368992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a86187833f06bd 0x1a8e154831706c9 0x15fc352c58f09b9 0x1aa62c7857e8d4f) (w 0x1102355c48d09bd 0x15ec28846ad864e 0x1abe000826b0906 0x13da358c58f0a3d)) (q (w 0x15d42a946b38926 0x424284828d6b 0x12042c684a48907 0x13c2242c00100ae) (w 0x1ae62c086b78b06 0x164c2ac46bb83f6 0x1afe17584328d7b 0x1492360c58f09dd))) (q (q (w 0x5ac0de44918922 0x1b0e24985888a4b 0x12aa362c1630379 0x742244c0570912) (w 0x52c03244ab816a 0x1b2624884e28d8f 0x137626e858f0965 0x13b2272c49309c9)) (q (w 0xf5c13c46cb8b26 0x16542c1852c8d9b 0x1b4619984488d9f 0x1b4e0b981750009) (w 0xd7a36ac12103fd 0x14a416d46d78686 0x15641cd4495892a 0x1b6e2c185808db3)))) (q (q (q (w 0x165236ec01d0009 0x7522aec55d0b06 0x1b7e06081e30222 0x164c2c846e18186) (w 0x1b960f181cc8dc7 0x1b4c0e746e7815e 0xd7a375c0af0dd3 0x732376c3150252)) (q (w 0x78c0e546ef83d2 0x1642379c6d30de3 0x15b22c8c4510d96 0xb4c1ca46cb8dc6) (w 0x1bd62c7854085a7 0x151a37bc2eb0869 0x1be627a85478a92 0x111237dc3a70861))) (q (q (w 0xb341c946fd8666 0x1c0613b83388dff 0x9ac252858d0a1d 0x164c2b6470380ae) (w 0x1c1e0a986dc8e0b 0x1c2e0e58709839a 0x10ba386c11301c5 0xf54366470f874e)) (q (w 0x16462c881f88d9b 0x19c2388c2f30cf9 0x1c4e335867508d2 0x17bc30284710c05) (w 0x1c5e23286148e2b 0x1922a8c5830aa1 0xba433847198c96 0x1ac42bf471b85e6))))) (q (q (q (q (w 0x1c7e35284ee8e3b 0x153a390c3ad0869 0x1bd428f46c18d82 0x137c2c184d48deb) (w 0x134e2c784d289bf 0x1b0c212472389de 0x12342a144f789ee 0x72a361c365091b)) (q (w 0x163c2a7472583d2 0xe24394c56f0e4f 0x8ac1c9472b880e 0x153e354854e8e5b) (w 0x12fa26bc57509ad 0x123c27044bf8926 0x154c2ba85228d53 0x1cbe233845a8aa7))) (q (q (w 0x7fa398c369029d 0x1ae40ff44f789ee 0x1cce24785848d73 0xa36147828d0881) (w 0x1cd61e2830b0881 0x7fc39bc71f0389 0x12f62c784bc8e73 0x7fa39dc6a70849)) (q (w 0xbcc21b471f8e3e 0x1cfe231842e8e7b 0x15623a0c6c9058d 0xdd41c245598e0a) (w 0x1d0e0f584448e0b 0xad41b947458666 0x1d260f284448e8f 0xb1a3a5c34308a5)))) (q (q (q (w 0x1112245c48b0a3e 0x143c135474d88c6 0x1d3e39484068a1f 0xe3a3a8c4670885) (w 0x37c0ea47538456 0x1cc608687308eab 0x1a3a290c5830a41 0x114a3abc60302d6)) (q (w 0x11523acc40d0822 0xb1a204c4570812 0x1bc12744558132 0x6b40e9445784a2) (w 0x11823adc3bd07f2 0x101a3aec1d5060e 0xdd41c1475f8562 0xf9c1a184088ec3))) (q (q (w 0x11fc286826a8ec7 0x1dc0d4806488ff 0x1d9620a84248353 0x1923b3c1df0889) (w 0x10642134769817e 0x1cb23b6c5e10ed7 0x7a4222476f8752 0x11f42c584ae8ee3)) (q (w 0x13a2051c0010146 0x15c0fa84a90ad2 0x13a60ed81ca895f 0x5ea3b9c30301c5) (w 0x14a20bbc1770006 0x2640e2417b8b26 0x14342c5849c8a53 0xaa4158826b008e)))))) (q (q (q (q (q (w 0x1dd635381bc8a1b 0x76415d811101c5 0x104420685908eef 0x1de635381be8b23) (w 0x1b1a3bdc2ab04a5 0x1adc25a46c78276 0x8be11783928efb 0x161c1c9c5490971)) (q (w 0x10ac3bfc0c90973 0x10ac25c80ca8f03 0x121c28944b98062 0x5940c5448784d6) (w 0x1e0e3bc842a8a27 0x10ca3bcc779084d 0xc4067478585e2 0x1e261d6842e8f0f))) (q (q (w 0xb0a3c5c1230f0d 0x85c163478d842e 0xdd41e783828f1f 0x27c18a878c8f23) (w 0x1e5609780c88f27 0x10d23cbc2170711 0x1c9c263479985e6 0x132c2ba84b68f37)) (q (w 0xc40c580cf0f3b 0x1446288826a8f3f 0x14123d0c2ab06c9 0x1adc26447a38d6e) (w 0x1e96237868a8d6f 0x13223d3c6b90855 0x1adc0c544c98b06 0x1eae38e82c48f53)))) (q (q (q (w 0x10c23d6c4190852 0x153c3b047af88e2 0x4a43d347b18846 0x145c2c584a28f67) (w 0x123c26547b580ae 0x1ede1798432891f 0x10ba399c7330995 0x6cc10347b98756)) (q (w 0x1eee05a81cc840f 0x7323bac7750851 0xdd41cc47bd815e 0x33a3e0c23b0f7f) (w 0x129402b47c389ba 0x124e24984ba894b 0x12d225dc6a70855 0x1aa426544b58b06))) (q (q (w 0x1aa60bd84c48997 0x9523e2c51f0589 0x1b0c2c047c78556 0x94a361c2ab0856) (w 0xb8416b47c9855a 0xf1422447cb8652 0x33c26e81be8f9b 0x1f460cb81d88f9f)) (q (w 0x3343e9c77d03fd 0x1f5e0b5818a8fab 0x9aa3ecc4770865 0x27c162426b8a2a) (w 0x15fc2c7851f0a2b 0x1b2416247db884e 0x13123efc1bf0fbb 0x123429647e18d7a))))) (q (q (q (q (w 0x5ec280448d86be 0x93c3f1c2d90a5b 0x1c7638e82c08fcb 0xb0224dc57b0935) (w 0x160c2b8451f8a3e 0x15ec27e45818b02 0x162c23e800089fb 0x1f9e19f82d888fb)) (q (w 0x19da3f4c3c1032d 0xaac20347eb8832 0x147e2c7851e8fdb 0x108a3f7c1dd03a9) (w 0x9623f8c3830816 0xb223f9c2390426 0x612164c2130102 0x1fde0e087f58996))) (q (q (w 0x1b6238ec71d084d 0xc0c0ea46d98b26 0x12a62b484a88ff3 0xcea2b4c47f09f5) (w 0xdc219dc26d04e6 0x116a1b8c2a1053a 0x162c26047fb87e6 0x1c0a260c0570946)) (q (w 0x116a3fec34b0692 0x105c21247ff877a 0x200e0b585c89003 0x11622c7c58f0f89) (w 0xbfc22e47c5877a 0x15fc04c858e900b 0x2026371857c900f 0xe0a405c34d08b9)))) (q (q (q (w 0x1ad41c4480d8826 0xf841cd480f8b0a 0x624080009023 0x6dc240c1690905) (w 0x12a402b48138372 0x20561ba839a8953 0x1fa23b9c0f50ee5 0xa841a847e9835a)) (q (w 0xd4e150835286a3 0xfe21fdc2a307f5 0xa8c1fb43f98546 0xae614e82b887ef) (w 0xaca0d4c2a30351 0x9411e42b3852a 0x8fe012823e847b 0x87a019c0230065))) (q (q (w 0x834111421f841a 0xfc614d83f08447 0x1cc2110c20d0441 0xa8c3ad407980f2) (w 0x143614a850c8e63 0x15a253c4a700ad 0x12b403f40578946 0xbf629a82fc80ff)) (q (w 0xbf21ddc5650775 0x15d428342fd8b26 0x12b62ba855e8947 0x1422283c5750ae5) (w 0x152429845098a92 0x1fe2a4807e8a63 0x1362282c5830a09 0x13e426744d989f2))))))) (q (q (q (q (q (q (w 0x15e2c58056899f 0x143a000c58d0001 0x15ec27f44f98b1a 0x128627584a089ff) (w 0x8fa11ec20f0479 0xa5c11e423f841e 0x8fe14b823e847b 0x90a120c29f0481)) (q (w 0x6e42414243853e 0x3843f744eb836e 0x19442d484848a1f 0x59c0c544858c52) (w 0x152602c81b28a6b 0x33a2afc3cf080d 0x59c3c845658efa 0x101c26485708ae7))) (q (q (w 0x11c423786148aeb 0x160e018877a8af7 0x62a2c5c03f033d 0xf14203458d8f36) (w 0x1d6e15487028b27 0x9523f7c4a3096d 0xf3c3cb47a38f46 0x206604c81be902f)) (q (w 0x206e27786a50d89 0x187a40ec0b10009 0x67a40fc47108c6 0xc40c548218082) (w 0xb409680ce9047 0xd041a38702825b 0x209e01f8102904b 0x15c2414c0930bd5)))) (q (q (q (w 0x13fc11f482b8a0a 0xf9c228423f894e 0x10743a5482d8836 0x84c11c824e8e97) (w 0xf141f0838f074a 0x128c2838407080a 0x20c61f284f8905f 0x9aa419c3e107fd)) (q (w 0x1caa135c30d0626 0x20ca395c3cf0556 0x1b3c16c48338a0e 0x1aba41ac44f0d9f) (w 0xe1241bc08d0142 0x6bc1fc48398426 0xe9c1c843f9874a 0x24c18a82c49077))) (q (q (w 0x20fe2a38576907b 0x12c2420c72907fd 0x1e5416d884382f6 0x211e35b8184908b) (w 0x212609781210bc5 0x9e2425c1670705 0xf5c1ea884d8bee 0x21462a98382909f)) (q (w 0xb72429c4cf0311 0x215611d841f0a66 0x129a428c16710a1 0x1ce242bc1f103e6) (w 0xf841d2485982c6 0x208a42ec23910b7 0xa14023485f82c6 0x32a009c4550026))))) (q (q (q (q (w 0x124422a48618046 0x2196307827890c7 0x1a12433c4fd093d 0x218c2aa483d907a) (w 0x15a410f4863870a 0x21a60f684448ad3 0x672435c3e108b5 0xf54224419d831a)) (q (w 0x21be20e867c90db 0x89e11383a9071d 0x21c61f283c707fd 0xe0a439c30d0589) (w 0x113a43ac3c706ee 0x10d243bc3e70836 0xbb43c448798756 0x21f6176887890f7))) (q (q (w 0x13e243fc3cd0a21 0x220643a83890436 0x101c1ff82a91061 0xa6c14c844e9063) (w 0xc341a082fc9107 0x221617d82c485fb 0xb1a443c11b0191 0xa0418c4889841a)) (q (w 0x15c29b82c7058a 0x14ec18c488b910a 0xa041634487890e 0xc4c1ad4281858a) (w 0x119c306488d8552 0x5c0c5488f8cca 0xc40c448918052 0x6141bf83fe9127)))) (q (q (q (w 0x9ec161437f834a 0xa6c20242c384fa 0x1c5c30f4895852a 0x119c239868a8e2f) (w 0x15ae2b583f0912f 0x22660f481ed0ba9 0x62a44dc0230199 0xa04243489d818a)) (q (w 0x22164428487858a 0x101c41882b10949 0x227e0ac81849063 0x2286016812b019d) (w 0x5a4451c48310ad 0xe0a452c1b70372 0x13ac28848a782be 0x22ae09787a69153))) (q (q (w 0x33a456c41905b5 0x9e208fc02d023e 0x4bc0fd48af8c96 0x22ce33182789163) (w 0x13e23dac7b50565 0x220643a8881079a 0x22d60cc8289008d 0x4ac25348b78336)) (q (w 0x144e01485129173 0x1c0a45dc17b05b9 0x22f632a862b0b56 0x22fe43088890e05) (w 0xff2453c379114d 0x882460c2950536 0x83416042219122 0xa5414c835a9123)))))) (q (q (q (q (q (w 0x23160b980049187 0x7fa463c81d0bc5 0x87416348c98256 0x7c40fc48cb8d62) (w 0x166c2eb8702919b 0x23461598404919f 0x212a469c2a506e5 0xeac30048d586ee)) (q (w 0x11ac21848d78be6 0x236e1a182da91b3 0xa5c44a882b04a5 0x11a443d48dd852a) (w 0x2386365840491bf 0x238e1d682ed0869 0x239604981210f0d 0x113a473c1e70399))) (q (q (w 0x5ec37182d910ba 0xd0c227485d883a 0x12d42a148e9883a 0x113c36583fc91d7) (w 0xf2e1e588d48d97 0x33a3b4c17f0ed1 0x322047c029011e 0x235616285270926)) (q (w 0x2352476c493018d 0x1a2418a81230126 0x218e0b5886291df 0x8f611e84ff0a21) (w 0xec427fc2ed0865 0x23c61be88ef072e 0x218c20987410381 0x1244163486382d6)))) (q (q (q (w 0x133429a48f38126 0x1914018821711e6 0x23c647886970756 0xc2c1b781150181) (w 0x1ac404980c3058a 0xa9420f82dd0a56 0x45c29784a304a6 0x23bc04980c705ba)) (q (w 0x19fc11d841f0062 0xeb432283a70d2e 0x12c2297c8f10d22 0x8ec29788f39176) (w 0xe9c34b867f083e 0x23c434883ad0c8a 0x23c611d82dc8a5f 0x13c436a48f5883e))) (q (q (w 0x12c2472c8e5096a 0x1b6620d83e70db2 0x32247bc01d0171 0x4841ba80930db2) (w 0xeac1d686970d22 0x187434f88e50c8a 0x23bc297847508d2 0x92e12584048a5f)) (q (w 0x1b660d58157032d 0x1ce40ff800d0ac9 0x154c1c44565812a 0x116a3c6c2170f1a) (w 0x4740fd48ef835e 0x1ea63d481fe91f3 0x10ca35bc6b70311 0x20fc20348fb88c6))))) (q (q (q (q (w 0x118c22d48fd86ca 0x2406298856091ff 0x322481c1230191 0xd8a482c2db1086) (w 0x150c20281fd089a 0x12dc25a850709e2 0x4bc01882ab019e 0xaac09488fc896f)) (q (w 0xb8c21948fd862a 0x235609088d4920f 0x208a431c09910c5 0x132c4114909899e) (w 0x24360b185291217 0x2062487c5530581 0x14c416c49118d4a 0x24561cc89138ac2))) (q (q (w 0xffa48bc2e70f71 0xaac2024919879e 0x247617987889237 0x8d248fc33d08b1) (w 0xc4c41b4235803e 0x5ac3b04837861a 0x248e048878a9243 0x1d6a492c6bd0731)) (q (w 0x29c0e6475b8562 0x24a621d8702924f 0x24a243fc3c710fd 0x1bd416049298872) (w 0xc4c10a888d0deb 0xfac4708408911b 0x7b40e648e183e2 0x15c24e80469257)))) (q (q (q (w 0x8d611a838e893b 0x58c0c5492d9076 0x1d6c143835a925f 0xf9421d87031062) (w 0x1d2c08e813107d6 0x15c42ca81fd0812 0x7fa143c4f10a86 0xd8a2cac54b0d66)) (q (w 0x4ac159474b8556 0x1f02498c1ff080e 0x1efa3e0c41d07ce 0x94a3dfc41b07ce) (w 0x15741cf42538476 0x15761f381f1105a 0xabc129882b0809 0x163c2a0482b805e))) (q (q (w 0x71440981be9267 0xfac1f28702926b 0x24e61738434926f 0x1c0a49dc3e90809) (w 0x20d249ec1f103e6 0xd2420e83e70476 0x1d063a081c4927f 0x218a4a0c16b0309)) (q (w 0x20340de4943842e 0x13aa4a3c727128b 0x25260e281bd012a 0x4843e1c7c30389) (w 0x12b4291494b8122 0xd1419f8702895b 0x253e2358432929b 0x1afa4a8c02701b5)))))))) (q (q (q (q (q (q (q (w 0x85c3f2495388d6 0x255e09881fe92ab 0xb5a4acc3a70869 0x25c000495b8152) (w 0x1acc2994087810e 0x257e0bd82de92bb 0x94a4b0c23b05bd 0x4bc0ff47ef8fde)) (q (w 0x1bc036836292c7 0x80c08681a892cb 0x1bc2034967840a 0x51409b806492d3) (w 0x25b60b5838892d7 0x6f44b7c4130709 0x25ce04481be92e3 0x102c209816b0ee9))) (q (q (w 0x25d608680da8eeb 0x1b6c0df840d084d 0x25de27784f10d4a 0x116a4bcc3150fb5) (w 0x153c1c1497b87ea 0x11f427d821e92fb 0x614399842892ff 0x2606155835a8e67)) (q (w 0x260e187834106bd 0x104c4bec97d0851 0x2140e04985881a 0x72a4c3c16b0372) (w 0x197c366498982e6 0x245420788348d9b 0x20d611d841d0686 0xe3c48ac01f0009)))) (q (q (q (w 0xe940be83bd1076 0xd6a4c5c3a707f2 0x177413c498d8dea 0x27c04885c28bbb) (w 0x264600d8236931f 0x264e05482e905ad 0x1e1a088c1110181 0x14c416d4787825e)) (q (w 0xd0c1f388150ac2 0x158635e88148a63 0x265615182a108b1 0x114a499c93306bd) (w 0x118c2184997868e 0x266e24a853e9333 0x19ca4cec57b0d11 0x14c24cfc61108e2))) (q (q (w 0x266c1af4531883a 0x268e18584449343 0x7324d2c1e303a9 0xf8420149a783c2) (w 0x26a613b83368807 0x24ce09483151265 0x106c0f883ef08a1 0x15662ac83fe87df)) (q (w 0x7624d5c159039d 0xf8448f49ad8222 0x26a613889a8923f 0xb621aec54306b9) (w 0xab41b149af8686 0x20d61f388349363 0x17ea3c8c16f0f21 0x4440ea49b3906a))))) (q (q (q (q (w 0x30c4dbc1df136b 0x1b2e42d86ca9373 0x24b2166c2cd071d 0xe941fc8271077a) (w 0x24b61ea844290b7 0x124ddc1df0409 0xd0411e49bd8166 0x8ec45d423d8686)) (q (w 0x26ce4d985f2937f 0x3224e0c66704f1 0xe12479c23b11e6 0x11120b8c21902e2) (w 0x1df4064421983c6 0x2716155824e9387 0x28a4e3c81f0889 0x147c28149c98016))) (q (q (w 0x273626781849397 0x12b416349cf8ac6 0xdd411d8217073a 0x27460ab8180895b) (w 0x1c5a4e9c65f04f1 0x10ec17e4717912e 0x225e2ed88ce85fb 0x25fa467c43b127d)) (q (w 0xa6411e493f841a 0x209614c8824847b 0x25323fec2990ff9 0xa543ad494d8532) (w 0x24de14d89368eb7 0x15724bfc41d135d 0x107c479455d8836 0x221614c888491e7)))) (q (q (q (w 0xa1a445c2991115 0x16c0da42878686 0x9c41ef41b18362 0x106438e41b587b2) (w 0x8f6107823c87b3 0x22121efc1670e55 0x27c3ef471d9112 0x1e6c3cb472b862a)) (q (w 0x1c761f2871c8f37 0x4ca3efc1530009 0x57424144c18982 0x11d4483415d82d2) (w 0x269e05389a6910b 0x2ac4eac17d0009 0x2766277896293af 0x7524edc3bf03a5))) (q (q (w 0x133c0c549dd81c2 0x114c0d2844e93bf 0x3fe07080fe889f 0x11124f0c21707bd) (w 0xf9c42049e3865e 0x10ac4ef858893cb 0x26416249df8062 0x27a64c281c093cf)) (q (w 0x215c4f5c09b09d5 0x1c06138870093db 0x18523e4c02f0f91 0x11124f7c61f08d2) (w 0x118c4f8c4430522 0x27d6179824093e7 0x27de04881210e71 0x182c30f88350c31)))))) (q (q (q (q (q (w 0xeac12149f98c2a 0x16224fdc26104b6 0x2642e649fd939a 0x28064f2892093ff) (w 0x280e20985510705 0x322502c41d0bf5 0xeac13044dd89ba 0x1e740654a0785da)) (q (w 0x13323cec0310312 0x5ac3004a098922 0x2842754a0b8d1a 0x1d82506c1bd038a) (w 0xf9c34e49e593ca 0x1d9434a4a0f9002 0x283e5078a118d32 0x902509c2ed0481))) (q (q (w 0x21043c849399272 0x2856171842e9083 0x1d3a420c3cf1081 0x11bc4f1474f8556) (w 0x2866233845e942f 0x11cc0a3832f06dd 0xcd419282789437 0xa8c14f83a4943b)) (q (w 0x287e05b8004853f 0x199a510c1630335 0x48427b4a2388be 0x289e4ca8666944b) (w 0x38a514c4610ccd 0x1840e981d903ca 0x257416c4a2b84e6 0x28b60a6837092bb)))) (q (q (q (w 0x10a23d8c4170f61 0x28be10b880f901e 0x332518c1670f61 0x5041024a338926) (w 0x28de0b18732946b 0x23de0e588f70399 0x2d44734a3983d2 0xa8415184609477)) (q (w 0x28fe0988488947b 0x612015c02b0315 0x5540e84a4182c6 0x74c0ea81970ee6) (w 0x1dce031806104ea 0x168c1498a0d10ad 0x7942234a438c46 0x58c0e24a45865e))) (q (q (w 0x204e4098528948f 0x28b2524c1e30cc5 0xe9c14f4a2d85e2 0x292e2648940853f) (w 0x195c526c1f909e2 0x195a527c65b053e 0x20c2528c29f1282 0x131426482fd0ae2)) (q (w 0x194c06e83c514a2 0x285c0ea84430c96 0x168c14981e50dfa 0x1afc15e48318c46) (w 0x20c42ee89f70b82 0x198c52781f103e6 0x5ac139827504da 0x20c632d829f0cae))))) (q (q (q (q (w 0x288250bc8530af1 0x27445154a4f87a2 0x20c41cb80630cc6 0x206e40d81f89063) (w 0x20c45114a2b8b22 0x302418c2a10546 0x183c5168a2380c2 0x30c5114a539062)) (q (w 0x17743a1866294ab 0x85c4c6830b062a 0x20d432d829f0cae 0x192c3db86370556) (w 0xd0c52a85c10d7e 0x9b43278a530ca6 0x20c4307827304ea 0x7b44934831944e))) (q (q (w 0xa7c4f08656924f 0x193c51388350cb6 0x289c35f864a944f 0x177404980c6944f) (w 0x9cc13a826d028e 0xcea063c8850c96 0xdbc10581e903ce 0x31a105c29d0542)) (q (w 0x124c0d9820b022e 0x18c02e865b10aa 0x31e44286370c9e 0x24c16388ed0a4d) (w 0x9d413681470bba 0x2214325821704e6 0x1740d9820a8677 0x45c19d405d80c6)))) (q (q (q (w 0x31c14f865700ba 0x221417686370062 0x17641885f70866 0x31e0e580b10fbd) (w 0x152a105c1e711ce 0x193c1a1874b10a6 0x17432986370062 0x195a19dc9950cce)) (q (w 0x193c32d8531075a 0x48c19d46578756 0x194c10585dd0cae 0x9cc13a826d00ba) (w 0x199c41885f70862 0x289c31b405d932a 0x170451682f30ca6 0xb1202ec43300ba))) (q (q (w 0x56404088231412 0xc2c0f081cb039a 0xbc431b864b0b82 0xdc41b782ed05c6) (w 0x20c42fb829d0542 0x564040879e8417 0x1ea219dc1cb039a 0xcec07c83719356)) (q (w 0x18da07cc031022e 0x50c2e080f909fe 0x183c41885f70416 0x2d41b840f980ba) (w 0x17dc31b82f70062 0x183c2e0812f1062 0x82e07c865300ba 0xa8c10586571451))))))) (q (q (q (q (q (q (w 0x10c407c86530542 0x7340f6866281f3 0x20c42fb80f9014e 0x16541b240f98866) (w 0x4a418a820b8556 0xbcc329864b0c6e 0x9d42ee87850d7e 0x288c219826d04e6)) (q (w 0x17602e860f01f2 0x60207cc15302f1 0x7407c829f1312 0x18e03181cb039a) (w 0x3e214fc3431265 0xdc60e6833b803a 0x1d6a031ca4900c5 0x7c40f984390876))) (q (q (w 0x1014327876311d2 0x199c31185a307ce 0x141c27686e308c6 0x194c09481ff09e6) (w 0x9cc13a85dd08de 0x174238860f04da 0x13fc528865a89ff 0x4a40ff84f10992)) (q (w 0x11bc23886530c1e 0x177403185f700ba 0x198c136827304ea 0x18e36c81d280bb) (w 0x17413a866303ca 0x10741a189a080bb 0x16543a544ff825e 0x24242bc84068b2b)))) (q (q (q (w 0x18de3b984448b83 0x574275808d037d 0x1bf43258a4302d2 0x1ecc09885dd10ae) (w 0x188c2d1829303fe 0x162427286b30ca6 0x199c0fb84790856 0x9d4139826d147a)) (q (w 0x1772325c05d0cbe 0x9d413681e50f66 0x195e02e865f04e6 0x195c32586370bed) (w 0x194c0fb8a3d08f2 0xa1c327463780ba 0xa8415184610cce 0x194c31185a30526))) (q (q (w 0x197c21586370db6 0x1acc0fc428780ba 0x192e21586378b12 0x27b232bc05d0cbe) (w 0x7fc0e286c5024a 0x10942c486b309ca 0x7942fb85dd02c6 0x188c2d1829303c6)) (q (w 0x9b402e865f082a 0x712136c27504e6 0x394071427593d6 0x12a426181330bef) (w 0x7c42d1829300c2 0x622099c27303e6 0xd540ff813300da 0x199c13681d5050e))))) (q (q (q (q (w 0x162426786b3147a 0x199c02e865f0eca 0x30c0884133947a 0xa4e06189b4850f) (w 0x28f4333826d0266 0x193a099c6630cae 0x38c50d865311b6 0x7541398061053a)) (q (w 0x10942be817b03be 0xa8450c8667082a 0x4cc30786630546 0x80202ec05d0cbe) (w 0x1b4c07c40618282 0x2712099c1cb003a 0x4a4361426d8476 0xa76237843284e7))) (q (q (w 0x11c4150c1df0885 0xc8c19885dc8547 0xccc2d244c38666 0xd7c13e83628b47) (w 0x17a4199869a84fb 0x8ac16b460f8ce2 0x216a327c2e70c47 0x106c33d4653874e)) (q (w 0xf3c4254657883a 0x1074309440b8816 0x197e38f88188cb7 0x215a331c1e50df9) (w 0x84c16b466780ce 0x1fe413c4387870e 0xaec4e0471f80ba 0x19602e80648ee7)))) (q (q (q (w 0x9e2363c05d0d8d 0x1743b4427980ba 0x1e7e02e896a8ed3 0xd8202ec05d1439) (w 0x48c1ae43618616 0xd7615585830a0a 0x19ca3fcc21313f5 0x1a02418c67508c6)) (q (w 0x184a42dc699083e 0x11a43444885883e 0x1e9434f48ed88c6 0x4bc3ea47a591da) (w 0x11ac34547d58062 0x22ba484c9ef08ea 0xcbc2f6496b864a 0xcbc2ef49958d16))) (q (q (w 0x259c22d49ab8cd6 0x1c7e1ea871e92cf 0x27ae34889430ce5 0xb5a4f6c2bb0d99) (w 0x106433f422d845a 0x2644bb81fe93df 0x138424789409413 0x286e0b189de9433)) (q (w 0x110250ec2bb0bb9 0x289e1988a2387ae 0x1d9a514c22d0009 0x202c13c4a2d8616) (w 0xcac5114a3d87aa 0xcc419189c09447 0x292619284449487 0x9e2528c1e503a9)))))) (q (q (q (q (q (w 0xaec529c3d507ae 0x295e1ea839494ab 0x2966192833513a5 0x87a4b3c46712cd) (w 0x10742e2486790ce 0x195e32b885a94b7 0x182c42dc9e10c2d 0x187a52ec99f133a)) (q (w 0x107433f465b8cb6 0x21be437869c94bf 0x103620687f50379 0xaf2530c03501b5) (w 0xc2c3a44a6381c2 0x246c48f835a94cb 0x299e0528004923f 0x116a206c1630819))) (q (q (w 0xccc4ad43a18742 0x29a609f806492b7 0x192535ca5f0d3d 0x67a536c1490272) (w 0x246a537c3d1008a 0x12ec0de4a7190d6 0x29ce185835e8977 0x24ca53ac04b0205)) (q (w 0x28143034a77813e 0x10743344a05881a 0x1b240e24a798cea 0x6dc05088a28d93) (w 0x1b140e281f900fa 0x255c0b184db09da 0xb6c299817b0d66 0x16bc317865d00fb)))) (q (q (q (w 0x19c453dc67d0686 0x180c343861b0d3a 0x29fe23c86fc94fb 0x19c253ec69b14fa) (w 0x215a540c60314ee 0xd8c3ac84eb055a 0x1b8c35285470d8a 0x13b427784f50136)) (q (w 0x4a40b181ff0e72 0x16bc317865d055b 0x2a0417486430686 0x186c53e8a838bd2) (w 0x1a7433e83430c06 0x79434d4a7d8d0e 0x19f41a18a7d1506 0x180c343861b0d3a))) (q (q (w 0x298e5318a5094fb 0x12542764a838cfe 0x198403e8672950b 0x2a1e1a186310b62) (w 0x2a0e1758a8314c6 0x1e5c544c4950a99 0x26341858449078a 0x194c30b816b042e)) (q (w 0x18441a1860b0556 0xbcc54186130c3a 0x17fa3cbc2eb13ea 0x17cc3298a8393c2) (w 0xbcc3cb8a8b8bf2 0x1a223cbc2eb13ea 0x1e5e175879714c6 0x191c32989e10d25))))) (q (q (q (q (w 0x194c3494a8d8cea 0x2a46546868a951f 0xbac4fa82f30f2e 0x794543867e8f2f) (w 0x2a4c0f286889527 0x194c42d4a919522 0x216e30a86110c16 0x216c5488a8b0bf9)) (q (w 0xbac4fa82f30f2e 0x216e1a18a768f2f 0x18ac2f283430559 0x278433c86550b56) (w 0x19e442d85e4855b 0x18ec42d85d89517 0xab617982ad1523 0xd0c2cac1290b29))) (q (q (w 0xab433486390bbe 0xbac4fa82f30ca6 0x5ac10b8740855b 0x1d0432986828e83) (w 0x18f433585e3013e 0xbac4fa82f3055a 0x27c3a08a8e855b 0xab432386750bda)) (q (w 0xab617589f505e6 0xb1429085431301 0x17541a1809f062a 0x184c30a86110c16) (w 0xbac17982ad0c3e 0xc544d042ad8f2e 0xd0c547c1291343 0x181c2fd85f90ba6)))) (q (q (q (w 0x1e5c15685fd0bde 0x1a42156ca7d05d6 0x194c06986e513c2 0x1e5e17989f505d6) (w 0x151453ec5070abd 0xaac549c1290e96 0x19a433685df0686 0x27d417586530f2e)) (q (w 0x78c322479785e6 0xd0c4998081039a 0x1e5c31d86390bb2 0x1e823cbc2eb05e6) (w 0x4a418a82170dea 0x191c33a85ed0d26 0x27d417586530f2e 0x78c34446f585e6))) (q (q (w 0x2a560698797839a 0x263237ac9a70dea 0xd0c18a82170556 0x184430585d50c2e) (w 0x1bd430f86130c2a 0xbac4fa82f30ca6 0x2ac00246f5934e 0x2a6606981cc952f)) (q (w 0xab217ac2bf05e9 0x78c34d4a9b934e 0x2a7633880af039a 0x2a7e15686f505ea) (w 0x1c4438d83431341 0x2a6c2f48129153e 0x1bd4343861b0d3a 0x85c28f42ad855a))))))))) (q (q (q (q (q (q (q (q (w 0xddc1bc88368a3f 0xdde1c2851f0f1e 0xdda026c04d0205 0x85c39386b102d6) (w 0x147e21082f486ef 0x168c24e46f5855a 0xfc14480110206 0x74c0c68a210332)) (q (w 0x47409880811106 0x13dc0e28411022e 0x39446681630d8a 0x1394359857d0dc6) (w 0x46213858909b2 0x29fc2fc45a3855a 0x1bd415684210b46 0x1bd62678a408b47))) (q (q (w 0x28dc30348378b12 0x79415685a31343 0x5ec46d867e8b47 0x1a7c53fc4270afa) (w 0x168e15685a31537 0x174a54fc4790889 0xac0514aa18f66 0x4a42ec85d70b36)) (q (w 0x7fc0e281b70372 0x6f2015c1630d8a 0x1acc015427584ea 0x109c2c484cf09ca) (w 0x168c15680c30a3e 0xae2d182ad1542 0x169a28fc3431159 0x28322d1c02505ba)))) (q (q (q (w 0x283632684a702c6 0x283211fc297047d 0x8fc4d78a0d8c4e 0x168c122811d0262) (w 0x13941cb84f7119a 0x1624359857d02f6 0x23e2550c2ad084e 0x79400848f983e6)) (q (w 0x60a550c2ad1542 0x28423e84970066 0x1b140e281b70372 0x914061813102c6) (w 0x13dc33a86330b66 0x139401582e91542 0xab42138589099e 0x17820c1c2ad1536))) (q (q (w 0x15f40bd89790a3e 0x1ecc2ef451f884e 0x19d228fc51f1543 0x60c28f85ed12f2) (w 0xae01582e9055a 0x60e2be817b1159 0x17ec28fc343084e 0xae156802b0c0e)) (q (w 0x162435981f303f1 0x58c0cc4aa3884e 0x1a240f281d3031a 0x30c55184c100d6) (w 0x233426c85a90ca2 0x39421385890d66 0x291a035c5fd09ee 0x139403585e3013e))))) (q (q (q (q (w 0x1a2c2fe84270b12 0x58c1e2858a80d7 0x79419984490206 0x162426c81170d12) (w 0x162e05487a7084e 0x2a8e0dc80890ef1 0x129a552c15d04e9 0x13dc553c119024a)) (q (w 0x178c5518aa51553 0x1ac33588cd0b16 0x109c2c486b309ca 0x1a2c32886290b52) (w 0xab4015806b8bfa 0x145618a85148057 0x184a2c5c4950af9 0x15f40bd8aab91b6))) (q (q (w 0x185430f8aad884e 0xae156802b155f 0x19fa093c1271361 0x269c01549b18686) (w 0x78c54b81cc9563 0x2ad606986e49567 0xac55a87b30bd5 0x7fa558c2ad1562)) (q (w 0x2ae62f68ab78252 0x1a043b585890d66 0x2ac454a802a9577 0x2aae555861e8057) (w 0x15f40bd802b0c2a 0x2ac606986e88057 0xae156802b0845 0x179207ec32501f9)))) (q (q (q (w 0x176c2ef85d906ee 0xab62e985d70b36 0x28414488830939 0x7140cc81310822) (w 0x58c0ff86c51442 0x79400885f88513 0x176e31b84268023 0x18de19981e5153d)) (q (w 0x2adc2f048838842 0x2afe3d985e0957b 0x1302560c23b0bb1 0x7cc0c58ac380da) (w 0x7e40b181ff119a 0x2a944668aa8958b 0xa22554c5e31546 0x7cc0f881d3031a))) (q (q (w 0x3940f280110bb6 0x1394359857d0dc6 0x168c3b2858909b2 0x1d942be817b1106) (w 0x60e0c1842a8513 0xa242fd8ac78686 0x147c55f42899342 0xa2455d82890a3f)) (q (w 0x30c0728ac48513 0x133c35985a90ca2 0x139455487650b12 0x16a43b285890d66) (w 0x1aa4d0c6510c52 0x189a035caaf0512 0x25fa144c20f135e 0x25fe33f86450476)))))) (q (q (q (q (q (w 0x1ac344806b1535 0x27460d589d080d7 0x1d643624a9b83a6 0x2aa627786e30d4a) (w 0x13b2557c1e51535 0xb6a554c1f91552 0x2aba55fc3430a56 0xbac3344ac98056)) (q (w 0xd0c3884acb8cfa 0x163c2a0835f05ea 0x17a40948315013e 0x163c2778abc85eb) (w 0x1784388c315013e 0x29dc41a85e6957b 0xbcc5488abd0686 0xbac2ef42f585ea))) (q (q (w 0x25740ff4abd8bd2 0x257611d83430252 0x1c6c34a86430cfa 0x19bc4ae8638959b) (w 0x2af456682eb1596 0xac56482f50e36 0x156c1ce42f580d6 0x27c395858f0826)) (q (w 0x8ec55785ed062a 0x1a0432386750d32 0xbd434e82f305d6 0x2a1a17ac06b0056) (w 0x612395c67f057e 0x58c16f86a98d52 0x1a5433e823b0686 0x19ca4aec71b0c86)))) (q (q (q (w 0x1cae395895d05d6 0x8ec0b186a905b9 0x1a044aec6470d53 0x1cac34e869905e6) (w 0xbd6035802b05ea 0x181c30082f31365 0x1ac01582f50c06 0x18f4354867685eb)) (q (w 0x17f4343868505e6 0xbd6035802b05ea 0xbcc395c9f90c25 0x1ac17a8a878c36) (w 0xbd655a806b8056 0x2b1c34d4abd8cfe 0x19fa17ac2f5157a 0x2adc2f54abd956a))) (q (q (w 0xc5424689ae958f 0x19142f5823b0252 0x2af41a189a70d2e 0x19ca246c2f3156a) (w 0x123454c89af83c6 0x1ac01582f505d6 0xbd454a806a85eb 0x1236487838485eb)) (q (w 0x185254ac375042e 0xbd454382f5155a 0x249c55c402b8056 0xac55a869e85eb) (w 0x25dc0fc402b80d6 0x10e421d893c80d7 0x4d609a8a68927b 0x1c0c49483ed11d1))))) (q (q (q (q (w 0x260c093827d03e2 0x1acc29f81fb11f2 0x4a41a1853302f6 0x1b3c1a1823b05be) (w 0x25fa093c3430476 0x249c34d42df82f6 0x1b3e2a3858687db 0x23e62ff8a8b0cd9)) (q (w 0x21da4bfc8351521 0x45c0ff47fd8ffa 0x6e401189c89307 0x1b140c581c5036e) (w 0x4a427b49c982c6 0x1a3c3ab870494d3 0xc2c16b82130456 0x1974093835f0c86))) (q (q (w 0x4a41a185af0c5e 0xa0e141893e824f 0x49e33e81270ce1 0x1c16301808110b1) (w 0x260c06d8027125d 0x1d942c484cf0d66 0x177a4c1c02b14f6 0x6ec4c186710022)) (q (w 0x19f41a18a808023 0x460dd801114d2 0x20042c5c3430b15 0x1b9430186e50bf6) (w 0x29fc34d40118022 0x291a008c0111307 0x1d942c484e50102 0x29ec46d85fa94f7)))) (q (q (q (w 0x443b2857d02f6 0x29ec493851e94f7 0x197403e860294f7 0x19c41a185af0c5e) (w 0x249c49985e880fb 0x19f4338834300fa 0x260c008808114f6 0x4431b851e8023)) (q (w 0x30c4e485fa80fb 0x162426784e5057e 0x15f40bd828901ca 0x15f40bd88db1002) (w 0x1acc56342899002 0xa2446dc8010b12 0xa244d388da8513 0x49a03ec01100fa))) (q (q (w 0x13bc27a87270a8e 0x18dc2f4812903fe 0x1f400882bf0dca 0x49e03e869b0056) (w 0x1c12144c12910b1 0x2a403e85e90252 0x460088127015e 0x4403ecaad0c35)) (q (w 0x233455381fe8023 0x2a940dc8972824f 0x2b1446dc1270e0b 0x162435984e5099e) (w 0x18a432880c31002 0x1e5c2fe49338b52 0x78c54f47979266 0x19dc3d6830b0d12))))))) (q (q (q (q (q (q (w 0x24cc2fe80af0cd6 0x185434387970102 0x4c450640118022 0x7e40ff81f303e2) (w 0x19fc2d386370cd2 0x17ec2c484e50d66 0x1e5e213858b0bc2 0x16b4316865911b5)) (q (w 0x236a499c4e50d66 0x1acc32485a50c4a 0x189c46d497389ca 0x1ae24c1c64d0b4e) (w 0x1dac2fd46b98252 0x1e5e53487969393 0x2adc2c589a70bc1 0x19fa2c5c5890d66))) (q (q (w 0x1e5c372858b0ed6 0x1e5c053851e8b17 0x13ac362451f8b16 0x2afc09886a510ae) (w 0x18bc32e81f903fe 0x1c542867d0b5e 0x1a544ea867d0686 0x162e28f86030022)) (q (w 0x1cde0b1873703f1 0x1e5e35984e511b5 0x75c506c3090579 0x2acc0f181cb02aa) (w 0xfb454785e883af 0xfb633e83430ce2 0xb5c38081970eed 0x5fc0be8005003e)))) (q (q (q (w 0x7340f181cf134e 0x1a542c583ed015e 0x1f4008802b0a3e 0x1f615d82788023) (w 0x185434389a10bf9 0x75c34441978022 0xfb4373868887db 0x1782008c011032e)) (q (w 0x65e27286b31306 0x26cc29883ad0bfd 0x1c4433443ed8bf6 0x14c42f2451f8bc2) (w 0xd0c53b897f075a 0xac413f893c8b17 0xffc202876311d2 0xf9c4b985790b2e))) (q (q (w 0x169431286490bbe 0x2abc1f6851f0b16 0x2abc2f343ed886a 0x19bc33d834314ee) (w 0x1e4a1f6c3ed0c02 0x18ec0cb85e10a4e 0x47444b451f8cd2 0xd8c438830d12ca)) (q (w 0x15bc4c6825511c2 0xaac44685030a82 0x2a4410b8a77055a 0x1d2a12ac34311f2) (w 0x4a44b982ad8a96 0xd0c12a86390bbe 0x256453188f90a3e 0x235a12ac4350756))))) (q (q (q (q (w 0xe5c12a85f91506 0x441f6843512b2 0xac00887d90056 0x2a6c0f285e084ab) (w 0x15e435981ff0252 0x19ec31d83e71236 0x256c1c5844887db 0x20d42ec438b8666)) (q (w 0x7941c5451f8bce 0x4a449982ac8717 0xab61a188350bce 0x1c1420282b110ad) (w 0x1b8c35285070ec6 0x7fc27684ef09e6 0x18841f3858b8252 0x19042d086350bb2))) (q (q (w 0xec41f6838b055a 0xf9c42042ad8dee 0xfb633d86790717 0x16ac315858b0bc9) (w 0x20522c5c3e70caa 0x162c0b581850fc2 0x199c3ac458b87ce 0x25d438281bd029e)) (q (w 0x20401386a501b6 0x1ce43d4859709de 0x179c094893303fe 0x16b431686591416) (w 0x6f22c5c3430b16 0x13bc37186a50eb2 0x162a2d5c1fb09da 0xab41d683ed155e)))) (q (q (q (w 0xf9c2b042ad8dee 0xfb42b6891887db 0x26cc1d685ff07ce 0xab615686f70c02) (w 0x15864ad821307bd 0x209413a88570b55 0xbc1f583cd0d4a 0x21d4202840709de)) (q (w 0x155c2bc81ff0f52 0x15842f081970252 0x19e431d816b0556 0x65e32685a70c4e) (w 0xaec14789db04f1 0x794199895b0892 0x18fc2ca85e4851f 0x250424a84c48ac3))) (q (q (w 0x65c1a185610686 0xa3c4ac86f70756 0xac156802b0022 0x174a0cbc01104aa) (w 0x25642ff828f1526 0xe5c37b88d70556 0xab40cb85fb0686 0x65e015801104aa)) (q (w 0x1e42156c2a50ff1 0x11da1f6c3ed0a9a 0x4412a86bf032e 0x14c41d68616832f) (w 0x10d430c861313f2 0x25641d58a5c84ab 0xac21a843304aa 0x186212ac1970022)))))) (q (q (q (q (q (w 0x1cac1d6861707da 0xac00884350bde 0x3a43a54495832e 0x13642a3819f1302) (w 0xf3c20385790aee 0x15862ea816b0556 0x15822c5c2bb10c9 0x256430b8343051e)) (q (w 0x184c21a83ab0c16 0x440158255092a 0x65c30e81970bde 0x95637381d6832f) (w 0xac2198477032e 0x1aa434241978022 0x298c2f144958c7a 0x17f43358741013e))) (q (q (w 0x134c51045618c7a 0x25043bb84c7031a 0x1a0c2b0828f079e 0xac33b849512b2) (w 0x12560cb85fd0022 0xeb4342838b0d05 0x10d42fe84950756 0x9540cb80110056)) (q (w 0x4601580110fb2 0x15f20cbc9b30c01 0x140224ac42312be 0x103c43b45619176) (w 0x165635e86e30736 0x1a72251c4a30b09 0x188600885ab946e 0x91c152825b0c8d)))) (q (q (q (w 0x45c16e83650472 0x1a7a315c21301b6 0x1acc310860705ea 0x1a2c30f84270b12) (w 0x71217ac0110d3a 0x14fc3d0463b82de 0x199e11d82dd02f6 0x1a4c4b683c70eb5)) (q (w 0x97c29183ad0d6a 0xd9431582a50582 0x36c08b86330b66 0xd1616d833f068a) (w 0xeb41e3c9410d25 0x1ac4160821304ba 0xd142a58541099e 0xab41b243458d02))) (q (q (w 0x5ec358853f0582 0x68432383450a56 0x45c09f80650cce 0x4fe34080db12ea) (w 0x149c156c4e5148d 0x4fe09f8081058a 0x1e421a2c95d0d31 0x45c315c1ff0d82)) (q (w 0x220424c80328d83 0x133c39388cb0fae 0xd6416d85330a56 0x36c04087390262) (w 0xeb4349816b0d82 0xc3421a8345048a 0x30c3408243027e 0x1a6434586650c66))))) (q (q (q (q (w 0x163c27781fe827f 0xc541a2c09f0252 0xac09f85ed06b3 0x181c30f82f50d16) (w 0x269c09fc0110cea 0x84c1ba848c8e03 0x191c1d689fb0d26 0x56403c86810cce)) (q (w 0x10d434c81cf01b6 0x4a417a802b0866 0x1a2c2f683150c3e 0x199c34c448d8022) (w 0x1a042f683150252 0x19d4345861f0e02 0x214416246678022 0xeb43498375079e))) (q (q (w 0x123404086670c8e 0x17b418a84350d32 0xbd4345813f0e02 0x4fe00886750056) (w 0xbd434582411519 0x4fc246c8790022 0x1dea09fc02b05ea 0x1a64323823b0ac2)) (q (w 0x199e39387908ac3 0xeb434987d7098e 0x9c3458561086a 0x4401582f50d32) (w 0x4fc00886070d02 0x4fc0eb87d8827f 0xbd4246802b05ea 0x6e4051413f8056)))) (q (q (q (w 0x14b44e242f5836e 0x8ec4ad821305ba 0x14b63e4894c891b 0x1afc345848d08ed) (w 0x158609f802b0022 0x191c1d686c10d25 0x1bdc30380db0ac2 0x2a401580110c3e)) (q (w 0x123434c4561827e 0x1a2c35f84770c8e 0x1884015813f0d02 0x256a360c0110c0e) (w 0x158436087d904ae 0x4fc37b802b0d02 0x4434c86070c42 0x1a8c1dc894c8ac3))) (q (q (w 0x246c203893b0e96 0x141428385470f92 0x7fc27884f309ea 0x1a0411d81290556) (w 0x1a6431985b30c8e 0x4430f85ed0d16 0x6dc1e6893e8d83 0x1c9c0de8761070a)) (q (w 0x13bc00580890d4a 0x5ac0ff87a90e72 0x9141d6869306ea 0x15842f681290d82) (w 0x187c15f85b30d32 0x188409f86f70d16 0x1f621e6c0110c0e 0x1a8c288428f851e)))))))) (q (q (q (q (q (q (q (w 0x151c38288750d42 0x13bc27a86a50e4e 0xa3c2f6812903fe 0x2564349868102d6) (w 0xac3038621079a 0x1a2c33286330b66 0xa3e008813f0c3e 0xf3634589a71575)) (q (w 0xf3434e86e70fb1 0x4430f802b051e 0xe342214011827e 0x1c603884c08057) (w 0x25b207ec0e101f9 0x11141e2830b121e 0x47451f413f8886 0x14440c78a4e851f))) (q (q (w 0xf94269818f89a2 0x2840db84eb07d6 0x1cdc40d8a2b09de 0xeac3cc43cd83f2) (w 0x158615287f289a3 0x188610b89cb049d 0x1d4a2cac3e70b29 0xd0c4c046c1875a)) (q (w 0xf3c3a788168e03 0x3f60f280fc8e0b 0x102614d82990811 0x1fb237cc6f90dd9) (w 0x147c2f04711879e 0x1d060ba81c88a3f 0x1d3e4c480050156 0xb123adc1590711)))) (q (q (q (w 0x11542dd47638a4e 0x13da22ac20d0c4a 0xd041e6477b825e 0x16ec2df81bd0eb2) (w 0x1a9427686e30b32 0xf360b181f909de 0x1f262da885b0b89 0x12721e6c0110799)) (q (w 0x138426b8199149e 0x7cc42b84eb0d8a 0x22a23f0c16303e2 0x66c52781bd0792) (w 0x13bc17e84d30d4a 0x58c3f0895709da 0x9e453a80648fe7 0x6540c8811700ba))) (q (q (w 0x28405e800510b2 0x16fc0dd87f3000e 0x74c0c685990b76 0x3843aa80e501ba) (w 0x263c144405d83aa 0x1f2202ec05d0b6a 0x441e6805d03ca 0x2f61a3893680bb)) (q (w 0xd1e27884b50f29 0xf36097809903f6 0x17404c834712c5 0x3fe19280fe80bb) (w 0x20643ac871d0b21 0x13bc37186a50d62 0x39404c81f909da 0x1a940b18528868f))))) (q (q (q (q (w 0x21242c8c1fb09de 0x4402e85c7068e 0x11245298682868f 0x163c294830b02de) (w 0x206238ec0990d4a 0xc2c16247599026 0x1b644ed84490f93 0x215c3ac84e30922)) (q (w 0x1c7427781ff0256 0x2642d486290ca2 0x16a60ea80e103a6 0x121425e804101d9) (w 0x5840b681b909de 0x21244fb865f03fe 0x7cc04c85a90bc6 0xd1c0ea80dd03e2))) (q (q (w 0x106008805d0b8e 0x21240b184dd0389 0x1042e3809903ca 0x63a020c01100ba) (w 0x2aa44a481b70682 0x28ac1f283eb1036 0x192431285a502c6 0x258c27786a509a6)) (q (w 0x4402085c30cd6 0x1c640c988ae80bb 0x12742248067066a 0x293c0cc8095078a) (w 0x16940b188591442 0x134c072812f0c92 0x634335896309de 0x1d540ea81d301c2)))) (q (q (q (w 0x170c02e81f303e2 0x216202ec0410022 0x170c0488095825e 0x4402e85df0cd6) (w 0x58c4fb405d8082 0x7940c7c5df01db 0x10400885c300ba 0x17600885ce8083)) (q (w 0x26433f83431089 0x104344804100ba 0xd0601480ce80bb 0x9e21a3c0990e6d) (w 0x17433943e593ba 0x277443240418082 0x2f4229405d87ae 0x268c16240bd88a2))) (q (q (w 0xf14009819e890b 0x9ac0f284490942 0x183409680bd0872 0x135c1c9859f0c12) (w 0xc4c185887309c2 0x124416283150baa 0x14a427184db0dc6 0x185400885b90132)) (q (w 0x4e0b180410c22 0x14a205ec3d70891 0x18442dc80990fba 0x1122135c0410022) (w 0x1fa02ec86d00ba 0x22fc28884830212 0x229c209821d06fe 0x185c1c1886310ea)))))) (q (q (q (q (q (w 0x794224805d078a 0x12442cf86090c1a 0x26430a8393025a 0xc2c00980110b72) (w 0xc542ea830d0626 0x1ad424784e304d6 0x185429484e10a0e 0x4402085b90c22)) (q (w 0x4e020861d02c6 0x1060f181330dc9 0x44009805d8b6e 0x42604080c880ff) (w 0x26d2099c9db00c5 0xa7c2fd426b8022 0x9ac0f285d30126 0x1fe03f80130bfa))) (q (q (w 0x74a135c0930191 0x2424e429f831a 0xc362c784ee8013 0x7f2189c0e50171) (w 0x1c2c03f437f9386 0x32a03fc07f03c6 0x2f2241c2dd1086 0x7b438540bd866a)) (q (w 0x12860f188f6893b 0x12f60f080c70399 0x258a04bc0970681 0x262440e43418d66) (w 0x4bc4d8835e89af 0x24c18a879511d6 0x442e784bd0bd6 0xafc009807f0c0a)))) (q (q (q (w 0x17aa26ec44b03ee 0x20742f445a9897a 0x194640e85ea8c53 0xafc26e807f0d11) (w 0x72a03fc44b03ee 0x4ac25244dd82b2 0x1c6602085ce8cbf 0x27ea05cc4bd0171)) (q (w 0x7e0bc83b1003e 0x279238ec3751095 0x1fce0b387dd879e 0xb743fcc901073d) (w 0x1fcc34848138476 0x204c32288e31037 0x140be869707ce 0x21060f180ab0cfe))) (q (q (w 0xda4363817f003d 0x2ac0ba801901b6 0x1e1421a8153000a 0x5540e9401f85e2) (w 0xf9c4094369952e 0xabc1bd8702908b 0x10141ff839904fe 0x214611d83e7119e)) (q (w 0xa7417688450b79 0x1b92422c07f0b8a 0x1b760be86f10dba 0x211642285cb0b9e) (w 0x83e10782110731 0x25841a5855d10a1 0x78c22142118476 0x20b440488008697))))) (q (q (q (q (w 0x20264eb81ce8abb 0xa74416c9590d2d 0x11bc3c2485b85e2 0x21e6178895890eb) (w 0xb02446c3b10869 0x6406d40eb81d6 0x5fc0be86c702f2 0x8de14682369153)) (q (w 0x223644682f10b9d 0x210603f88410b9d 0x2ac42089890009 0x1fc122888d0b9e) (w 0x206e40d86969083 0x210440d88e30c89 0x1b4c40d484180fe 0x1a4240dc841039e))) (q (q (w 0x206c302869707da 0x21063fa81c487db 0x7e40ff81f30981 0x1aa433f44c1919a) (w 0xbc421a83ad0c8a 0x1fc2e786050d2e 0x19fa1f6c3ed1036 0x1914018885310aa)) (q (w 0x1fc3f9869111c6 0x1ed21f6c69707da 0x14a2354c02d0062 0x13944648819114a) (w 0x206e00b84ea8f6b 0x22a242ac3190589 0x202443c870b038e 0x227c41d41c785e2)))) (q (q (q (w 0x20ee50986529013 0x1ed23cdc79b1045 0x71c30247b58d66 0x17aa0e3c07f07da) (w 0x13c406d88db014a 0x131c26480350d4a 0x2504363800500ca 0x5fc0be8691017e)) (q (w 0x198431885b110f2 0x71c03f803585e2 0x1e720e3c3ed0b9e 0x21f425e86451052) (w 0x13240c4479d8c0a 0x21e60b381849053 0x1fa43ec4f10992 0x1e760e383ed0f3a))) (q (q (w 0x22360b58a190a51 0xd2442a48a58d22 0x14cc29382d90502 0x1b54244853d0cfe) (w 0x7c404c83551192 0x22944c5823903e6 0x18c43da807f0896 0x215a29ec5b10cc2)) (q (w 0x1a9425a87591142 0x16c429e84ef09e2 0xfb404c86610c62 0x22e21f6c79d038e) (w 0xfb41a3453d8236 0xe7a0e3c1c70f3a 0x21142db4347939e 0x1fc0e3846f0f0a))))))) (q (q (q (q (q (q (w 0x1d66197874887db 0x78c015479d8ba6 0xbc3eb48458de2 0x1acc26787970982) (w 0x1e5c3ac85b4805f 0x172440188170aae 0x16642dd85bf0b7a 0x2156237878508de)) (q (w 0xc2c4c787970ec5 0xafc52284410b6a 0x1d8e2df85bb0b32 0xc7c3cb87490b69) (w 0xf541ff82790af2 0xf9c3b183c507ae 0x16fc2dd859908de 0x20ee41d870e8ec7))) (q (q (w 0x11bc41d87630b95 0x1e1415f844b00fe 0x71c23783ed10aa 0x1b741d843ed80fe) (w 0x1e7236ec46f0862 0x1b743b1c46f11ca 0x1e761f681c700fe 0x17cc03f86dd038d)) (q (w 0x211421846dd8f3a 0x1d8c2f9479d88de 0x1fc0e386dd0f3a 0x24341f646dd87da) (w 0x26442c47638dba 0x176409083ed0dba 0x71c1f6846f0eb2 0x10ba1f6c76300fe)))) (q (q (q (w 0x78c2ff87f311ae 0x1d8e4ed83da8dbb 0x11bc36e844313e2 0x11bc3c285c88dbb) (w 0x13842478a408f3b 0x58c04f88409077 0x21043f985e69083 0x11bc3ac86dd0f3a)) (q (w 0xfb417687b9048a 0x21ec0e3807f08de 0x71c03f846f07da 0xbb412286dc8f3b) (w 0x1b760e3807f07da 0x58c3f989f70bc9 0x210603f846f0eb2 0x210450589f70bcd))) (q (q (w 0x1fc23787590376 0x11bc1f682ed0f72 0x1fc0e386dd0f3a 0x71c23783ed10f6) (w 0x14f40ff41c780fe 0x46c32f43ed89d6 0x1b7617687b88cbf 0x1c0c43b83490cfd)) (q (w 0x46409288cd1252 0x269c2f581ff0792 0x141c20283ff04fe 0x16242c286e30d66) (w 0x181440083e70afa 0x18c4330869b0b9e 0x6221a4c1c70b62 0x15741f781f30d52))))) (q (q (q (q (w 0x1624267857d0dc6 0x141c1ff840504fe 0xfbe1f388010b0a 0x1af41f7840f0735) (w 0x1a6c40083e70afa 0xd541a485b10cc2 0x2b0a1a4c1c700fe 0x7fc0c483ef8046)) (q (w 0x1134125823e8abb 0x62445682dd00da 0x7c40f981ff0cfe 0x1acc2be817b0b62) (w 0x16142838589099e 0x1b60e3869b084a 0x92e1e7840f1095 0x1acc1a4806d03f1))) (q (q (w 0x71c34d84250b12 0xd26049878080db 0x21a354c1670e65 0x222c0c2865f02be) (w 0x92c228845307d6 0x15f4371807f06aa 0x15fc39386b1099e 0x7f4095811b0242)) (q (w 0x21e21285890d66 0x19842d883551589 0x1e5c26786b30f6a 0x7e42d886610c62) (w 0x10942c486b300fe 0x222a0afc1c70d36 0x92e228845307d6 0x10e621c843b090d)))) (q (q (q (w 0x7f2036c15f00d9 0x484135415f8256 0x121e140892888a3 0x1de4294800d07d9) (w 0x124c27286b30196 0x3604c84270b12 0x72a125c8870495 0x23421b4c1cd06d2)) (q (w 0x18bc03f83550422 0x14cc0e3865d0b5e 0x1012108c5790ac6 0x1134108823f048e) (w 0xb7416d8281058e 0x145c2bc85330a4e 0x16bc0f981f100ae 0x27c33e81c70cba))) (q (q (w 0x7fc092862f0f2e 0x16bc32e82550c06 0x7fc0928487038e 0x149c04f81f303e2) (w 0x954301862f0f2e 0x71c2d7865d0b9a 0x13bc3528a468423 0x954301809f0422)) (q (w 0x274a108c1c70b9a 0x64c5338005009a 0x2843f0404d8322 0x130427786a5126a) (w 0x134032806710ae 0x37c07081d3031a 0xcbc528814303ca 0x1fc1aa82110bd2)))))) (q (q (q (q (q (w 0x180c32e85af0c5e 0x1360e385cd04aa 0x1b2108c12503fd 0xf241ff404d809a) (w 0xa0418889370e06 0x924019423f8f5a 0x39c1ec82dd0312 0x17c42fd823f013a)) (q (w 0x15f40bd85f50b3a 0x15fc3588589099e 0x126c21285850a0e 0x10942c486b303fe) (w 0x7cc0f8885704aa 0x17412a85f50b3a 0x10942c486b30422 0xaca02ec04d00da))) (q (q (w 0x2761ff840504fe 0x15c28b83e710a2 0x162404f82ac80af 0x176026805d084a) (w 0x23604681b9037d 0x7c41aa88950ab9 0x161428386b303e6 0x1742128589099e)) (q (w 0x1122026c04d00fe 0x176c2e6405d909e 0x27c39b4189838e 0x13c436d84250c06) (w 0x1b412a81c703f2 0x17120c4c04d0312 0xfac0388107115a 0x11241e283ff080e)))) (q (q (q (w 0x141c0fe85bf0b32 0x16242c2817b0d66 0xcbc0f284250afa 0x1fc1aa85cd0b6a) (w 0x13245204071838e 0x180c0fc810789e2 0x1c42ed85e9124e 0x624036804d038e)) (q (w 0x1c62328a22809b 0x25e20c4c40d0849 0x107c4b041bf881a 0x3fe0f280fe8423) (w 0x26fa11fc41f0959 0x1034551427f883e 0x26034800887b3 0x204a034c41b0b29))) (q (q (w 0x10343ed43ed883e 0x126e20c8a24890f 0x22256c9631261 0x3f402e40098046) (w 0xf140ce405d8bfe 0x67652d804c81fb 0x1320ebc2bf03ad 0x28140ce81d714be)) (q (w 0x1b2026c44b009a 0x21b44e9406d94be 0x67619789dd017a 0x1320ebc3cf0335) (w 0xa1e03689a5050e 0x2692260c1670f35 0x92a28bc2bf141a 0x124c03f83550872))))) (q (q (q (q (w 0x1b8c204857f0d62 0x1624359815f0afa 0x22240268415084e 0x1ac42c4849310c2) (w 0x105402684270afe 0x92e42c860282bf 0x92c21cca05038d 0xa1c04981210896)) (q (w 0xa4c0264527809a 0x16563bf84268abb 0x24c0908527082a 0x19c4514527809a) (w 0x1940db81b9000e 0x27440d587f713aa 0x18bc2d786030eae 0x1d540e9819d0cba))) (q (q (w 0x180c2f4809903ca 0xa1c026807f038e 0x112c502852700da 0x180c04c8737050e) (w 0x28140e3804d050e 0x1572033c2870896 0x1b429385d303ca 0x2254006419d850e)) (q (w 0x1ac422a85850a0e 0x218406182bf0afe 0x109c2c484930132 0x19c20a819d03e2) (w 0x45c02e400d809a 0x162435981fd010e 0x109c2be86e30812 0x7942ce85f10102)))) (q (q (q (w 0x57c04c85d3065e 0xa1c293804d001a 0x1b4033841500fe 0x96012839c801b) (w 0x73a026c3ef0315 0x1eea02ec0ab02ea 0xb8c14e406783c2 0x2bc00f81ce80db)) (q (w 0x106c00888750ce6 0x11da00fc44b03ee 0xbac37581cf1152 0x19cc34b80af0d7e) (w 0x1c6400f844b03ee 0x1b9c53c401f801a 0x7dc00f88750022 0x2a7438c800d0896))) (w 0xfc00d0e32 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,23576857594766550171230217),(6,8523522113),(8,1144037463540572278),(9,76775054641742657115570229),(15,815221359596019736),(18,1612353544697692167),(21,9445872504553489268901),(23,589390163050259582291155678233701097078790),(25,9740205143287027277828),(26,623997043955511825306418159669),(32,2072757),(38,6003830950744187983588947738722328),(43,33618529664884354698327552955244357874170346995718),(46,125906229338245),(48,869298093987963033),(49,1917116),(50,11678236816),(51,14295670941),(52,227057674805342),(53,544971293200916500),(54,139104932864213),(56,1148557008570163405),(60,1157540016085541020),(62,15705219276),(63,1008876143438897217),(70,169330495365139),(71,1261025489796145157),(74,436884901539815444),(75,1261054627055607813),(78,13578316908204609044496),(81,1703885825068828578298268649308164),(92,954862637006626948),(94,1139536613564973213),(99,103366241001621),(117,12544168813476163264525),(118,35737684910105),(124,15302172804),(126,164942650368012),(127,1139531112986681484),(131,2629685),(132,153941627371545),(136,1269912),(143,1261023840260227089),(147,119695462630055500400795654),(150,1261061223655571473),(153,1941692),(154,95668317429913),(159,77380587354569825201979445),(174,14647012061240331747334),(184,13134536697924534312965),(187,15302295717),(189,3383639),(193,8120942679),(196,25233924149),(199,7822122094978570559513),(203,8486403092796437962804),(212,131403519107230),(216,1573041),(218,16913375460),(223,544988886930464797),(227,1121466134123159617),(235,164933522505764),(259,9445602263833144197264),(261,436899746289295392),(263,1612353545167495235),(264,1540287703718486089),(268,140754468700341),(271,11953868503918762827780),(272,97933912311678348217065497),(273,11953940565911115702276),(275,1062976521022054601),(278,8117540287063193190533),(279,1044961021121560709),(282,71335183677954199131848869),(283,9445872501803569422468),(286,38387305919409498479984711),(287,3800484190580992712724),(288,1638599),(289,1884359),(293,9150395774467924295700),(297,12101528030949210136584),(298,16980025497),(309,1261054627055640601),(310,12101528036447238037572),(313,4464548965584000786461),(314,119997251088368065554128902),(316,15705260236),(318,1585320401457225760),(319,227056064061513),(320,186922681606164),(321,269896318663066720822047588356),(324,436884901539848212),(326,140754468577477),(327,123616244075262640916799494),(329,1540121),(334,139104932864216),(335,1540139),(336,140754468831425),(337,139104932954305),(342,29058572308),(345,12396644407632368042000),(348,114912656949392),(353,1531270607986597908),(356,1531332185201279061),(358,1062977070777966805),(361,1062975420436349077),(367,15238145621949873447009),(378,1703885830812074789711195846787076),(382,15237582615369187237914),(390,176477790969876),(393,954846693886558237),(413,15302172821),(416,238050777505817),(418,3579082728198977789981),(419,531485236082032676),(420,544982286303731737),(421,140754468831413),(424,123160269373598),(425,139652943790238),(428,436895897461628957),(430,29319919527911917472686105),(432,12987503176741796053024),(436,12617949337),(440,125356943515813),(443,8458014897930269637069729058693126),(447,292768062787231764),(451,7221082577807133477003678033133604),(453,69825901404213),(457,3514649),(464,1153061707977646279),(477,130568490019389275818967082),(483,1333205142980247605),(485,23891632229),(486,3579051192006268592153),(492,66524010487827),(495,55531847360580),(498,128656552198301),(502,60480052453449),(504,13503584176538450182190),(507,131407344877742),(508,1144042963783704774),(509,139654017630382),(513,202326179414096),(517,23891730533),(518,974901),(540,9372067484716237496385),(551,14093884496544902397999),(552,1261054629270233113),(554,1531340431739609141),(555,1477220814650114065),(574,14351864145614343290884),(575,14352044320389790793794),(576,119988322805680798748000262),(577,4353823453047620272136),(578,12544939030727940022292),(579,544986138151395357),(580,15089787958356128956422),(581,229253879201812),(582,42041216894582265960621510132289429577),(583,3481897),(584,3514709),(585,3547417),(586,545000432406814790),(589,544983388029952025),(590,16980025501),(592,1139527266105262232),(593,3088713),(594,14462598659850004201478),(595,14610172612439680614406),(596,14794640053176776130566),(597,959370086870974621),(598,911225430489290148896574021657),(599,38084041293688384998473734),(602,3449113),(603,4685909884022617743380),(604,66525352632340),(605,66524010659876),(606,1482909),(607,3547421),(608,486444290798067737),(609,1139539363417989148),(612,3449129),(613,2531625),(615,3547433),(616,136904701452441),(617,3416365),(619,1031427680908845205),(620,3547437),(622,12617949221),(623,2531629),(626,3547445),(628,12953493668),(629,14647012061241271173124),(635,66528372858912),(636,14499618272979467206722),(638,3252549),(639,4685909894469454929945),(642,3449161),(643,3481969),(644,3514697),(646,262472608100405034159400132612),(647,14698422429),(648,14610298737421724516418),(649,19864428549),(650,1531277205324603421),(651,16980025429),(655,8486403079602298429468),(656,3449173),(658,169331569106994),(660,1387155418031357977),(662,446468079638844380657880524287791352627206),(663,9298280537555638394905),(664,572013784303673431),(666,19865051144),(670,119686534126683053747281926),(675,3514721),(676,11879694495),(679,3088741),(680,3449189),(681,2924885),(684,24092983404),(687,24696889424),(688,8560262138227098968133),(690,292763114984906757),(692,2150158272584468679683760567369732),(693,15053110678730052517934),(697,23891599461),(698,19932217424),(701,1157564209166024768),(704,3088753),(705,1477234008990990361),(709,1053959424484835392),(710,23958159368),(711,229254349103124),(712,3136239260594820349977),(713,24698003536),(714,545000428245557268),(721,22952198151),(724,16912916508),(725,1144050653250633781),(736,486432745120366617),(750,1053962173263609884),(763,119857371897885),(775,1117014211676504092),(784,3726656680789660999750),(785,8449599696438547783828),(788,9150400301162933714972),(789,463926291318874144),(795,76776124715046116812914845),(797,169331569106964),(805,8120705086),(807,9187509993982599438484),(808,1135006622772535324),(809,76775977064535082183229638),(811,17047535735),(813,139650862604352),(817,140754468642973),(819,229255087431733),(848,12986944727088997072925),(849,1585320400316006429),(850,3416373),(851,3088693),(852,8121139301),(853,3449141),(854,1153060608667295957),(855,2150158270771006118228631549427716),(856,3416405),(857,3547457),(858,3481957),(859,2629640),(860,207264451928093),(861,207262304419872),(862,3383655),(863,140754200207513),(864,1121526064957006025),(865,544988887400390688),(866,20669964338),(867,123706736386201),(868,187470289600532),(869,4706091016191851477465665041580112),(870,9335169524312118607992),(871,3088737),(872,1139540462392541341),(873,15369412773),(874,175926222757913),(875,12987079838376689066016),(876,1917099),(877,3449209),(878,1153058409308496073),(879,16980025496),(880,16980025369),(881,3383679),(882,16980025492),(883,139102516584601),(884,15369412756),(885,125908377051289),(886,12986944728738130567197),(887,139101174407316),(888,16980025508),(889,16980418741),(890,3547189),(891,136904768659609),(892,11843246596168138367005),(893,140754200355045),(894,1153060607123488925),(895,1044961022195703972),(896,12987079838376689066057),(897,2150158270771006118235229424582662),(898,454916894383218724),(899,1351829),(900,12617949349),(901,1540277),(902,122610177507483),(903,1153058409308528856),(904,202316918300745),(905,9482581286284998475860),(906,1157524068334305332),(907,1157564200911634496),(909,977391630326628436),(910,195720318345317),(911,9335119980317634035900),(912,136904567357641),(913,2629933),(914,139101174407332),(915,3416421),(916,3023205),(917,9371981940517473091648),(918,1044961021927170212),(919,140204713033921),(920,139654017687740),(921,8121139236),(922,140754467790941),(924,292763115253399572),(925,20737630326),(926,1153058409375408281),(927,1148557009912398040),(928,1031427680908771461),(929,1153060607593291933),(930,1153060607123529885),(931,77379554481080115515695264),(932,140754468700317),(933,1585320401457192992),(934,1148557009912299708),(935,125906699329689),(936,1148557009039663292),(937,1062977070777934025),(938,12617769117),(939,1117018063994028069),(940,140754468741277),(941,1603372184301772868),(942,140203706245308),(943,202317388062737),(944,1603340847884836900),(945,130307430383804),(946,25233973369),(947,140754468700353),(948,15503401104),(949,25233924183),(950,206718655995932),(951,1040457422299799716),(952,1153060607593291957),(953,1144042962508415102),(954,66527232286773),(955,14295580828),(957,545000432607961113),(958,2629913),(960,66522601168916),(961,66524010659860),(962,140754200305817),(963,10330613570577740537876),(964,1153058409174204617),(965,10330613570575324618772),(966,32644723786275776908001300),(967,1531279404348022804),(968,195719982784565),(969,102762421346442267177951261),(970,1261061226339966996),(971,1072094460293901431350719913990),(972,136904768561305),(975,106114550341789),(976,1585320401322975264),(977,1445699465750544392),(978,141303955308640),(979,8120705056),(980,35736544083976),(981,207264116547604),(983,139104932921537),(984,544994935452770340),(985,66526963572765),(987,140754200109209),(988,1153058409308422345),(990,117110606307481),(991,1612358492500041798),(992,13208440770560342548553),(993,1955517018993661739016),(994,1153061708246114526),(995,1477234008990973960),(996,186931808477204),(997,8301994210404001357972),(998,139102986403949),(999,1955580069388444925960),(1000,128654538719386),(1001,18858123296),(1002,53331213426713),(1003,162734499340296),(1004,9372081033454781399232),(1006,69825901404196),(1007,1351812),(1009,1481749154899877958),(1010,35666780058374570995400772),(1011,12618104424505784590406),(1012,16040419490),(1013,123153423458400),(1014,202317388062793),(1015,10367534088020512284680),(1016,13873554891424628776996),(1017,8523669605),(1018,2531364),(1020,1544799550756937798),(1021,140754603040999),(1022,519972560624343503778400971288052410482694),(1023,140754603057387),(1024,25233924199),(1025,1026904281481256984),(1026,140754602926299),(1027,1697907642758242329),(1028,1333202394738909413),(1029,140754602959067),(1030,1603340847750209572),(1031,4464643549974147661860),(1032,1612420066157846626),(1034,1612353545167495269),(1035,1603336998385950756),(1036,1387155418031472665),(1037,119988433544700833395154950),(1038,99516675235989),(1039,1157564209166270528),(1040,1351139264255205393),(1041,162732620152857),(1042,2576128492272046993798200480104454),(1043,8117414157133615890445),(1044,3448840),(1045,495452589698654225),(1046,1135044010664722534),(1047,15680777424775630422089),(1048,1157562007659987028),(1049,28523225196),(1050,572013784035156041),(1051,3088437),(1052,1603389776018030628),(1053,2531381),(1054,102767181178379783572267033),(1055,3023201),(1057,2810137),(1058,1153060608466002101),(1059,2629668),(1060,1008892082800304153),(1061,195720318328930),(1062,1053962173263806516),(1063,9335119980317432512564),(1065,3547144),(1067,119688341966159519812812806),(1068,35737684934676),(1069,1121522216397381734),(1070,124830151204862004619362391),(1071,162732620292121),(1072,153933305774087),(1073,454910296172437529),(1074,1053962173263904832),(1075,9924726655810712150020),(1076,1153060607593193629),(1077,17181958255),(1078,1139539913710731452),(1079,139654620708983),(1080,202318663213157),(1081,1531277205727518740),(1082,139104932864153),(1084,2424933),(1085,1153058409174278345),(1086,2629733),(1087,14610312254268725903426),(1088,973128469002902271657532473380),(1089,76776124606953677032497273),(1090,105561103065152),(1092,186922681524244),(1094,55531041890329),(1095,1157564200911495232),(1096,186923151433795),(1097,19864821785),(1099,386269332112014665571836854288),(1100,1139514621720789020),(1101,153933775577095),(1102,1333085283125764117),(1103,2424997),(1107,195720318328867),(1109,66526963572761),(1111,1053962173800874068),(1112,1441205211435089945),(1113,138554170360012),(1114,742845025622721724140300140548),(1115,90679324115091673860669444),(1117,227057070694470),(1118,564532698138107373520033136656),(1120,24696946767),(1121,193520556802127),(1122,125906229436548),(1123,8264956585624875040796),(1124,175926222725137),(1125,1878056575655116805),(1126,175930383802415),(1129,9445746396616224669777),(1130,3394583751266958254100),(1131,9187527986383426224180),(1132,140204444549313),(1133,6491133682619007092025746350383110),(1134,5302198280),(1135,1148554809546907849),(1137,136904567431369),(1138,382846104863219737),(1139,106115020071060),(1142,141304358969440),(1143,17181958319),(1144,1540295950659674185),(1145,3800421132486070968340),(1146,188023401275465),(1149,140204713124056),(1150,3984933615819261747229),(1151,140204713124078),(1153,1261061223924047892),(1154,4353854987591330504724),(1155,140754200305877),(1156,1157562001888378944),(1157,169879445733401),(1158,46734143561753),(1159,196269000269892),(1160,1878047777414856729),(1161,1616857143720992838),(1162,13221798050),(1163,1153058409308397769),(1164,24696963173),(1165,202317522280521),(1166,1153058409174081689),(1167,911230263832047406669888094281),(1168,1603340847884836917),(1169,10330613570576935264281),(1170,15237542090120171896902),(1171,139100368904345),(1173,139100368904340),(1174,1153060608600219836),(1175,19864657928),(1179,314470320990737138909272211462),(1180,136904768659655),(1181,202317052379183),(1183,207996898847158477818741964804),(1184,19865051189),(1185,454910296507981849),(1186,13135468948546837192740),(1187,15385971725539402489892),(1189,2398315440155648008200),(1190,2150175607069896720337866078683142),(1191,140204444418241),(1192,972865490711117833),(1193,1148554808472903833),(1194,292184378116674760022445072454),(1195,175928370536465),(1196,136904701681880),(1201,175928370536473),(1203,140204712665276),(1204,202317387407369),(1205,76473192162263870943240276),(1206,1603340847750348853),(1207,1603336997244919844),(1208,13135468944696331903012),(1209,130874041964774197538758685),(1211,176479736864788),(1213,140754603008175),(1214,4464643549974147907620),(1218,544994935318143012),(1219,1387164214124290067),(1220,125906699329699),(1221,1144051210053787846),(1222,3579091739247865626692),(1223,954846687443263509),(1224,1026937276964839561),(1225,8117526769666905841817),(1226,9372085521654668328988),(1227,115457101795695840645857311),(1228,140204713124072),(1229,194071721918551),(1230,1157562008465047616),(1231,1157562007659642944),(1234,16980025498),(1235,12147990681),(1236,1058469072567173276),(1237,9335047913369357680668),(1238,1392792),(1239,116560917602388),(1241,7379508347242648707124),(1242,1540248),(1243,16980123800),(1244,16980123673),(1245,140754468479136),(1246,117108861280405),(1248,1144042962843959422),(1251,9335174018563144925248),(1252,206720266608692),(1254,3547172),(1256,1884331),(1257,1117021365079736440),(1258,1892484),(1260,228704928669721),(1261,15906726076),(1262,14698381469),(1263,66525352722457),(1264,55531847458889),(1265,1153060607928795293),(1266,572016533216993316),(1267,1531274456545533977),(1268,93091752708836572814147604),(1269,9298185950417786413081),(1270,9335169524312118567032),(1271,16912425079),(1272,140754468577468),(1273,1148557009912176828),(1274,136903761911961),(1275,292763115253375001),(1277,9187451440589568508040),(1278,3088420),(1279,9150269673679700271125),(1280,572016533216993333),(1281,1896074823529291812),(1282,17047126135),(1283,75264155680196998796443784),(1284,4464494907543722917913),(1286,1736859),(1287,1693493114512916591),(1288,1693493114512916582),(1290,1153058409375604949),(1291,3022856),(1292,20737466421),(1293,66525352861721),(1294,1053959424484540444),(1295,117110136389781),(1296,164933992357930),(1298,545000430460182553),(1299,1153060608197435597),(1300,8117540287063193305236),(1301,572017630178164789),(1302,140754468479069),(1303,36574359961388218787110948),(1304,66527702081637),(1305,238046415101960),(1306,1153027620096680089),(1307,8121139253),(1308,9335007370533055725720),(1309,117110941851805),(1310,77380661434354872274919628),(1312,2424885),(1313,9372085528807870210174),(1315,20669964308),(1316,1153060607526142109),(1317,28253659189),(1318,55529699786805),(1320,16979828890),(1321,139104127590618),(1322,139104127590613),(1323,1139539913710534820),(1324,9335169522662313795704),(1328,7969714099905478402181),(1329,16980279453),(1330,140754468184157),(1332,545000432607961117),(1333,17047715959),(1334,106114550341785),(1335,164931911843869),(1336,1657465417474252873),(1337,1585388571379613728),(1342,28522094672),(1345,8412525998876501024820),(1348,196270745174103),(1354,3800484193329771782180),(1355,99516675203221),(1357,1884348),(1359,76776124715046117282676924),(1360,7822122115321683411009),(1363,119686534126683053747314694),(1365,12618716966283721318464),(1368,125908645486745),(1371,175928370536477),(1376,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a043c01b01b5 0x141c1c4818b049a 0x13c427987270992 0x57e1e7816709de) (w 0x16d435284f111b5 0x250452884c70992 0x16fc2dd85990222 0x27420cec5c90b9e)) (q (w 0x112c08881d91316 0x170c0ce82e70482 0x6762db840d038e 0x7f62de83c50d81) (w 0x21f452084cb11b5 0x16642e486630b6a 0x170c23785bf0b76 0x1102143c40d038e))) (q (q (w 0x11bc193828714aa 0xa1e20681c70b86 0xe762e5838b0b91 0x171c094815f03fd) (w 0x15bc272894682bf 0xf141f7c4070af2 0x57c2da81e50892 0x25ba0afc5c70556)) (q (w 0x1a9416b81bd0426 0x1ce42ab84ef0102 0x1026094879703fe 0x16d40be89bd1451) (w 0x16640af85bd0812 0x71c2e185bf0b76 0xe7414385c7081a 0x7fa0afc5c91006)))) (q (q (q (w 0x16d41cec12910fa 0x170c2e4815f0666 0xa1c2e3840d038e 0x246c0fe83fe82bf) (w 0x21b405e83e483fb 0x7fc09485b503ca 0xf9c0fe85790d66 0x7f620681c70b86)) (q (w 0x171c0fe89590b95 0x172a0fec15f050e 0x16f448d83e71012 0x13cc26485070d82) (w 0xf5409481ff09e2 0xc8c19982790b6a 0x171c0af81fd0662 0x10340e385c3050e))) (q (q (w 0x7c2db819d0b9e 0xbc4502801082bf 0x7c00685f8833b 0x4443a867283fb) (w 0x10340e3844b03ee 0x28120fec15f03fa 0x11bc35f42878896 0xa1c008860507cb)) (q (w 0x2982143c44b03ee 0xe2c1434409815a 0x149e00f815f03fa 0x1afc23780350d2d) (w 0x103422581f70022 0x57c0fe82870a4e 0xf943484035803e 0x103422581f70022))))) (q (q (q (q (w 0x7c0af81fd050e 0x58c1a34035806a 0xf9c33f823b081a 0x7dc00888e30c8a) (w 0xd4143840d0896 0xf9400f815f03fa 0x103422581f70022 0x7c0af81fd050e)) (q (w 0x7dc42d8010868f 0xd1c143840d0896 0xd40fe801f02be 0x57e0068670806b) (w 0x1340ff41fd806a 0x7cc35984cf0f2e 0xd434d404d83e2 0xd1e1f38398850f))) (q (q (w 0x1321f2c0ad05ad 0xd5432e85af0c5e 0x112c0fb85cd0022 0x7c01a8603081a) (w 0x15762b187c08a4f 0x5fc16b86c7010d 0x157434a89d5015a 0x190c19382e50cfa)) (q (w 0x19742d7862f005e 0x7dc2e6801106aa 0x190c0fe840d0896 0x7c01a86030d1e) (w 0xdec3fe402f850e 0xd1c15382af081e 0x1a54507823b080a 0x21e2d7862f0896)))) (q (q (q (w 0x21a153c23307c9 0x158c2bc85890b2e 0x19f40f886430a4e 0xb94153800502fa) (w 0xa1c0fe8327005e 0x112c0fb85cd0022 0xd400f8603081a 0xbc42381f8805f)) (q (w 0x10142b08384805f 0x283c1d783750f7e 0x155c347844b0d2a 0x21e2c485790ac6) (w 0x21a116c0ad0459 0x134116800502fa 0xd5432e85af0c5e 0x1734008832705ca))) (q (q (w 0x7f4206844b03ee 0x7c01a8603005e 0x2934301404d850e 0x13401a868f003e) (w 0x1b340a98394809b 0x14026822b0576 0xc9c172802f045a 0x112c0fb8011050e)) (q (w 0x7f400f8603081a 0x180c0b180350b9a 0x19ca00fc035003e 0x34339402f838e) (w 0x21e25880cc809b 0x72c066c0b70fbd 0xa1e35b86d483fb 0x13c436a80670bd5)))))) (q (q (q (q (q (w 0x13401882af9052 0xd1e322801f0c0a 0x49a0fec1fd0399 0x49e25a84eb09e2) (w 0xb5a1c2c09111e5 0x6f404084131072 0x131c3528727038a 0x17ac194816b0a6a)) (q (w 0x7c018816b1296 0x5ac3d443e585c6 0xf94344812f0d22 0x191400f804d0062) (w 0x17e21a3c3470d22 0x5a409343e58872 0x2444a587cf019e 0x103400940cf8242))) (q (q (w 0x5a61bd8398824f 0xe662258a6b038d 0x132435e857100ad 0x12c40654057898a) (w 0x208c0ae808504fe 0xf9c415885700ae 0x7cc0f8898b0d2e 0x16c431886610896)) (q (w 0xf9c51540578062 0xabc3028057105a 0x19cc171803106aa 0x904535867f0732) (w 0xd1c00f86450896 0x4bc16f808680af 0x1a5a043c6450062 0x1a2412080871316)))) (q (q (q (w 0x7c02b83470896 0x21e0b387a880af 0x12aa065c031050d 0x1a6a143c1e10da6) (w 0x11bc3ac405780ae 0xc406780130bbe 0x17e42d286490c4a 0x33e0e3844b03ee)) (q (w 0x21c3ac81210ba5 0x17fc2fe803108de 0xa2c02c82b8855f 0x45c1b6837306a6) (w 0x3b42f28031010e 0xc9c3ac86ad0576 0x2814067846f05c6 0x2942067c0410896))) (q (q (w 0x212404342b98222 0xabc06786830062 0x33e06180410572 0xabe2ff8031010d) (w 0xb7e0b180310f51 0x104067812f055e 0xae44fb85d8819f 0x30c06785f302c6)) (q (w 0x5bc4fb40cf8082 0xd1e0488858855f 0x4c2378759031d 0x71c22581f70bf2) (w 0x1ab415d884e831f 0x262c0cb439988de 0xe642fe82410896 0x11bc52a86ac832f))))) (q (q (q (q (w 0x178c1c286848733 0x12da1c2c8490cee 0xe161c2851f0122 0x21241c283470bb1) (w 0xe64120844b1316 0x63c0cb80c30572 0x33c020844b140a 0x1f0a067c01f00ae)) (q (w 0x33c0af418f8122 0x1f041f38558832f 0xe141d28694870b 0x112439883b5078a) (w 0x190c120867d03c6 0x33c0cb83270d1e 0xb721c2c0570896 0x15c41c48407048e))) (q (q (w 0x131c264817b0e4e 0x11241e28823098a 0x1d5c4a585e903ca 0xc433e83850c06) (w 0xc9c3478643003e 0x112c067886f032e 0x1b8400f419780ae 0x4bc043424780ae)) (q (w 0x7c01881970d0e 0x65e067868f0c86 0x17a404881210495 0x180c00f805703ca) (w 0x1122123c0cf048e 0x34338832713da 0x33c02b8197048e 0x92e048824a832f)))) (q (q (q (w 0x13fc00f43858bd2 0x1a1c1238a9f0616 0x112c02b81f7032e 0xf9202bc0cf0cfa) (w 0x281c34b40cf8896 0x9c15283e70426 0x21c20389190712 0x1c9c34883cf02ce)) (q (w 0x7fc279850709de 0x17ac00f812100ae 0xeb4396419783c2 0x15c4718196848f) (w 0xe660fb81ee832f 0xa720cbc1970c09 0x15c0cb83e585da 0x65c206802e832f))) (q (q (w 0x144c0db8000805f 0x13942678987037a 0x9ec256443982d6 0x155c2bc896d080e) (w 0x1294244851d0872 0x7e446488cd03e6 0x16c434883cf10fa 0x65c12286610c62)) (q (w 0x1cb221cc057003e 0x3cc0ec800502aa 0x8ac1d687cb0166 0x3cc0dd839881e7) (w 0x15c21c802f032e 0x17941c585e6805f 0x3ce0f2816313ee 0x11bc3dc801f032e))))))) (q (q (q (q (q (q (w 0x21ec02b82ed005e 0xbe02b802f08de 0xb9c22581f70fb1 0x65e0178057009a) (w 0x10ca1ccc3ad0861 0x104442e443985ce 0x13b427786a5037a 0x1c82244c34303fe)) (q (w 0x1b640ec44ab85ce 0x12c619e8a72895b 0x7dc5028013019d 0x65c01781e30896) (w 0x33e0f181968027 0x5ac4fb81e50bc5 0xbc00f86830bfa 0x15a41c4402f832e))) (q (q (w 0x1a8413e83cf10e2 0x12d42838547011e 0x13c427984f50e4e 0x174c0b381ff09de) (w 0x17d42f8834303ca 0x65c12285fb0bfe 0xbc00f812f057e 0x23e02b8013019e)) (q (w 0x7a13ec3470bc1 0x65c1d580f381e6 0x9f225bc08f00ae 0x4bc0f281630912) (w 0x23c25b801f01e6 0xbe0cb80cf005e 0xeb4217843d0d81 0x15c00982e7005e)))) (q (q (q (w 0x17c0604013832e 0x4c149801e805f 0x23e3aa80c08027 0x1d401d80190e59) (w 0xeb4115825d04b2 0x1c8c0cd403b85ce 0x4c34d407592c6 0x3ce009815e819f)) (q (w 0x66a0afc09306fd 0x74c277818d09a6 0x78c1e781670daa 0x11220cbc0cf003e) (w 0x65c347425d83c6 0xabc30141978026 0x4c00f868f032e 0x9f60f180ce832f))) (q (q (w 0xa4e18586d70cf9 0x23a157c1e5019d 0x17a4157801f0186 0xe520cbc013032e) (w 0xb5c15d86cd0e0e 0xabe115832705c2 0x65c157844b153d 0x7dc02b80cf01e6)) (q (w 0x151c149837f8026 0x4bc13e81ff09ea 0x3cc0cb82af0d0e 0x4c00f8057019e) (w 0x4bc0f2838484fb 0x3cc0cb82af0d0e 0x180c00f8057019e 0x183a149c01304fa))))) (q (q (q (q (w 0x180c149837f0496 0x1a1c09782bf04fa 0x33c0798197055e 0x4e009801f00ae) (w 0x170a00fc9250af9 0x112c0fb801100fe 0x15fa02bc013082a 0x162203fc4250916)) (q (w 0x17e420a842512e6 0x3402685c304aa 0x13640eb40cf8026 0x6340b784250b12) (w 0x33c2ef81e503a6 0x170c33682550bf2 0x4c20a804d001a 0x33e04f81c4809b))) (q (q (w 0x3ce050816d0389 0x21320b6c2350721 0x1054399419793ba 0x8d60b3801303af) (w 0x1cca125c19503a5 0x8d4348427d82b2 0xa4e40d8528846b 0xffa157c0c30181)) (q (w 0xf0436c437f834a 0x116c217c1d9070b 0x169c38144898222 0x2c43a0448b8c4e) (w 0x12de183870c8163 0x75227fc1d508ba 0x106424a451d941a 0xcf40c144958c9a)))) (q (q (q (w 0xb64326452788ba 0x193424542d9852e 0x156608289048917 0xabe22e834f055d) (w 0x157622e834f0181 0x762082c1050191 0x42c2ac4561941a 0x168c42188608217)) (q (w 0x15a614c82d88ab3 0x58c51084df0a51 0x165e08284ae89bf 0x19fa1c2c38503a5) (w 0x168e2fd80c30dbe 0xcb62f5832d0d11 0x15722d3c4630911 0x258a2aec6890f4a))) (q (q (w 0x17ac2edc4510efa 0x1a6c006855d097a 0x24122aec6050186 0xe12313c45d067a) (w 0x4ac27b438583c2 0x17ac1c284608cbf 0x124c2288183067a 0x18142ae876b0b12)) (q (w 0x7b44f143858b46 0x48404989048abb 0x1ade2b884008d43 0x6b61e081ad07ed) (w 0xc94363c3bd04f1 0x116c43489f10886 0x1b1c22146df83da 0x111440286c793e2)))))) (q (q (q (q (q (w 0x16343b0470388b6 0x1ee44fd8601004e 0x13040b385f305da 0x17fc1ed828d0516) (w 0x11041e2884f077a 0x118c40588ff065e 0x1c420585fe8517 0x1c9c30087fb109a)) (q (w 0x114448284b3083e 0xa2c2e981210126 0x118c22e833d1016 0x12ce2d183850a2e) (w 0x13d42a38a6506bd 0x118c22e833d03fe 0x145c25985fd025e 0x1be44b1470d870a))) (q (q (w 0x12cc2fe870d0ba6 0x145c231845d067a 0x141c48c44b3870a 0x213c2ff876b0b0a) (w 0xcbc1f084650882 0x119422d880b0c06 0x1be435085d28df3 0x1064232845d067a)) (q (w 0xe1428b84b30c06 0x1dec2fe46a18b46 0x12cc30184190d42 0xe162d183850a2e) (w 0x1c0a259c5711231 0x12c422e451788c6 0x168e15883648963 0xc6618c82fb0305)))) (q (q (q (w 0xa4c29c81ff025e 0x139435882c70502 0x25dc2c4857f0f56 0x18c42d884270f06) (w 0xe1404c869b081a 0x19fa350c0e50cfe 0x1a6c35085eb0936 0x10343d286268d43)) (q (w 0x1a8404c800d0cfe 0x13ac4884627870a 0x255c27384ef0aca 0x16c400684af03ea) (w 0xeea0fac6310cc2 0x104c0db86af0792 0x206443982810822 0x1acc35286b1011a))) (q (q (w 0x68c2b281ff09de 0x16c431381f5034a 0x103408586310cc2 0x7d61c280990cfe) (w 0xeee17682b706e5 0xc2c1dd88930c89 0x14cc29584cf0b1e 0x12bc0d0806505b6)) (q (w 0x1e9422e833d069e 0x45c095812f0d12 0x3433085b103ea 0x19fc350840d0216) (w 0x19f2085c3850132 0xe1404c840d0b2a 0x48415c85e08343 0x68608580c30342))))) (q (q (q (q (w 0x1f4c1c280990191 0x5bc4c284ba8193 0x1a1c23282ae83eb 0xabe064812f0216) (w 0xa0414985390631 0x13943588455058e 0x109c2c4857f0f56 0x48409782af0f06)) (q (w 0x30c0d085590192 0xe1404c840d057e 0x68620689048193 0x42c157c0c30b4d) (w 0x276c4e040c98192 0xb41c985968217 0x14a44a581a309c6 0x19942d9816309be))) (q (q (w 0xae604c800d0192 0x1a4a18cc1e50bd9 0x140588075079e 0x3d40e8815902aa) (w 0x74c0c689a50f4a 0xc6203ac69f03c6 0xc2c50484490242 0x32434f84270f56)) (q (w 0x3d604c840d001a 0xa4c504837f0a79 0x19942d98783058e 0x26400680c90c66) (w 0x15fc358858909ca 0x103421385850a0e 0x34370869e82ab 0x3d434e42938192)))) (q (q (q (w 0x32400682930c0e 0x3d41e2815481eb 0x3434e82930c0e 0x79422140f58192) (w 0x7b403a844882ab 0x32434f815501ea 0x163c4ec4075801a 0x2640f284490616)) (q (w 0x5543d280750c0e 0x3d400680c90d3e 0x27c4192810a80eb 0x1d434f81e5088a) (w 0x42e064800d0bda 0x1d4085843d011d 0x342f6869f0186 0xc2c46a40758192))) (q (q (w 0x34064869f0882 0x1e92047c0750126 0x1d407a800d0bb6 0x23c1e282b881eb) (w 0x1d4149860701ea 0x60203ac00d0192 0x155c1c4402f805e 0x3261e784c0811f)) (q (w 0x1aa07ac8bb09b5 0x18ea085c09900ea 0x191446f86911432 0x264085869b121a) (w 0xf3434441558c0a 0x1d42d4860502aa 0xa4e3e4844082ab 0x179a15cc0750c95)))))))) (q (q (q (q (q (q (q (w 0x179429986fb11ea 0x176401880c910a6 0x17a414e85e105da 0x554232855d0572) (w 0x56408481d08193 0xffc1f1850d033e 0x275434a4109880e 0x1f3436682f90212)) (q (w 0x118c31786870892 0x295a058c1ed0162 0x296436981d10592 0x7b404b80b10616) (w 0x21e4347409788c6 0x12d42648507012e 0x13c427984d30d62 0x1a1c09781fb09de))) (q (q (w 0x32403a86df08c6 0x25e03a864b02aa 0xcda058c6bb0ed9 0x78c22289f1100a) (w 0x17a42318155057e 0x32404b88490162 0x272204bc15500ea 0x180c0fc84f10db6)) (q (w 0x174c0aa80750516 0x272430140c9812e 0x174c3a481548213 0x13d42a384b1012e) (w 0x3242fe812f03f6 0x422064c09700ea 0x4bc0fd84f10db6 0x32423184650bfa)))) (q (q (q (w 0x25e0aa8075012e 0x17a2064c75902a9 0x554064810b055e 0xa9403d40c9812e) (w 0x42e0f2870280f7 0x169c2f4428b82aa 0x32414588490162 0x2c60aa80750186)) (q (w 0x26403a806b0d0d 0x2c42318465079a 0x1ae03a8155012e 0x1ac090807502bd) (w 0x25e182835280d7 0x191a058c5910c0d 0x326006806b121a 0x17b447283e50c8d))) (q (q (w 0x1a7434f87a50aba 0x556035800d06aa 0x1ad44f387351241 0x18ec27184e10922) (w 0x1e2436e86930d32 0x1a7c3d280c905da 0xd540aa86070132 0x326035800d0d3a)) (q (w 0x1a7c24e84510bd9 0x1d40fd84f1096a 0x34064868b025e 0x1a2c09780b100d6) (w 0x1ac00680750192 0x118c085406b8572 0x2c614883dc80eb 0x13da064c1e30a2d))))) (q (q (q (q (w 0x11a41a84155881a 0x21b403e415f88c2 0xa2e0f680bd03f7 0xb6a157c1670c2d) (w 0xae61a1841d0a66 0x1092163c5530f1d 0xb262a886db0816 0x9be137827707b5)) (q (w 0x712182ca030385 0x184a18cc4250d4e 0xbac47d4353906a 0xe16173878886ff) (w 0x17521c9c4630021 0x26404886110666 0x19d403585d08777 0x243c40b43cd8026))) (q (q (w 0x185c15783dd842e 0x21141d843e58df6 0x102e12284631332 0x90400886530cad) (w 0x118c37d840a887b 0x21d415f860b087a 0x10f61d687988817 0xf5c03e440b8816)) (q (w 0x115601887c288a3 0x5a224ec6c90589 0x342e1416987c6 0xdac08780968963) (w 0x2042098386812f 0x2a6a1b5c1c5037a 0x13f428d4387872e 0x130643a861c8977)))) (q (q (q (w 0x184c1f2823f0c31 0x196c008423f903e 0x187411f844b07cb 0x17542608615062a) (w 0x8fe30b8081014e 0x182c11f86e50c39 0x106c43a8010847f 0x186417988fb0c3e)) (q (w 0x8fe30e823f09a2 0x8fe11f840b0c39 0x18441bf887507c9 0x175211fc61d047e) (w 0x49c30f43e583c2 0x102e0b18454824f 0x26a222ac5430dad 0x182a260c2e705da))) (q (q (w 0x49c3098385106a 0xd5423b86fb0c32 0x118c09344df8c3e 0xeb439544e788de) (w 0x162a28bc435074e 0x23ec28b453387aa 0x11041eb85328a2f 0x145e28b832708de)) (q (w 0x1b2a299c3e9073d 0x2a241c145398556 0x103429c840d081e 0x14e641a86190686) (w 0x71404881e50ba9 0xf1416584488a7b 0x13940b5853d0a72 0x184c23b85b90572)))))) (q (q (q (q (q (w 0xb9c120842d0c16 0xae61aa844b024e 0x185c1fc83d50599 0x90421684770572) (w 0x182c30988350c32 0xd54225812705ce 0x67c14283888573 0x1c5c3b8428587a6)) (q (w 0xa7434e43d38c3e 0xc9c1e981210f4e 0x2d42f6835505c2 0xe0214ec0af0ba2) (w 0x119410c43818a9e 0x101a14ec327053a 0x12221e9c42b0b02 0x12dc0ec448988ca))) (q (q (w 0x34429cc3bf06da 0xe8412140d188ca 0xad406c825b04c2 0x34413c828d0e8e) (w 0x119435684890152 0x25a068c32705c2 0xc9c1708747056a 0x3660b78738812f)) (q (w 0x1d6406c81170a71 0x25c13c83d50d26 0x181c04083270d5a 0xaec14e80d10c3e) (w 0x139431d409785c2 0x96e20684250b12 0x10341ca81590631 0x96c3498a530456)))) (q (q (q (w 0x20404b846f0d3a 0xa7415d80d10c0e 0x3462398766812f 0x1b7204bc327012e) (w 0x59c407425b88de 0x96c34e841904c3 0xa761c0842484b7 0xdd414e806d0d39)) (q (w 0x1a0412d86570d32 0x84c11583c50d26 0xb8404b832705ae 0x84c1e7826080db) (w 0x11bc34e841905ae 0x1a04349806d0d5a 0xc9c04b82d70456 0x10642fd406d85c2))) (q (q (w 0x1ffc356425b881a 0x89403e806d08ca 0xb84193809705ae 0x25e23886be80db) (w 0x56e0ad81650d5d 0xb6a0b2c123031d 0x136c3624225929a 0xeec3a68aaa84c3)) (q (w 0x58c20681c10a7a 0x21e214ec4130b72 0x5ec14e84e1091e 0xaa404c893e853b) (w 0x261c0e085130712 0x13942678727080e 0xb242c4857f0ae2 0x58c206842313be))))) (q (q (q (q (w 0xc661bc8413079e 0x186c30e829d04c1 0x16e42cf84130632 0xa76267887884c3) (w 0x98442583198aae 0xe8c1d84261879e 0x116c47d899905e6 0x98430e801108c6)) (q (w 0xde61aa840d06fa 0x5521c0c85703f1 0x2f413c41558242 0xaec19981e510da) (w 0xeee2f386970743 0x12261ca8a5708a1 0x11c4237874d0021 0x8ac19989928a73))) (q (q (w 0x154e235845c8a9f 0x133c0c281630c01 0x180420684250b12 0x78c34b41858d2a) (w 0x1a6400986188ab3 0x15662ac870a8abb 0x1b5427886db0855 0x115629084548b17)) (q (w 0x1a1441e8123062a 0xbcc1d845218cf6 0x205a2c8c4330862 0xf5413c42c7858e) (w 0xd461aa83508b2f 0x1820c7c031031d 0x37c528406183ba 0x2a44e8877681bf)))) (q (q (q (w 0x77c23884448b53 0x176c04a86188bb7 0x1652313c5590c02 0x2043138695081a) (w 0x156430085a90b96 0x58c4f4868c8b2b 0x143c4ed827907ae 0xf140ef85590c02)) (q (w 0x11242ca81230bce 0x1394455861903be 0x189c34a84270b12 0x2042ac8601081a) (w 0x143e34b85a90b96 0x186436a877d0f0d 0xe4e23883928b2b 0x18642d4c4710d2d))) (q (q (w 0x143c33785cb00d6 0x196e1c986968c4f 0x1564300840d06aa 0x176c30c46278c4e) (w 0x138441988fe8d43 0x11041e28163038a 0x189c04085590c02 0x1a9c2ed80108d4f)) (q (w 0xd542ac8601081a 0x1d2434b46a78d2e 0x143c31386a70176 0xab42c440bb8ab2) (w 0x204300840d0846 0x2ee05d86950ab2 0x612156c93707fd 0x28da0c2c4210ab2))))))) (q (q (q (q (q (q (w 0x48c3c0450f881a 0x11c421946278122 0x23f43a485e68d4f 0x110417983c50c82) (w 0x1a5434b839311f6 0x10341aa8011030a 0x1aee30c85590c02 0x1a5435d85db0d2d)) (q (w 0x196c35f46bb830a 0xd542ac8601081a 0x61434a86bb0cde 0x1aee1de807c8cb7) (w 0x61434a80130d41 0xa3435d84408d93 0x1b2434c846311fe 0x61434a80bb05ae))) (q (q (w 0x1a8603586a08177 0x196c2e580bb0cde 0x172a05dc1850d2a 0x61434a865b0d42) (w 0x179c0b181648d43 0xc42ac86010e8a 0xb9c320865b0b96 0x1a5405d86a10cde)) (q (w 0x141c5384165830a 0x4c4b1869909e6 0x196c2e581650c32 0x1a8433782e70c82) (w 0x2ee0c286950176 0x2ec23884630ab9 0x74a05dc1850d2a 0x1a5a0b2c0050322)))) (q (q (q (w 0xccc2f340bb8176 0x127232dc66f0323 0x110c1ea868d02de 0x1ac04c861903d6) (w 0xc9419a866f04f2 0xc2c2ac86010666 0x1a6224ec6970176 0xd7c19e85210aa6)) (q (w 0x163c30c86950a82 0xc2c1aa806b090e 0x156430080910176 0x148624e85e70246) (w 0x18022a0c9b90d2d 0x19020aac55902aa 0x1a542ca84330982 0x9e42a0861902aa))) (q (q (w 0x148433783310646 0x1a5c24e85e70122 0xc8e05d85590c02 0x180404880990cb5) (w 0x11c434a449d8ab2 0x1eac30c8697084e 0x1804206806b0132 0xc8c05d830b0ab2)) (q (w 0xc8c2d486948983 0x37409180ee8a43 0x10fc19981d50bce 0x109c2c48697097e) (w 0x1564300840d0a42 0x19bc19180bb0616 0x127434b40ef8982 0x1a5a077c0bb01de))))) (q (q (q (q (w 0x1084009869908c6 0x5540c8449d8646 0x186424e869508f6 0x19bc19180bb06aa) (w 0x2032077c0ef0982 0x556292816f079e 0x44094810b0bcd 0x2ec18581f70416)) (q (w 0xe4c21982f30c82 0x61434a80ef0b96 0x1564300840d06aa 0x77c06b82048177) (w 0x10cc05d861901af 0x1564300840d0726 0x172c0c2869506aa 0x110205dc69701de))) (q (q (w 0x241c33740ef8b2e 0x11bc4db861900d6 0x6162e580bb0d0a 0x1a1423a84690ab9) (w 0x1a5a0c8c4210176 0x28b43d54185830a 0x18642ac86010132 0x1a52191c5cb00d6)) (q (w 0x156430081850312 0x2ec06886848313 0x7fc44e81c481a3 0x133c068861902c6) (w 0x6242c486b309ca 0x2ec3428697064e 0x3462ac86010b96 0x2ec34284730645)))) (q (q (q (w 0x344337806b0c32 0x103421386970b96 0x156430081850d2a 0x1194293867a81a3) (w 0x1a14337800d0d32 0x1e1434a41858176 0x3434c8465030a 0x34405d86850cde)) (q (w 0x1a140388a3c830b 0x1ab41d881910176 0x64450a869900da 0x2ec34286950026) (w 0x45c46983d280db 0x2ec342840d09ee 0x34417285590c02 0x1ab41e2806d064e))) (q (q (w 0x1c60c280bb0d0a 0xf64553848104e9 0x7e40f883bb0313 0x13dc2c486b309ca) (w 0x196431685ad1422 0x15643008421081a 0x1b403884650d32 0xb94153800502a2)) (q (w 0x1a140c2832701a2 0x1c9c0aa41518176 0x15fc191c4e50323 0x1a3450885890727) (w 0x1084038846502a2 0x1564300818500da 0x1b634b80bb0d0a 0x11cc068814d1375)))))) (q (q (q (q (q (w 0x186434b80bb0d0a 0x1c637d806d80da 0xeba05dc3970765 0xe5c12140d1872e) (w 0x6161cb83fa82a3 0xfda121c3a500d9 0xe5c0c043a5872e 0xea61d4806c8303)) (q (w 0x1b21d5c3ab00d9 0xe5c1d843a7874e 0xec61f9806c875f 0x1b21d9c3f500d9) (w 0x5f403643a38746 0x5fe0bf806c82fb 0x1b21ddc70f00d9 0x20bc03643d98ede))) (q (q (w 0x89e113806c87e7 0x1b21fac76900d9 0x256403643f790ba 0x11ee48b806c87f7) (w 0x1b21fcc3f900d9 0xe5c4e8448192f6 0x12fe4ea806c893b 0x195a260c7fb00d9)) (q (w 0x194c0364521872e 0x147e1cb851e8a4b 0xba293c7b900d9 0x1344036402f872e) (w 0x6b61cb81ac80db 0x4a1cbc3970b21 0x24448144d1882a 0x156621683f88a83)))) (q (q (q (w 0x1922aec16f0f61 0x8140d3810d00ee 0x102400240778406 0x1e243c88682821b) (w 0x208c31e82e708f6 0x291c270848f0d6a 0x1afc2e3809102c6 0x1a243d286630bc6)) (q (w 0x58c4858a468b1f 0x171c2cac0910b23 0x18543a285e30d7e 0x165e31e84210026) (w 0x165a2d4c3d50d81 0x163c009899d0872 0x18522c7c4210d12 0x27c438f45978bb6))) (q (q (w 0x18542cb82a303be 0x1edc1ee863c8b2f 0x176c341830b02de 0x19ac2cb8615136e) (w 0x3d21eec6890b1e 0x42c2f140f58476 0x18f407a80cf819e 0x58c4cc83ad0cee)) (q (w 0x1c420681c70d16 0xbcc29340f58cd6 0xbcc40b863c8217 0x1a2c27086b511f6) (w 0x1ac2e3840d038e 0x71c34580cf02de 0x3d4341816f081a 0x163c33583dd0d12))))) (q (q (q (q (w 0x15ec0e387a4819f 0x1a242c7866b019e 0x20dc3b240cf881a 0x71e1ea844081eb) (w 0x1a1a1eec1e50da1 0x17f2067c0cf0a1e 0x1e9a2bdc0cf152e 0x1fac354458f9092)) (q (w 0x140f189888b2f 0x19ac03585c700ba 0x17f434485970d06 0x19c2c74597819e) (w 0x163e2cb80cf0bfa 0x78c2c787bd0b8d 0x1a2406785fd0b2e 0x1a0c3ee817c8b1f))) (q (q (w 0x7a40e5898902b2 0x1c5c06785fd143e 0x165e2c786150d12 0x7a42cb82d10889) (w 0x33c2fe858f0c2a 0x18540f481cd0d12 0x1a2406785fd0b1e 0x75e0b381d685a3)) (q (w 0x2624002857b0e81 0x1a2406785fd03d2 0x165e13b82bc8af7 0x7a40eb89670d15) (w 0x1a0c34480cf0bfa 0x16b62c786150af6 0x1a2c4c481d70d05 0x3940e68967118e)))) (q (q (q (w 0x17f42c7861503d2 0x16b451c8689019e 0x185406785fd0d12 0xaf2168c2d10b1e) (w 0x21a434483250666 0xb44343868908e2 0x1bba2c7c0cf0bfa 0xcee0f481cb0676)) (q (w 0xb4434385db0d11 0x7a416a81cc8b5b 0x16b406785fd0d12 0x1a222f3c2f70b97) (w 0x180616886870f5e 0x1ad430085730755 0xc2c34182c50a46 0x179c2f1866b0126))) (q (q (w 0x16b42c785c70b96 0x179c1cc82d10d0e 0xb44343868908e2 0x1a1c34484710866) (w 0x59c54a439985a2 0x1afc179866b0c7a 0x1a0c2d6830b0866 0x1a2423883990af6)) (q (w 0x205a2c7c2d10d0e 0x148c35a85c782ce 0x85c2f1c2c10b97 0x42c35f863d0cd6) (w 0xe642bd86830b1e 0x1a2423885ad0616 0x1a2a1ccc2d10d0e 0xb4400986870192))))))))) (q (q (q (q (q (q (q (q (w 0x185434480cf0bfa 0x1b4c37f40cf8732 0x7f21ccc3a705a3 0x654002457b83b6) (w 0x16b61d584348b1f 0xfd22f3c8ef0749 0x12ec15945fd8292 0xfea10fc27b043e)) (q (w 0xffa25dc52513ea 0x29a4067460190d6 0x18dc2da4615881a 0x173c2e880570c2a) (w 0x15e20680110842 0x15e02b88ab019d 0x1502082c105132d 0x15063b285890926))) (q (q (w 0x187c2a088830ba9 0x33c20680110b72 0x15e02b861d024e 0xae428b83790c2d) (w 0x4402b861b0cc6 0x33c30f8127081a 0xd0c0d085b8824f 0x49c2ea80910246)) (q (w 0x103400885b90c26 0x182a093c0cf0c3e 0x4413041a186a6 0x185a130c0cf081a) (w 0x186c093826109be 0x1a7a093c057019e 0x5ac4fb85ed0cc6 0x1a7417387890d26)))) (q (q (q (w 0x4bc16f42618026 0x33c2e882610c8e 0x4c2068011079a 0x2532130c057024e) (w 0x1a04111823b08ae 0xfa417d851109fa 0x10143a583d10792 0x141c2a38791080e)) (q (w 0x13cc27a87270a0a 0x82c2b284ef09e2 0x16cc33282ab12c6 0x4bc1e682bf0c66) (w 0x4402b80130ba2 0xae60678127081a 0xb7e2d484510d81 0xb7c349812f0c55))) (q (q (w 0x98406785d108ee 0x441e682b90c8e 0x49c009869d081a 0xb9c323426180ae) (w 0x5bc1e7871106d6 0x13cc35287270a0e 0xe3a15cc96309de 0x90412183f9077a)) (q (w 0xb7e16f83a70466 0x12fc16f82b90d25 0xf342e880cf0666 0x1a74130840d0022) (w 0x15c09380130d3e 0x17b404880d88573 0x5f416f800481b3 0x1a4c009869d079a))))) (q (q (q (q (w 0x4c2e8812f01b2 0x103400880cf0572 0x49c009869f04c2 0x1ac324401180ae) (w 0x11c4231801080af 0x49e0bd856881b3 0xa5c20687f905b1 0x1832130c2990536)) (q (w 0x11a423a86650026 0x11ac39e42b98cba 0x10c4237801085b3 0x1932008c9990f5e) (w 0x195435f864912aa 0xeac1d380d90c6a 0x1034330801110ea 0x98414c8297052a))) (q (q (w 0x19343f1858285bf 0x250c3248907019e 0xa5c20683ab0c6a 0x195416f85bf0532) (w 0x33a130c26100e2 0x98421842df85da 0xae406c866084c3 0x15f206cc2610842)) (q (w 0x1034093c429024e 0x89a06cc0d90cba 0xb84067422787ae 0xae623980ce84c3) (w 0x33a170c46f019d 0xb8c0674147828e 0xbb623680ce85c7 0x33a1a9c475019d)))) (q (q (q (w 0xbc4067436b88ca 0xc9e19380ce85e3 0x33a172c2e5019d 0xcbc067436786ce) (w 0x50e0a180ce865f 0x33a194c329019d 0xcac06742b5856a 0xd361a680ce8657)) (q (w 0x33a1a7c34f019d 0xbbc06742b7856e 0x5360a680ce85df 0x33a18fc31f019d) (w 0x4f406743218642 0x4ee09d80ce827b 0x33a0a5c14b019d 0xdb4067437386e6))) (q (q (w 0x33e1b780ce86db 0xbda1b7c35508f1 0xd5419b42f786aa 0xce61aa8338866f) (w 0x11da0a7c355029d 0xc9c4d5435586aa 0x8b6174822c86f3 0x1c21fcc41f0851)) (q (w 0xf3c0fa445188c6 0xa2e199828a83eb 0xdda22bc46b00e1 0x11ac2ac437781b2) (w 0xa6414b849488cb 0x161428388c088d3 0x230a236c1e90f9a 0x161c23685470616)))))) (q (q (q (q (q (w 0x223c20a82b90846 0x11b606c85f503ee 0x1fc2237c3270889 0x15c439386db09ba) (w 0xf5432a88c10ade 0x17d40f48443078a 0x9e2239c46d01b2 0x11cc22289f1063e)) (q (w 0x11b406c85f503d2 0x110c1e288c088e7 0xc2c1ad85450a0e 0x11cc2228299052a) (w 0x3642fa81e908da 0x11ce1d587ae88db 0x15a236c46d0cba 0x1e6439f85bf05ce))) (q (q (w 0x197400983ab0cca 0x11ba02bc46d0c1a 0x15a236c36b03c6 0x2dc25f405788d2) (w 0x11a620c848a816f 0x11d606c86f30be9 0x22f223bc47100e1 0x98c133805308ea)) (q (w 0x11d6134805100aa 0x1f9223cc415024d 0x19243268217083a 0xa6414b829505c6) (w 0x16fc01888dc883b 0x10744f086490d7e 0x4c30684710866 0x15c31a84790cba)))) (q (q (q (w 0xd7444b441d88ea 0x1ef419383330b7e 0x14c0288299052e 0x9a4133826300aa) (w 0xd7618580d90bea 0xa5614b82950c41 0x192414a80711179 0x1d34231830b06ba)) (q (w 0x98c02a805300a2 0x15c31a826904ce 0x49a02bc41d0cca 0x14402b865d08d2) (w 0x99c131805500a6 0x3642fa81e304d2 0x14e0bd821080a3 0x14414d8297073d))) (q (q (w 0x107c14c82971226 0x10ca028c64d00a2 0x534102405585e2 0xea43a940578572) (w 0x49e171843281b3 0xd7a028c0510cc1 0x17c2a442638d9e 0x9a623884e684cf)) (q (w 0x12ba14ac9ff0ce1 0x144253429780a2 0xa6e02885108533 0x12a21aec0510949) (w 0x14427c441d80a2 0x11d6028847e88d3 0x2a9a23cc0511101 0x144147447f80a2))))) (q (q (q (q (w 0x122e0288796851f 0x1aba004c0510011 0x1440ad449580a2 0x1296028887e82b7) (w 0xe020c4c0510311 0xc9c077405180a2 0x13f414d40ef944e 0xf3c47e87a48537)) (q (w 0x129e49383548703 0xb5c109875b039d 0x1ef405782eb087e 0x17b439383810cea) (w 0xd5438884a70ade 0x191c0fb83cf0f4a 0x148447843818d26 0x1e8429f817b0d02))) (q (q (w 0x249c2f68129062a 0x1bac33a81f706aa 0xbc43d2843286ab 0xd561aa8432894f) (w 0x73a254c05d1189 0x2ac41aa40d381a6 0x1bac25d8647094e 0x12be18089c086ab)) (q (w 0x276a26ec091148d 0x5fc03244df83b6 0xe601c83f482ff 0x76c3de44e781b6) (w 0x144602e84be89f3 0x152618f832b04f1 0x9022acc0f50bf1 0x11d429b456985be)))) (q (q (q (w 0x2f4457431b8636 0x13229bc1e510da 0x62c0f9841d005a 0x1b8c2678453089e) (w 0x59c212857d0b12 0x4c26885a50cda 0x113e1a08588883b 0x107429d8425063a)) (q (w 0x3942688537009a 0xbe4339830b0026 0x99617d843b04ca 0xcda131c2630855) (w 0x87a17cc3db04ee 0x101c4b4800f049a 0xf3c0b3818b0712 0x15fc2b884cf0e4e))) (q (q (w 0x1d94126c2c90b12 0x9361268424863b 0xd7a20ec1a5052d 0x7cc2ef82ad04ca) (w 0x1d7c09782a9089a 0x13418e88b10f66 0xffc1f0845b0cea 0x13c42a18571080e)) (q (w 0x169431286110592 0x26bc03b866d079e 0x44e089835083e7 0x177a132c0e509fd) (w 0x4c33a8265097a 0xeaa0f9c1f3135e 0x76c1b842658fe6 0x7ce0f9861109d2))))))) (q (q (q (q (q (q (w 0x1102156c2df086d 0x2ac421943718656 0xc05c443783e6 0x10dc36981cf005e) (w 0x19c40f98431074e 0x2e626b88e6805f 0xcda21bc1e90e9d 0xf54220844303da)) (q (w 0x7cc13882770ce6 0x7b455086108877 0x22ba226c02f03d2 0x113422289f10602) (w 0xd2a180c6730876 0x86418f88af07aa 0xc0410c832b03e6 0xc0c4d242198ce6))) (q (q (w 0x27c422183d5115e 0x7cc33981e90ee2 0xfe411d801e83e7 0xe2410f8406803f) (w 0x110210fc5070d6a 0x540e24301864e 0x77c30f4017802e 0xd2e313869c8607)) (q (w 0xf341fcc19d0865 0x734303443b8c3e 0x124416289e70102 0xeac349871d0aaa) (w 0x10e433a87af075a 0x110c22283c50616 0x113634f81df0d3e 0xf3c4be44538c8e)))) (q (q (q (w 0x12f620b837502ce 0x15ba1f8c3f10801 0xc8e38885790646 0xdf43ea83810ba1) (w 0xc8c303881f048a 0xc4519857889af 0x1a7c26b87a48a6f 0xb661d582d889af)) (q (w 0x3f622480fd03a5 0x11721f2c1db07c9 0xadc1b9453b869a 0x52c09d80648b7f) (w 0x52e05d817c8277 0xd422fac09f058d 0x147c2f6460d85fe 0x18563c886068a3f))) (q (q (w 0x186617888ed0865 0x188638887290f21 0x2462315c3e111fd 0x18b61e787610e52) (w 0x1e21aac43d06a9 0x245411689fb01f6 0x54c06a82eb000a 0x73c1c087bd03ee)) (q (w 0x1e61aa86bf015e 0x1e406d80370fbd 0x1afc17581cf0702 0x89203cc355015e) (w 0x101c3d2875f0552 0xf8c1f4817b0ae2 0xf3c316854d0aa2 0x18cc2d981590ae6))))) (q (q (q (q (w 0x1bb206ac6810a42 0x208402287a5129a 0xfa426c8547033e 0x18b42ab855507c6) (w 0x16cc2b98167079e 0x73c05385ed0c66 0xd54349806d01aa 0x19d434082f30866)) (q (w 0xd541c0404580f2 0x34c0ac870481ab 0x191c06a843305e2 0x1a4c03c8675008a) (w 0x1064354404586aa 0x1a74069c68100f3 0x1bc434f40d5808a 0x35606a86930952))) (q (q (w 0x149a07dc2a50d6d 0xd0c1fb422585be 0xa8c14882f8845b 0xd4c21942918bb6) (w 0x7a4015872485f3 0xe0617385ac86ab 0x6dc0dc80170505 0xa0e0de8971128a)) (q (w 0xfde19382b90ecd 0x132254c1db00ed 0x2bc16b404d80d6 0x149e09885a28a43) (w 0x36a183c3070225 0x12522d1c2ef029a 0x4cc1ee45ad90e6 0x7ee19981fa8c6b)))) (q (q (q (w 0x7ea2e0c3cf0b81 0x79431a4637817a 0x1d3c53e866c8c6b 0xaac21585c30b0a) (w 0xae40ac867113be 0x7ac10c81cb08e2 0x190628786708c7b 0xcba324c63d0bf2)) (q (w 0x19b41e785db0fda 0x92416e86688c9b 0x133c39387d712da 0x15b42bc856f02f6) (w 0x103433683cf0c9a 0x25aa124c63d0bf2 0x2f622280bd125a 0x7ac324899f0492))) (q (q (w 0x19c2124c6350c22 0x19d40f580b90ab2 0xb76308847108ce 0x16221fec3d107f9) (w 0x75c33a429d853a 0x19b4238867108ce 0x1e4216ec61105ba 0x19b40f985f90632)) (q (w 0x7ce30881eb017a 0x75c33883ab0861 0x22ba18cc66d0c72 0x1d4430683250f8a) (w 0x7ac112874d13e6 0xb242b886008ab3 0x15643388675079e 0x12043cf820700b2)))))) (q (q (q (q (q (w 0x19b431c83190cea 0xb740f981eb017a 0x1b420f9c6110492 0x9c403142078ec6) (w 0x7cc0fd820680c7 0x12031c1e500c6 0xe5411582330296 0x17ba0a5c6d30722)) (q (w 0x108c2c484cf1482 0x78c0f9c5ef081a 0x81e0d2839a83f7 0x8ce08e813106b9) (w 0xb761b282fb06c5 0xa6e106829b0445 0x18ea17dc6150d25 0x1a9c30243198122))) (q (q (w 0x1206231860486bb 0x17bc00986070866 0x135a1aec42106ba 0x108423187150026) (w 0x180621985598c0a 0x24c30ac7430ba5 0x18d42e5878e8c6b 0xbc42db85590c0a)) (q (w 0x172e30082e30bf2 0xf3c35a81670711 0x172c18582c10a46 0x180417185f9042e) (w 0x148e178835c8583 0x16dc03581270bf1 0x156416085ef0a46 0x4bc29b8a708583)))) (q (q (q (w 0x94c1a0850a8a47 0x142e15580310683 0x90c1f08a171235 0x17ec216850b0a6f) (w 0x17cc01882e30482 0x1ac2fc835d05ce 0xe9c29b442d8bde 0x17cc21685228a17)) (q (w 0x17e41ae82e305ce 0x90a216c5ef00d6 0x11ac5384523874e 0x8ec2fd4537885a) (w 0x14dc2b885050b06 0x14d222bc42d08ae 0x17fc2bc84cf0062 0x116a22bc53708ae))) (q (q (w 0x179a29ac42d08d6 0x154c08a835104ee 0x10b429a811588d6 0x235c46c842c8a6b) (w 0x17fa22bc4570a6a 0xb7c2f982c18582 0x213c220453588ae 0x154c1b3834d0c0a)) (q (w 0x10b423584570a6a 0x115c4a7842c88af 0xc2c18a8614885b 0x14fc2b6891e88af) (w 0xbcc1ae45358556 0x1cd43f645378be6 0x22ec29ac56d0a6a 0x17ec302823b083e))))) (q (q (q (q (w 0x10b42db853705e2 0x1c4541453f8866 0xd7417582f10bf2 0x10b42db85370a7e) (w 0x14c446b442d8902 0x17cc2fd82df0862 0x181c009871506ba 0x10c21aec421085a)) (q (w 0x181c21080130e2a 0xd742ff83ad085a 0x26dc302435d8be6 0x181c00985ef0186) (w 0x2632240c421085a 0x17fc2fc821708ae 0x26cc1a180710d7e 0x91430287150bf6))) (q (q (w 0x12042db835d0556 0x10b430380130bde 0xd4c02a44578842 0xd741f383ec8903) (w 0xfb621686070bf6 0x1c41ae84570581 0x17bc22b835307da 0x108421686070026)) (q (w 0x22cc19785dc8583 0xd74195832c86bb 0xd7611f85b8865b 0x17021f6c12f0415) (w 0x1722216c1670556 0xcac4e9445780d6 0x4c30b432b863e 0xc8419645378d26)))) (q (q (q (w 0xcb654b81c88643 0xdec412823d0a65 0xaac15882a90736 0x1a635e806907ce) (w 0x1122084c2c10211 0x2adc2da423d864e 0x109c2c486b312c6 0xdee23384fe8563)) (q (w 0xb9c2e8834b0bd9 0xdea130c26105d2 0x198c2da434b83be 0x7dc1b787a70252) (w 0x174400984210962 0x13fe15f824c86f7 0x14fe26880130962 0x4c2108a550295))) (q (q (w 0x154e258853f0b92 0x12c429f8a550b91 0x11fc0b082748a7f 0x7c41ee85b50312) (w 0x16642dd81f909ee 0x139435984b109a2 0x14fc00987650b12 0x5862e785530b6e)) (q (w 0x5842e7844b06f5 0x7c620c85c48313 0x8ba13ac2c90965 0x246a0bac1750752) (w 0x10ca117c42b0b02 0x24b42a442c985c2 0xc2c2f1437b888a 0x170c16f85bd042e)))))))) (q (q (q (q (q (q (w 0xb1a1d4c6a705c6 0x7ac0b785b5131e 0x170c3b884450b6e 0xb8c16f85bd05c2) (w 0xdea1d4c3a90d4e 0xb841d485c903be 0x6242d385d08753 0xea61d483dd8b72)) (q (w 0xf5c0fac1f50b91 0x100a23fc3a90b9a 0x45c067845f054a 0x109c2c2850709ee) (w 0x11fc13c834d081a 0x17342a48441078a 0x16e40c485d10752 0x17242ae84c0819f))) (q (q (w 0x173422081c7078a 0x16e40c485d10752 0x121c2e140cf819e 0xc2c19783270b6a) (w 0x33e1d485cd019e 0xf540fa41c78542 0xea42e68549038e 0x16dc06781df088a)) (q (w 0x17440b085b8819f 0x5f20e3c36b0572 0x742e481790fe6 0x7a41bd8725039a) (w 0x71c06781610b72 0x11143ff854882c3 0x71c0b085d10886 0x33e0e380cf03c6)))) (q (q (q (w 0xcf400c807b06b5 0xc2c07880f703a2 0x1440e846100ca 0x92c1e0819304ba) (w 0x1b640f680cf077e 0x74c3aa8a510362 0x7b421385870a8e 0x6242e881f70b6a)) (q (w 0x1ecc067407b83e2 0x298a03dc07b01e3 0x3c607885b50742 0x1ec07881f50b6d) (w 0x3c60ef838680f7 0x1ee03d89b70b71 0x1cba050c0a11195 0x6b44d640f7822a))) (q (q (w 0xcf4108411588b6 0x6242dc416188ba 0x110419e83608327 0x1fb41f083c508b2) (w 0x13d428385471236 0xaac0948ab709e6 0x1ec1ee85cc8363 0x44c230407b936e)) (q (w 0x27c419b41138eba 0xdac07741c78ee2 0x7d6114823683e3 0x17e2114c3c507fd) (w 0xb7c21942378432 0x1c9438386ee8497 0x76c38484e8854b 0x19b422b861686c3))))) (q (q (q (q (w 0x182c238864486f7 0x108400980448753 0xefe22a82c4808b 0xb121e0c07b0b9d) (w 0xc7c432408b8116 0xf7622289f1125a 0x100e2e7806b0ce5 0x63a22ac06b00f5)) (q (w 0x26dc322418f8246 0x63e0b1818e88af 0xa0a22cc33b0581 0x121e272847f8e4e) (w 0x432041c08302b5 0x4361fa817d0292 0x11fa030c07300c1 0x13bc01880738d4a))) (q (q (w 0x4bc03589630f52 0x214c2b1414982d6 0x5c111415b8a66 0x1424129825104f6) (w 0x88e26384cd0d4a 0x208c0ae80850905 0x46c14c84fd0446 0xc40ad806b0256)) (q (w 0x1a940c84085881a 0x26456084828237 0x103409385df0bc2 0x4ae2ec803108d6) (w 0x56e2f680130ba9 0xb7c17185690a49 0x118c0ad415d91da 0x56e2f5842108e2)))) (q (q (q (w 0x1084009833b0ba9 0x6460ad80710bd6 0x17ac0c880c90bd9 0x1afc21685b48193) (w 0x17941c085d9024e 0xbc20c8c15b00e2 0x10cc4a185b507be 0x17940c885df042e)) (q (w 0x10c41d585d900e2 0x4c2ea845902b6 0x56c03885eb0842 0x15bc315891a8447) (w 0x250c2da82f106ee 0x88c2f680c90582 0x6441d585df0bb2 0x1c421884330bca))) (q (q (w 0x56c2f585d70b36 0x5ec0b085e08193 0x17ac064815b0a6a 0x1ac07b85d482c3) (w 0xbcc17385b50bbe 0x23ec06481610bb2 0x4ac16040f78bd6 0x16d403585d506aa)) (q (w 0xb7c17885df075e 0x266447d80f7024e 0x3de064815b0bd6 0x17b400989b70ba9) (w 0x4ae2f5842101ee 0x175409582f10d4d 0x108407b85ed0026 0xeb428f412b8bd6)))))) (q (q (q (q (q (w 0x10c407b812b0192 0x14c42f0415b82b6 0x17b4095815b0bca 0x1db2064c0c901ee) (w 0x3242f480f7906e 0x56e0fb83e48257 0x58615f82550941 0x17a40b080f70ba5)) (q (w 0x12fa07bc5eb0192 0x78c2f540ab8156 0x58607b85df03fa 0x2c0dc80c50145) (w 0x291c36281ff0316 0x7c42f640c582c6 0x30c158865f00a2 0x1400384eb0146))) (q (q (w 0x177c2eb859b0576 0x714359840d01ee 0x17ac0de81b9036e 0x17a43b6858909ca) (w 0x1792003c5d30192 0x1624272800702aa 0x17a43b6857f0e4e 0x5f40b185d30192)) (q (w 0x1e2ea81610ba6 0x14607b846d0bbd 0x141c1ff81e30f99 0x17b41f3876d0b0a) (w 0x3242f4837900a2 0x4ac2e9800701ee 0x133c44f40078bd6 0x3242f4876d0b12)))) (q (q (q (w 0x14609585d3039e 0x20405787950b69 0x1c07b85df00a2 0x174c3b685890926) (w 0x3242f485d50256 0x14615c8300800f 0x1782051c1df03a5 0x21b42f6830b0e02)) (q (w 0x161c2a381df0696 0xf5400380510eda 0x17a407b85df0bd6 0x227c52b412b8192) (w 0x4ac2ec822b02c3 0x17a43b68589099e 0x17ac07b85df0192 0x11241eb8a1c8257))) (q (q (w 0x17ac261800703be 0x1e07b85df0256 0x1c2f2829d0ed9 0xcb2003c0c90bd2) (w 0x71c1378989071a 0x207c3d787bd0886 0x3940fb869f03d2 0x3de4d380068193)) (q (w 0x1a064c4810192 0x1e34323412b91ce 0x7dc4e3844d0616 0x31c09541918102) (w 0x1a7a063c00703ce 0xb5401741b988e2 0x1a7c0f489c70322 0x59c1e781b90866))))) (q (q (q (q (w 0x10c2017c69d03ee 0x1a4c0dc869f06aa 0x722017c69d005e 0x7a440f87af0056) (w 0x1a7a015c1f70d3e 0x1a74017802b0676 0xc5c1e480828057 0x1fb43c5882305ba)) (q (w 0x12ac32382ab07da 0x141c2a3839d0a6e 0x13cc27a84b50992 0x18cc2d98ab709e2) (w 0x4bc06183cd0d3a 0x1a7a017c02b0c3e 0xbc00380b51256 0x30c015861f079a))) (q (q (w 0xbe17081268057 0xac06183cd0d3e 0x24c09540838d3a 0x19d432382c70102) (w 0x2424219812705be 0x1a740b380830c3e 0x242425440838056 0x32c323412b8c3e)) (q (w 0x12ac0958287000e 0x20c349812b079a 0xae34e80c30056 0x17440648045047d) (w 0x34c015c69d0056 0x51c00340458d26 0x32649684ae8107 0x1140f4877113e2)))) (q (q (q (w 0x1ecc52a83008197 0x1ac33a828b000e 0x174402280cb0c3e 0x162c00340cb8056) (w 0x187c03586750516 0x4ae01585d1008a 0x21b422483d70ee5 0x51e022812b03d2)) (q (w 0x8ac0a381611485 0xac2158589099e 0xee414d4147808a 0x246c3e3830f080e) (w 0x191c01886c30556 0x144c09186a3028e 0xdf433a8637000e 0x162426781e9008a))) (q (q (w 0x141c2c385470a12 0x4ac15c842b0b0a 0x51e01580cb0ba2 0x4ac0f480b90089) (w 0x1c09183488173 0x4ac15c81470172 0xae01585d10196 0x11601584370089)) (q (w 0xac02280d50c3d 0x58c537402b8d3e 0xac2878606808b 0x66c0ef829e8173) (w 0x197 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1277980),(4,2804112281281264459785),(6,8523522113),(8,139104932921397),(9,8523808833),(11,169329421623301),(15,36574359970396518426009673),(18,1612353544697692167),(21,17047134334),(23,139104932765792),(25,9740205143287027277828),(26,1121466134257213464),(28,110511187370086),(29,9187509990133503410328),(32,2072757),(34,164931911983133),(38,1026937271796539457),(40,1139540462392582240),(41,1860043277261791305),(42,140754199715936),(43,1139516821214535776),(46,125906229338245),(48,869281050014130313),(49,139098757693504),(50,11678236816),(51,14295670941),(52,1022576860198392397031797178374),(53,5704785945),(54,136902687793254),(56,140754200338534),(57,126034243315469935467331590),(58,140204713123997),(59,17181450428),(60,8121000023),(61,16979787800),(62,15705219276),(63,545000431802679316),(65,106113677393948),(66,140212952286124354317389734490543411634182),(67,55529699541000),(69,1531274456545337363),(70,169330495365139),(71,1945614419430506532),(74,436884901539815444),(75,1139547609218162841),(78,13578316908204609044496),(80,1878056575655387141),(81,16980123818),(85,99516071190630),(88,138554371817693),(91,117110136283238),(92,17046683769),(93,136355079848039),(94,77380587539278439732453460),(98,53175367546440452765062868962340208646),(99,12953493532),(100,633902076238744176822373023870),(101,1351218989384957988),(102,117110136414357),(103,139098422247448),(104,136355080077415),(105,139646433435749),(107,1153060607391965337),(108,1062975420436652134),(111,16979845277),(117,12544168813476163264525),(118,35737684910105),(119,9445872502353728020576),(120,16980123751),(121,169330495365125),(122,8523817013),(123,12147957788),(124,15302172804),(125,230911468486764),(126,1351218991197552652),(127,1139531112986681484),(130,7748573753404834224698339352584212),(131,2629685),(132,25234407476),(133,1153058407294640230),(134,972894630453649510),(136,1269912),(137,1148548759480918113),(138,140754602360935),(141,27985223733),(143,1261023840260227089),(147,140754200207456),(150,1261061223655571473),(153,1941692),(154,95668317429913),(157,95668317397088),(158,106113677910112),(159,77380587354569825201979445),(161,88521223381088),(164,3726679187790869241862),(165,1117022465329635509),(166,106113677860960),(167,7084274890716363227233),(168,1630311),(170,195733740101685),(173,106115557138460),(174,9482747976102569623648),(175,9482775008696860360862),(178,12617900164),(180,1612353544966168646),(182,8707908163812768448712),(184,13134536697924534312965),(186,1031434827734229094),(187,15302295717),(189,3383639),(190,1335398),(191,10604380262),(192,11678269543),(193,8120942679),(194,139654017171559),(196,83571407069208),(199,436889299586359321),(201,105563317854232),(203,8633995064186227630132),(206,9372067505061565464729),(208,7379562390438177153088),(212,131403519107230),(214,16040419431),(216,77380661434277895990681629),(218,16913375460),(223,544988886930464797),(235,8523817061),(249,105565196853312),(250,77380587534774841246294213),(253,1139516271525568576),(259,13208400238163494690863),(261,436899746289295392),(263,1612353545167495235),(264,1540287703718486089),(268,140751716917332),(271,8620291507129364670790452436402180),(272,97933912311678348217065497),(274,1153058407294222432),(275,1139536613565079654),(276,24698003566),(278,124830150736484893251608663),(279,66527836250185),(281,14462684238689358585862),(282,138553766961217),(283,140751716122676),(286,1139540462392541280),(287,1121501872479477824),(288,1638599),(289,130857454583910),(291,1121522215592468644),(292,1139497023025258560),(293,140754200109152),(294,545000432876650580),(297,12101528030949210136584),(298,16980025497),(301,12080586871),(302,139104060407989),(304,76774796391834174557765685),(305,544988887534764064),(306,1121524413809811557),(307,1450143),(308,9482766001495859527733),(309,1261054627055640601),(310,12101528036447238037572),(311,15906668763),(313,4464548965584000786461),(314,8121073765),(316,15705260236),(318,11073953910),(319,227056064061513),(320,186922681606164),(321,881506398985921727018633035782),(322,1603446400866689060),(324,436884901539848212),(326,140754468577477),(327,15089873537195483340806),(328,76473745596111278883176545),(329,12544939030731161247764),(330,9150539907251877355541),(331,4648863258642112184326),(332,1783450743219552262),(333,32040223973972566092587012),(334,3088485),(336,140754468831425),(337,139104932954305),(338,16980123829),(339,8449599696438547390597),(342,1153058409375408224),(343,125357210992677),(345,12396644407632368042000),(346,114912724066400),(347,114912455172192),(348,141304224292960),(352,16711581748),(353,1531270607986597908),(355,454910296507842580),(356,139104932790368),(358,1062977070777966805),(360,1044961022195703989),(361,1062975420436349077),(364,9408960984412958433382),(367,136903761928288),(368,141304224751712),(369,136903762026592),(370,119311307055200),(374,141304358510688),(375,119310501748832),(376,136903761535072),(378,1703885830812074789711195846787076),(379,977397680794959969),(380,136903694753888),(381,13135225820142959050855),(382,15237582615369187237914),(384,1153060608667197536),(385,1144053406257627200),(386,127250806195233414371901460),(387,14966546529),(390,176477790969876),(393,954846693886558237),(396,1387164214124322841),(397,32039965719555534158839836),(398,572023679908315220),(399,139103053766752),(400,1053963819376443420),(401,55531847360565),(403,139103053717600),(404,121510330343520),(405,9335169522662313492576),(407,139103053258848),(411,8154442781860312612961),(412,9298154428527721807969),(413,139103523315893),(416,255044967754007788318894530568),(418,3579082728198977789981),(419,292763114984939545),(422,140202699612256),(423,140202699120736),(424,122610177523809),(425,141303955857504),(428,436895897461628957),(430,1121501872478748696),(432,1581237),(435,122610379333728),(436,12617949337),(437,141304359002208),(438,9445732885817342558304),(439,1157564758855516257),(440,1153060608667132000),(441,9445723876418527690848),(444,1139532208202743836),(445,1026937276159164516),(447,1148557009912242329),(448,136903493492838),(450,1153058409174180041),(451,1540199),(453,69825901404213),(457,238069568282677),(459,1153058409106579559),(460,9187509992333331832934),(462,55531847295005),(464,139103590588573),(465,16040927334),(466,131407344418919),(467,136904835899494),(468,1157562006854238272),(469,136904835670118),(471,128108407095399),(472,140203773485158),(473,140203772993638),(477,1153058409174204518),(479,38386973855493776128344084),(480,1245208),(483,1333205142980247605),(485,23891632229),(486,1144030863786180673),(489,8121057360),(492,1031441426146426982),(494,77380587539267444615675968),(498,103915996053532),(502,436899746289295385),(503,486444290462359588),(504,911234490275600574510766096430),(505,15680777423667595968585),(506,10268835942),(507,139102516682848),(508,9445877016946726568089),(509,136904567357542),(510,202317522141261),(513,138552693424193),(516,7969952794534355280005),(517,328791912003870740),(518,974901),(526,4649079440770074804230),(534,55531847360537),(535,1958042),(540,140754200207561),(541,633902076091093647094501589112),(542,136904567234713),(551,207264451928089),(552,1148557009912373350),(553,77380624522828130177056793),(554,139098422157377),(555,109964116033608),(562,77682671442750254937022566),(564,1769972933713297474),(567,1153060607123488864),(569,1139547608412856422),(570,1751958535203815490),(571,1139547610291904614),(572,118790096313830843708096548),(573,1153058408100339814),(574,14351864145614343290884),(576,136902150922336),(578,12544939030727940022292),(579,1072182108264454787998108909574),(580,1139536614101909668),(581,130870905743551643479416838),(582,42041216894582265960621510132289429577),(583,3481897),(584,3514709),(585,3547417),(586,262470491963644302907209203716),(589,544983388029952025),(590,1400935),(593,3088713),(594,1783485382601162818),(595,136899466346592),(596,17181450421),(597,136904567333065),(598,1917082),(602,3449113),(603,14966554779),(604,66525352632340),(605,76775977055518536273961062),(606,8121016421),(607,1081446),(613,2531625),(615,3547433),(617,3416365),(619,9482770505089715839049),(620,3547437),(622,169328347684889),(623,130307900055733),(626,3547445),(627,7969898751338826858598),(629,14647012061241271173124),(635,66528372858912),(636,117110941851801),(638,3252549),(639,959333249003069536),(642,3449161),(643,3481969),(644,3514697),(645,75264081771565232922632200),(646,262472608100405034159400132612),(647,991285),(648,125906229338214),(650,1531277205324603421),(651,76473745600617078876274752),(654,1736892),(656,8117540287062857916569),(657,1121527164468510822),(659,1585320401322909713),(660,1387155418031357977),(662,446468079638844380657880524287791352627206),(663,9298280537555638394905),(665,1612353544697462831),(667,1144039662563557476),(668,77682819084258487620018294),(669,140754602909792),(670,762647535842285814455130685465),(672,4686017983607008895001),(675,3514721),(679,9335083942723179487385),(680,3449189),(686,544994935452770357),(687,24696889424),(688,1736874),(690,292763114984906757),(693,15053110678730052517934),(697,23891599461),(698,19932217424),(701,14295769269),(709,66524815794201),(710,23958159368),(711,15771984004),(712,40135731388436),(713,24698003536),(714,40135731421209),(715,1925332),(721,7416460396481895006304),(724,9335174026812234309833),(725,1144050653250633781),(726,462801633251024664778421683349437343121412),(735,77379369995616730553131104),(739,195719848435785),(749,139104932823233),(762,3726625148993387397149),(763,119857371897885),(766,106113677860966),(774,122610378850401),(775,1117014211676504092),(780,140204443902048),(784,463926293466521653),(785,8449599696438547783828),(787,544988884782784537),(788,9150400301162933714972),(790,60480052568100),(800,136353669611573),(805,8120705086),(807,9187509993982599438484),(808,1135006622772535324),(817,140754468642973),(819,229255087431733),(850,3416373),(851,139104932790465),(852,8121139301),(853,3449141),(856,3416405),(857,3547457),(858,3481957),(860,207264451928093),(862,3383655),(863,140754200207513),(866,20669964338),(867,1153060608868565180),(870,9335169524312118607992),(873,15369412773),(874,175926222757913),(877,3449209),(881,3383679),(883,139102516584601),(884,15369412756),(885,125908377051289),(887,139101174407316),(889,16980418741),(890,3547189),(891,136904768659609),(894,1153060607123488925),(896,12987079838376689066057),(901,1540277),(905,9482581286284998475860),(907,1157564200911634496),(909,977391630326628436),(914,139101174407332),(915,3416421),(921,8121139236),(922,140754467790941),(924,292763115253399572),(925,20737630326),(932,140754468700317),(933,1585320401457192992),(934,1148557009912299708),(943,202317388062737),(946,25233973369),(949,25233924183),(952,1153060607593291957),(954,66527232286773),(955,14295580828),(961,66524010659860),(963,10330613570577740537876),(966,32644723786275776908001300),(968,195719982784565),(969,102762421346442267177951261),(976,1585320401322975264),(977,1445699465750544392),(978,141303955308640),(979,8120705056),(980,35736544083976),(983,139104932921537),(985,66526963572765),(987,140754200109209),(990,117110606307481),(995,1477234008990973960),(998,139102986403949),(1000,128654538719386),(1003,162734499340296),(1011,12618104424505784590406),(1012,16040419490),(1014,202317388062793),(1015,10367534088020512284680),(1016,13873554891424628776996),(1017,8523669605),(1018,2531364),(1024,25233924199),(1027,1697907642758242329),(1032,1612420066157846626),(1034,1612353545167495269),(1039,1157564209166270528),(1040,1351139264255205393),(1041,162732620152857),(1042,2576128492272046993798200480104454),(1043,8117414157133615890445),(1048,1157562007659987028),(1050,572013784035156041),(1051,3088437),(1053,2531381),(1055,3023201),(1059,2629668),(1062,1053962173263806516),(1063,9335119980317432512564),(1071,162732620292121),(1072,153933305774087),(1073,454910296172437529),(1074,1053962173263904832),(1075,9924726655810712150020),(1078,1139539913710731452),(1080,202318663213157),(1081,1531277205727518740),(1090,105561103065152),(1092,186922681524244),(1094,55531041890329),(1096,186923151433795),(1100,1139514621720789020),(1101,153933775577095),(1102,1333085283125764117),(1103,2424997),(1107,195720318328867),(1109,66526963572761),(1113,138554170360012),(1114,742845025622721724140300140548),(1115,90679324115091673860669444),(1162,13221798050),(1164,24696963173),(1165,202317522280521),(1166,1153058409174081689),(1168,1603340847884836917),(1169,10330613570576935264281),(1174,1153060608600219836),(1175,19864657928),(1179,314470320990737138909272211462),(1180,136904768659655),(1181,202317052379183),(1183,207996898847158477818741964804),(1184,19865051189),(1185,454910296507981849),(1186,13135468948546837192740),(1190,2150175607069896720337866078683142),(1191,140204444418241),(1192,972865490711117833),(1193,1148554808472903833),(1195,175928370536465),(1201,175928370536473),(1206,1603340847750348853),(1208,13135468944696331903012),(1219,1387164214124290067),(1224,1026937276964839561),(1226,9372085521654668328988),(1229,194071721918551),(1231,1157562007659642944),(1234,16980025498),(1235,12147990681),(1242,1540248),(1243,16980123800),(1248,1144042962843959422),(1254,3547172),(1257,1117021365079736440),(1262,14698381469),(1263,66525352722457),(1264,55531847458889),(1266,572016533216993316),(1269,9298185950417786413081),(1271,16912425079),(1272,140754468577468),(1274,136903761911961),(1275,292763115253375001),(1278,3088420),(1280,572016533216993333),(1286,1736859),(1293,66525352861721),(1295,117110136389781),(1296,164933992357930),(1298,545000430460182553),(1303,36574359961388218787110948),(1304,66527702081637),(1306,1153027620096680089),(1307,8121139253),(1309,117110941851805),(1313,9372085528807870210174),(1315,20669964308),(1316,1153060607526142109),(1317,28253659189),(1320,16979828890),(1332,545000432607961117),(1334,106114550341785),(1371,175928370536477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20843eb84d70065 0x136426784970d7e 0x6dc2ab847d0ba2 0x554044809b0122) (w 0x16cc52386c5079e 0xac303816b0c66 0xac1e3860681ab 0x1a4c06a84e1091e)) (q (w 0x1edc163864681ab 0x17444a184528257 0xac303816b0256 0x19d434e802b0876) (w 0x1e9409487388257 0x19d404f812b04d2 0x181c349816b01aa 0xc3206ac69d0056))) (q (q (w 0x9a43d28ab7062a 0x181c33a809f0d3a 0x32422241478056 0x32606a814713e2) (w 0x556222892d1485 0x290c2d487a10c8d 0x13d42a381290616 0xd1c2e84161956e)) (q (w 0x1e9409481610a72 0x3540648155103e 0x1a740158607081a 0x137430340c98d3e) (w 0x5c14d40d58056 0xaac3f6824f0772 0x191c340891b0476 0x3542e883fb087a)))) (q (q (q (w 0x13cc35285050a0e 0xc5c18784ef09e2 0x181c15f82c9156e 0x10ca00bc37d0056) (w 0x5e34e8017028e 0x5c0ce80ed0ba1 0x1a740fb802b0c0e 0x2adc03984ee802f)) (q (w 0x10cc26b87a5062a 0x5ac4fb85d1033a 0x1a7c2d980170d26 0x1a74015860703ee) (w 0x1c9c04f8282802f 0x4a427787390d4a 0x10cc26b87a5156e 0x5ac4fb85d1033a))) (q (q (w 0xac30381f70b66 0x191c094820a80e7 0x5c219843d0f4a 0x1ce34e80730d26) (w 0x174404882890591 0xac303869f00e6 0x82c32340738d3a 0xf3409082e304c2)) (q (w 0x5c039819d0ba2 0x394015860703ee 0x32434f83030d3a 0x1edc2e840178172) (w 0x4ac4f080990c8e 0x270419783d50d26 0x27c437e8a49088a 0x7ac40f80630886))))) (q (q (q (q (w 0x108430f802b0c0e 0x16ac00b80070d3e 0x1ce0158607081a 0xf24293894d0d01) (w 0xc2c49d835b07a2 0x191c29c82ab0fda 0x67421e84bb0866 0x15e42c484250d3a)) (q (w 0x18cc2d986f50a96 0x181c15f81f7081a 0x1e9434e40b98056 0x26542c48445084a) (w 0x181c20680b90dea 0x2e600381e50056 0xeac37a855705f5 0x10cc26b80110c8e))) (q (q (w 0x1a4c069869d033a 0x181c03981f70172 0x14e205cc0170056 0x1a740ce843303ca) (w 0x181c0fb840d01a6 0x19d419980730056 0x32600b80070172 0x6741fd848d0591)) (q (w 0x1a040158607081a 0x1a7206ac54f0c8e 0x32434980d50e66 0x181c0b181f7081a) (w 0x2e433a80730056 0x2e634f8017000e 0xccc34e82e10e91 0x16cc34f80d30292)))) (q (q (q (w 0x17440358675000e 0x181c03980170172 0xe8433a402b8056 0x1a4c34f85d100d6) (w 0x1c03980b90056 0xca40034017802e 0x1ce17080548057 0xf205cc0a9000d)) (q (w 0x6c37b825700c2 0xb5c054814101b6 0xd4c35f401b8152 0xb0427c835c807b) (w 0x18621080130186 0x18e4334883500a9 0x1844031829080ab 0x10cc17884210026))) (q (q (w 0x267c33980550976 0x1edc00b84210026 0x5c2108013133e 0x2a63f9801680ab) (w 0xbac21983810751 0x5c21080130152 0x145c29b40a980aa 0x5c21080130c3a)) (q (w 0x191421e86908193 0xbac05480c9012e 0x20d433f409780aa 0x5c34883fb0153) (w 0x15417580c9007a 0xbac06486a7012e 0x3a41b140c980aa 0x184c0cf83430e02)))))) (q (q (q (q (q (w 0x15e42bb84d90a8e 0x18c1e7855f000e 0x108400982ab02d6 0x104c07381c280c7) (w 0x151c1c1870106c6 0x15bc2bb84e50e4e 0x34e1a182ab0af2 0x1a9c35f806305c1)) (q (w 0x25c02a82eb002e 0x34c2af40638192 0x19fc155816b079e 0x18c30e803d0192) (w 0x15400b84210026 0x1c02064c007012e 0xc2c33f83431336 0x4c30e82eb0036))) (q (q (w 0x187401e80c90842 0x4c206809700c6 0x6e02a80170842 0x18201ec0a90c89) (w 0x6e00b80550036 0xafc02ac03d0975 0x1a4417c80170036 0x108400b80130c3a)) (q (w 0x17bc134843280c3 0xafc00b8013047e 0x1a9c03084210036 0x1a9c348406180c2) (w 0x14da031c061087a 0x10840308063087a 0x4c11f819c80c3 0x1a42031c0170842)))) (q (q (q (w 0xbcc15f801700aa 0x15600d806105e2 0xbcc15f80f10975 0xd6a04bc0630036) (w 0xf141858407107e 0xaac1a182a30bb6 0x15404b863f0cf2 0x18c17882f3002e)) (q (w 0x2784322405580c2 0x1843f9806c80c3 0x4c240861c80c3 0x1a031c0170842) (w 0x18402a40978286 0x18600b80630036 0x18e00381dd03a5 0x30c1ae89a70521))) (q (q (w 0x3260dd83f88153 0x3240ef8a350521 0x154039837d057e 0xb02064c0610036) (w 0x108400980c90152 0x184039837d057e 0x15600b801b00aa 0x9a4238823f0581)) (q (w 0x1084009806100aa 0x6e00d82bf002e 0x253a02ac2e10449 0x2642030c01b05e6) (w 0x2a612c825f03ea 0x186a05ac0b5000d 0x24bc30240c98026 0x356072832081a7))))) (q (q (q (q (w 0x25c2073c2c10c05 0x2002074c16b042e 0x13da095c48b0b12 0x7940034143882a) (w 0x55639d8528828f 0x58604980910bf1 0x18720c8c53b002d 0x10241fa419d8806)) (q (w 0x35400341b98bfa 0x70e192800681ab 0x1a0e3c9dd000d 0x19c00341c99476) (w 0x7760ee800680cf 0x1a0f3c0bf06a1 0xc2407141038206 0x38e05f849d03b2))) (q (q (w 0x7c6347874d0a6d 0x24404c8249000d 0x7f6379867283eb 0x10540fe8a370bf1) (w 0xe4c33641fd8026 0x7f420a84250b12 0xdba111c5f90026 0x112c009842103ee)) (q (w 0x19b418e82230432 0x7120fec01303fa 0x10ca0b0c1bb02c2 0x88e17981fd1062) (w 0x8960e282f50379 0x19b411fc29d0855 0x16940a485c28493 0xc8c31c424f8cda)))) (q (q (q (w 0x8dc336824f0446 0x7f400b867308c6 0x1cc128c2490ce2 0x95e12486710ce6) (w 0x96600383790e91 0x18e412b85c30b2a 0x118c11b825100aa 0x19c40fe80170ce6)) (q (w 0x58412c42518492 0x1c4c33980730b86 0x155c272816f03fa 0x19c4128866d0f22) (w 0x88c31c41618492 0x9440b0824f0c42 0x58633682490ce2 0x7f40b08831046d))) (q (q (w 0x2f20b0c2490ce2 0x19cc0b0800703ca 0x18e205ec1fd1062 0x27dc0d885c3123a) (w 0x19cc0b08163017a 0x7f44188237002e 0x4540fe84a7017b 0x7f405e8713002e)) (q (w 0x1c4c0b080710842 0x2f621081fd017a 0x190208ac45b002d 0x78400341b1817a) (w 0x283424d81d503c3 0x170c05e86710cd2 0x5840d885f90a22 0x8dc1b5867282c3))))))) (q (q (q (q (q (q (w 0x162437a81fd002e 0x19c40b08417084a 0x6dc06241b1817a 0x1acc27284cf0d8a) (w 0x109427b85890252 0x105c31285a50bf2 0x2f433881610362 0x3144d380e2818b)) (q (w 0x5840d888ab0b86 0x13da062c0bd0ce2 0x117400b40e3882e 0x29443f4811282c3) (w 0x18140f2800303a6 0x6c600680168227 0x163c089c0c50226 0x65c30281e503a6))) (q (q (w 0x194025860503ca 0x65e0f281648097 0x18140cb80df0095 0x3fc15e404b8226) (w 0x1ac2db81350096 0x7940b280c50c0a 0x422025c1130c0a 0x12e02580070d72)) (q (w 0xa640d188b51441 0x255c275811d093e 0x1b140fc81ff02c6 0x6fc2d8863101e6) (w 0x162426c84e50d66 0x314025840d084e 0x8cc0d188b681bf 0x127c27b81f90262)))) (q (q (q (w 0x6f40db84eb0002 0x1acc0df8163081a 0x139404680f309b2 0x23620684270b12) (w 0x68c0f288270331 0x58c4ab8297022e 0x20418581f903fe 0x1c04688891122)) (q (w 0x162426c86b3037e 0x1034213857f0d62 0x24ba046c1b10896 0x47427b40238046) (w 0x16242678023011a 0x12c062840d084e 0xdac00b402381be 0x33c01185cc8097))) (q (q (w 0x5a046c0c500d6 0x58c44e40df869a 0x139426787a7148e 0x3ce20684270b12) (w 0xaac01883410a15 0xb5c322824105c6 0x1ac062867f0c9e 0xeec11d808481ff)) (q (w 0x4c205812f0f4a 0x1e92042c37d01e6 0x2143228385012a 0x19fc31885b1059e) (w 0x3fc040806b018a 0x25607980130d36 0x1f9c0cf850d06c9 0xedc0bd84d30a8e))))) (q (q (q (q (w 0x13b427784f50aca 0x258c4fb83c50162 0x56433f838f025e 0x91c1d682390f4a) (w 0x30c206803b070a 0x1a6c318806b018a 0x25418580f30026 0x244042867e8163)) (q (w 0xfb41718329000e 0x25418580b10c8a 0x1ac06286310b62 0x1e8a042c0f30d36) (w 0x24601889630556 0x24404ac7a5024d 0x214109822b0c8a 0x1a6c009806b018a))) (q (q (w 0x52404a408581e6 0x1a6c2d880850d22 0x3cc009806b018a 0x4bc08381fe810b) (w 0x3b433180068123 0x1ac062809106d6 0x3cc0098017010a 0x118c35f807b010b)) (q (w 0x2142108035002e 0xd403a80168123 0x1a03ac0850842 0x24405e807506b2) (w 0x1d6042807b00e6 0x129a048c0850b9e 0x2440428421006a 0x101415586448163)))) (q (q (q (w 0xe6c20986c4817b 0x15b42bc86bd09ca 0x3840af83e1017a 0x10cc1fd849d03b2) (w 0x2c405f843d081a 0xd400b80750122 0x12b2058c0850842 0x2c41758597141a)) (q (w 0x12dc23040b18122 0x19424e81af03b2 0x74a05ec0bf07ea 0x6040f785230fd2) (w 0x16c21e82410006 0x1ddc2b04003817a 0x7dc001800502ae 0x108401a80170376))) (q (q (w 0x2c403a8091010a 0xd617285208007 0x6a03ac0c50c21 0x34062409192a6) (w 0x13602680c4801b 0x6a058c0c5133d 0xb6400d40bd86fe 0x3b630c801a81c3)) (q (w 0x7a00dc4510035 0x50c009401f883e 0x3fe042853c81e7 0x1a2083c12b0025) (w 0x11ac00b40698836 0x4ae23180168227 0x5a098c467002d 0xec400b41358766)))))) (q (q (q (q (q (w 0x52617680168287 0x5a0abc34f002d 0x118400b415f88be 0x5962258184802f) (w 0x1a0c0c44b06dd 0x29c0034185866a 0x65e0f58006814f 0x1a0ccc1ed000d)) (q (w 0x50400341a38666 0x5160a280068283 0x1a059c0b3000d 0x12400340a5814a) (w 0x4de09b80068093 0x1a0d8c32f000d 0x39419c40078202 0x6fe07283368203))) (q (q (w 0x57a072c0e5029d 0x294002414f87c2 0xaac2ba818683cb 0x182c2dc81eb8062) (w 0xc42c685c683db 0x7f60e1886483df 0x88e38581e30c39 0xf72115c3e50e15)) (q (w 0x3fc242423385c2 0x155c2aa84e50922 0xd5c20342378132 0x124428382db058a) (w 0x136c27184e102f6 0x15420986130382 0x9a411b89210706 0x5ac20682bf0c3a)))) (q (q (q (w 0x17bc4a1860b0132 0x16e202ac3cf0446 0x36a11bc05501da 0xeba01bc037014a) (w 0x9a4219801105e6 0xdf411185ef057e 0x29630e80550b72 0x12443c98147027d)) (q (w 0x182c10b85c70aaa 0x29430e82690216 0xafc02a85b9046e 0x187202ac2230bde) (w 0xe9c11185ef0022 0x17ba052c0550c2e 0x185c1d682230022 0x14b2085c61d00aa))) (q (q (w 0x156c28181690a66 0xf8408a413f8476 0x14540a3838682d3 0x85409f42378d62) (w 0x14ac281821104da 0x18242cf8613046e 0x88c30e85ef081a 0x296085860b014a)) (q (w 0x58c42f84cb01fd 0x8cc07685b9027f 0x42c305861d014a 0x15430b82230bde) (w 0x2960c281fc80ab 0x42e2ad840d1029 0xf841f3881f0229 0x1d2085c6670216))))) (q (q (q (q (w 0x10e403a41858576 0x57a0fec81f00aa 0xe7c10883e1067a 0x94c280817b0d7a) (w 0xc4038823b110a 0x1c630982ab0b72 0x185c15783cf03d9 0x7f4305802f00e2)) (q (w 0x15403a881f017a 0x1d2c091819880e3 0x157c2bb85470e16 0x1d401782ab0686) (w 0xbe1ae807100aa 0xe0430b87f300e1 0x7b602a80750c16 0x184c0f6802f0c2d))) (q (q (w 0x184c41a8398805f 0x145c17382e30c16 0x1c402a8075005e 0x17bc1d38010805f) (w 0xb8423741ed805e 0x2f42dc842d027e 0x15403a83ab0c16 0x7b430b802f0bde)) (q (w 0x4601785ef0022 0x42e28b810b0c2d 0xbc2f7801105c6 0x1d209fc05500ea) (w 0xbc2f780550216 0xb9c0d0402f8022 0x1c4008813f005e 0x752008c05500ea)))) (q (q (q (w 0x6b40e9402f860e 0xac16b4055802e 0x50c08a402b8172 0x46008861c80e3) (w 0x1f1a085c3bd0229 0x186a005c0150016 0x137200ac0110a1e 0x121c2bf413f8e76)) (q (w 0x51c3e641a18b12 0x162c30283ff0346 0x65c22341ed818a 0x1bbc00e831283fb) (w 0xbfc0b041cb8396 0x85603580c48423 0x88e35585511289 0x732013c0270b45))) (q (q (w 0x604222423383c2 0x66405a81cc846f 0x3ca120c04d0473 0x90412a81890242) (w 0x51c11b4189846a 0x4a407942358346 0x4c0fb8421046a 0xafc18e40f3809a)) (q (w 0x28dc02685ff0026 0x4c0c4841501e6 0x8d60a3844481e7 0x122c11281710341) (w 0x1394042816b0eea 0x10942bf87270b12 0x1a443028013082a 0x62407985b10c62)))))))) (q (q (q (q (q (q (q (w 0x1812026c04d057e 0x4d40d940f38a1e 0x10aa0b8c1150412 0x62601887c70946) (w 0x7320d0c12304c5 0x2d41bd41b3814e 0xdc07c40b5814e 0x7dc05a8232806f)) (q (w 0x3e60f087bc816b 0x13c436d876b0cf1 0x78605a812903fe 0x7860f083270d21) (w 0xd4119c1531229 0xb9211bc0af039e 0x8cc16b42418f66 0x2d405781cf0482))) (q (q (w 0x126c05a41e183c2 0x78633c81e10b92 0x7dc0f0825506f5 0xe5c1d141e18d22) (w 0x1a440958431022a 0x8ce0f0868f0026 0x18fc3f687350415 0x1a44095843305ce)) (q (w 0x4840f0868f0026 0x13cc2838095016a 0x17241bd812103fe 0x4c05a81f70466) (w 0x9e205ac1e10d1e 0x137c13c410b8216 0x7a422189f104de 0x27c413781be83c3)))) (q (q (q (w 0x11c40f487710886 0x5e400e86ee837f 0x7de0f48076803b 0x1da034c0690809) (w 0x185a03bc1e90262 0x2d634880b50676 0x10ca0fec1b103f9 0x69c10140d781ae)) (q (w 0x10020d3c20514da 0x77c0d3420b82d2 0x10340aa41a7936e 0x2d407a85fe82ab) (w 0x69c23881310d1e 0x21407685c8834f 0x69c30b80b50bfe 0xd142ff42338d1e))) (q (q (w 0x69c30b8315016a 0x91e2068a688483 0x17fa02ac30700a9 0x8ce05a82330a1e) (w 0x8d60d8804b0469 0x4540f881c30d8d 0x904026812b028e 0x2142e480bd018a)) (q (w 0x69c30b80b50bfe 0x17fa026c68f0466 0x2d40268233048e 0x3f205ec1a70c2e) (w 0x68c0a38103007e 0x13dc08b84d90172 0x19e43b58589081a 0x8cc01180850b92))))) (q (q (q (q (w 0x2d42ff81a70c2e 0x812026c0bd009a 0x20e041814903ba 0x1eda05ac7a50d7d) (w 0x13434840bd8226 0x316008861a809b 0x3a432180730c89 0x5ac4e685570fea)) (q (w 0x3a60cc844480e7 0x3b434d804b0362 0x2044a840fd81ce 0x139426781c50316) (w 0x50c1e1410382ce 0x63408185570f22 0xf3c11184d51442 0x25c0d880d5036a))) (q (q (w 0x356026816701fa 0x1940a181ab0785 0x55c06f87911166 0xdb42ab82b5056e) (w 0x6d43d2810306e6 0x3f404b804d0d36 0x1cc11a82ef01aa 0x23a039c04d01fa)) (q (w 0x84c0b38103079e 0x1cc03a82e50056 0xae07e804d012e 0x932039c23f0099) (w 0x1cc015408f93de 0x25e0b482748057 0x33c074808501cd 0x173a06ac04b0362)))) (q (q (q (w 0x25434d40cf819e 0xac06280d50806 0x73a015c04d047e 0x542f74037806e) (w 0x13c03783f081ab 0xce24c85670066 0x11e400083110115 0xe24453800f0066)) (q (w 0x1c9c283818b0796 0x15fc2c284cf0d62 0x10a45178a310b12 0x3e1e781670832) (w 0x13406280790c25 0x1be06f82bc809f 0x10bc08a407982c2 0x85c07582c681fb))) (q (q (w 0x155426c8491033e 0xf3c0b385c70aae 0x1be037815e81d7 0x4ec032832b0b7d) (w 0x19617781350286 0x5442a880fb0151 0xf84032857301a2 0x3b41e780bf00de)) (q (w 0x3ac32182ef009a 0xac34d80ed009a 0x132032c0ed00ea 0x1a6a032c065012e) (w 0x1ac007406f81da 0x1bc33f86310b62 0x13c01580650096 0x33a007c04d00ea)))))) (q (q (q (q (q (w 0x13c03a800f00d6 0x15c40b483fe801f 0x12c18083c50446 0x1960b580b50d36) (w 0x39a037c28d0215 0x196026800f00ca 0xc9c180806f0069 0x3b434d82bb0096)) (q (w 0x8da01ac00f00ca 0x37c0a74065864e 0x96c27f406f87fe 0x25e0268035001e) (w 0x25c03282bf011d 0xd6007804d006a 0xc4014821f09e5 0x59c04381ff005a))) (q (q (w 0x3c02682bf079e 0x13c01a80cf0242 0x5bc2fa400f8056 0xd6041800e8057) (w 0x49a027c0ed019d 0x1912032c00f0292 0x33c29789eb055a 0x524073867301da)) (q (w 0x33a041c035001e 0x86407684310a5e 0xd400781490106 0x17da01ac0650d36) (w 0x82413380fd0322 0x74a032c149029a 0xd434d408383b6 0x21e06f884c806b)))) (q (q (q (w 0xd419e81830cfd 0xd6007814902c2 0x814101813d0351 0x27c41de83da811f) (w 0x165432140978886 0x23c08a40a981ce 0x3c0ef800f0292 0xcfc252400f806a)) (q (w 0xb6c0de894509d6 0x5ec35287270142 0x19fc4a084c5098e 0x18c42d8816b081a) (w 0xd603a800f009a 0x1acc55b80a7006d 0xbcc03685730aae 0x67434d89e10c8a))) (q (q (w 0x3c026803501ce 0x13411f861d00ea 0x5c18381d8806b 0x1b431683e1093a) (w 0x1a6c0b389e10c8a 0x3c026819d0f4e 0x187401a811700ea 0x246408e841c806b)) (q (w 0x15c44ab81f903fe 0x16c41e7822309e2 0x134007860502d6 0x9c402d87d0806f) (w 0xaec08080e50bee 0x245400c82d701b6 0x73c07c815302f2 0x3c34d82eb017e))))) (q (q (q (q (w 0xd430e8037015e 0x27f43b540198b9e 0x640e781590cfe 0xd42e78037015e) (w 0x219c02340198c3a 0x1c9c0cf8389050a 0x13bc016802909a6 0xf3c0f589630f52)) (q (w 0x1340b3812f00d6 0xe7400c861d001e 0x66007804d0c3a 0x17bc20686a90189) (w 0xa444c81b28053 0xa62dc8019009a 0x1c9c2bf876b0c25 0xcc0c3402d818a))) (q (q (w 0x1ac4283808b0002 0x15fc2c2821d099e 0x1fc445383890b12 0x12f44f0802d0796) (w 0x314304859f079e 0x3c01482af062a 0x1b9c03a4001809a 0x642dc80d50002)) (q (w 0x1f5c08d84c68003 0x47415481a50012 0x7fc2af8919033e 0x13c42b884d503f2) (w 0x260b383cf0446 0x2014c0970229 0x39c026800f0012 0x2412d86a88013)))) (q (q (q (w 0xe740264009809a 0x60008009001e 0x1ec05f860d02c1 0x582004c00f0032) (w 0x24220826f03ce 0x26007801900f6 0x972016c43f06d1 0x2401682bd04de)) (q (w 0x1b9c00c807b0002 0x600c800100f6 0x39a004c0551349 0x1ac03a80850472) (w 0x64026839d018a 0x8fc00080c5001e 0x149c4a64001809a 0xf3c2ae401986b6))) (q (q (w 0x4541f08814805b 0x1af405e869b0262 0x39c20687910a9a 0xce000804d097a) (w 0x4019813103c1 0x12f400080610d36 0xebc3d74033809a 0x15c410540358002)) (q (w 0xf3c3c882ab0aa2 0x3c09880350c86 0x13407380330002 0xde0898430806b) (w 0x401a83af0d36 0x12f402640338066 0xce00080770066 0xd60008113072d))))))) (q (q (q (q (q (q (w 0xcc01a84bd0d35 0x43c0d44033809a 0x4540b082050406 0x6b4031403583ba) (w 0x11e0008131022a 0x15635e88110229 0x155c27284dd00f5 0xcc02680470f22)) (q (w 0x44c01a404781ce 0x13742e740358d36 0xd43c8855709ca 0x402680e7008e) (w 0x22c2d640338066 0x15f2023c3150126 0x4098842300aa 0xcc20b804d06ea))) (q (q (w 0x154016860480ab 0x20a016c04d0066 0xb40008033893a 0x1563078444805b) (w 0x409881970051 0x10c41d181148053 0x4014803480b7 0x63405180008053)) (q (w 0xf3c11184d50336 0xd6073804d02de 0x1e3432240618d36 0xf3c3398315013e) (w 0x4007809101c2 0x18e026816f005a 0x19cc45383cb008d 0x138423d84910d6a)))) (q (q (q (w 0xc64021864509c6 0x173c022819f031e 0x88c26a85b10c62 0xd403183cf02de) (w 0x39c01480610226 0xb4000800f009a 0x4c434d400f80e6 0x7dc00040298226)) (q (w 0x16c34d400f801e 0xb40008029001e 0x1c6c273400180e6 0x3e33880b90282) (w 0x15a014c353024d 0x4cc0fe402d832e 0x201ac1970572 0x10e02680e70716))) (q (q (w 0x82023c17d03c9 0x84c25f83f50092 0xb6c29587270712 0x19f41a180470072) (w 0x5bc20683cf01c2 0x134021817701ce 0xf040008013018a 0x15c443884948043)) (q (w 0x3742a6855105fa 0x104c0db81d50706 0x86c41d81c1130e 0xa540cb8863043a) (w 0x18bc2d7869b0ce2 0x5bc00980c5079e 0x4061804d01ce 0x21cc49b89188073))))) (q (q (q (q (w 0x15c4082812d10c2 0x154437184930922 0xe0c2a685570aaa 0x20ec0e084110826) (w 0x264431820d0436 0x39c0b7840d079e 0x10e0008021009a 0x10c05882650861)) (q (w 0x402680210072 0x1bbc0be86288043 0x314010869b0fe6 0xe602680010026) (w 0x1ebc0e6817d0ca1 0x1340ad87f30756 0x4c06280210072 0xafc00740218002))) (q (q (w 0xe605984be801f 0xfc01c8111000d 0x3c11184d5033e 0x1a6c30781970fe6) (w 0x400980c5079e 0x39c0b78021057e 0xe2c1c04007809a 0x400380e7009a)) (q (w 0x31401081c90042 0x312003c0010026 0x3e0008013006a 0x312010c0070d36) (w 0xb7c000801305f2 0xfe1a9824a8073 0x4c06280070042 0x1aac18240078002)))) (q (q (q (w 0x8426a80ca8043 0x3141e78671013e 0x59c34d80010026 0x10e00380e7009a) (w 0x2242af82a9127d 0x15bc453896d0136 0x135426985510042 0x77c0e9818d0336)) (q (w 0x400980c5079e 0xafc02681670d36 0x1c2d780e70086 0x31402183f7048a) (w 0x10e34d80010026 0x279437780ab0395 0x1340b38007079e 0x31434d804303d2))) (q (q (w 0x132023c0010026 0x1bba024c0010fe6 0x10c0238049016e 0x400980c50d36) (w 0x11e1df867e8087 0xd7a02bc0b10431 0x18c42e788250246 0x1141f584730b62)) (q (w 0x13541ff875f10e2 0x27c01085430ae2 0x1fcc0708167079e 0x400980c5009a) (w 0x8600383150086 0xf040918093008d 0x8407381bf008b 0x1fcc0708007062a)))))) (q (q (q (q (q (w 0x400980c5009a 0x2c421840078086 0x1343f983ab000e 0x10c01c80430002) (w 0x1c1c08042800f 0xb406240078092 0x190c00089e10026 0x33c015804d000e)) (q (w 0x19c44f0869b1286 0x860038643009a 0xae401081f701cd 0x314026869b13c2) (w 0x1c32180010026 0x65c02a40218ce2 0x103c116867c8057 0xed40b38a010706))) (q (q (w 0x101c2b787270ada 0x1c32182ab0002 0x1bba016c04d079e 0xb40738725019a) (w 0x840008013018a 0x8434d83f70d36 0x860008013018a 0x400980d70189)) (q (w 0x22342de402d8042 0x19141d48639005a 0x39c01080070026 0xfba016c04d0002) (w 0x59c1e7802d0556 0x115a016c04d01ce 0x3140168091000e 0xb601080010026)))) (q (q (q (w 0x157c2b88a4b0099 0x134073802d0556 0x19141d481f6805b 0x134003805713c2) (w 0xb40008013018a 0x5f400e40398042 0xf3c32289e50e4a 0xb40268167000e)) (q (w 0x760008013018a 0x2440b3882300f5 0x133c0108013018a 0x4155855f0af2) (w 0x208c2e7402d809a 0x157c2bc84cf005a 0xe4048801d0556 0x840008013018a))) (q (q (w 0x13a00ec04d02ce 0x74010800f0b2a 0x191407689b6801f 0x314010801d000e) (w 0x13a003c0010026 0x74003800f13d6 0x741a981270042 0x400980c50042)) (q (w 0x15c0f78006801f 0x3b421980cf05c6 0x741a9800f01ce 0x840008013018a) (w 0x822003c04d02ce 0x75c000400f84ce 0x312000c04d000e 0x5140bf40078026))))) (q (q (q (q (w 0x200ec201026e 0x9f41ec402186fa 0x5240c8402d8002 0x10e36980008073) (w 0x2024c3ad0001 0xe44000404d872a 0x1561188000809f 0x202bc3d70001)) (q (w 0xf54000405b82e6 0x18e1f9800080c3 0x882039c84f0001 0x21b400040218042) (w 0x20e366800080ef 0x2044c2a70001 0x5b4000403b8076 0x23e16680008117))) (q (q (w 0x2048c4890001 0x188c0004097874e 0x26e37580008133 0x204fc4770001) (w 0x17400040a1844e 0x6e00d800080bb 0x2051c2d10001 0x24b400040a78296)) (q (w 0x2be06c80008157 0x2058c4ab0001 0x1ba400040b382ea 0x2de0ae8000816b) (w 0x2001c0030001 0x3bc00040bd85a6 0x621e8000817f 0x18140be8a1f0169)))) (q (q (q (w 0x30613380c0816b 0x28e04b80a30869 0x44001c0030581 0x16dc0c485f2818b) (w 0x84c2c9804c8197 0x9e2066c2ab0312 0xaec05080d180c2 0xaec04140a1815e)) (q (w 0xb432240d5815e 0x173c05a840d1436 0x564026402d8d36 0x17cc065821313be) (w 0x17ba026c07b054a 0x2bc02680a71156 0x18403e404d80f6 0xb402680af80ae))) (q (q (w 0x17bc2c58146809b 0x2bc053823d00a2 0x32e016807b009a 0x35e0d181970891) (w 0x4ca06cc0510a82 0x162427284dd032e 0x21400a80d90eca 0x32e016807b0196)) (q (w 0x190c07381f50b21 0x4c06480d5054a 0x4e016807b0196 0x29c065c05701a1) (w 0x2bc18040d18576 0x20c05340d98096 0x13407380a78576 0x136009802d01b2))))))))) (q (q (q (q (q (q (q (w 0x35c220830b0341 0x4c4038807c81af 0x35c02b8013005a 0x1ec0988161067a) (w 0x9e203ec013005a 0xc040c880d780ae 0x21400a813100e2 0x354054802a81b7)) (q (w 0x5409880db00fa 0x1ec02681bb010a 0x4e15f8013005a 0x90c23283bd011d) (w 0x25c2188939086a 0x4e00980a3018a 0xae05a850f0d35 0x1dc06b402d8142))) (q (q (w 0x604220404d8892 0x77c02640778196 0x1de01582bb00ee 0x4c03b82cb0219) (w 0x23e11785f280fb 0x1f40d182470029 0x17ca050c02b00ee 0x1f405085ef04e6)) (q (w 0xac03b830b0346 0x1640b84077805a 0x4c40b08351021e 0x15aa02cc02b0576) (w 0x6941e9828f0792 0x23c155864b0f4e 0x1f62f7859d0be6 0x4a415d81470099)))) (q (q (q (w 0x96c03e801509ee 0x1dc02c802d0056 0x5c21f802e802b 0xaec13c8143022a) (w 0x1dc00a802b0662 0x5e068802a802b 0xc9c1728089097d 0xac0098017002a)) (q (w 0x112416581b8802b 0x20c00981df097e 0x32400a802b0576 0x211c55b402d802a) (w 0x186c0a3802f82c6 0x5c073802d00b2 0x5415d80830892 0x186c017860f0056))) (q (q (w 0xafc073802d00b2 0x12a00bc015002e 0x5c05f80510192 0xac00a82bb0106) (w 0x5404b86f6802b 0x2ac05240138026 0x111418f8072802b 0x5e15c81df0542)) (q (w 0x21a015c05706e1 0x8a2016c16100e2 0x12fa028c5850a0e 0x31c0ce40578166) (w 0x3dc00980f300b3 0x524254407781e6 0x15c25c864480fb 0x4c33985cf0126))))) (q (q (q (q (w 0x12fa02bc07701e6 0x76c1b4405d80ba 0x3cc02e805680ef 0x4c0a3851c80af) (w 0x4c0ef851c810f 0xb2051c0570143 0x8c006804b0056 0x28c28780130bde)) (q (w 0x54074400d80ae 0x10402b40158332 0x8e34d800d801a 0x21c011402d8142) (w 0x19c4016861b06b2 0x10600680e70026 0x110c222831f0105 0x58406f89d280af))) (q (q (w 0x324025802b00e2 0x340118041005a 0x1ac02e85cc8047 0x34338802d0c36) (w 0x72006c0230026 0x31407081dd0182 0xbdc21a401d801a 0x25c21883530026)) (q (w 0x8e00e800d018a 0x119413883bd0115 0x8c016c9f50486 0x3142188435003a) (w 0x7600680970026 0x7402e801300b2 0x8e0098672803b 0x1b401183150089)))) (q (q (q (w 0x10c408980b7003a 0x8e0068097086a 0xaac3d080630a89 0xc542e786450246) (w 0x2dc009801d0ce6 0x3404b84350862 0x10d4011802d0046 0x3404b80130862)) (q (w 0x31402e819c803b 0x760068013003a 0x1d2011c00d013e 0x6c011801108aa) (w 0x36009800d003a 0x32009c1dd1369 0x181200dc1dd070e 0x6c34d85cf0c4e))) (q (q (w 0x1a6a00ec00d0066 0x7600e807701e6 0x3400e81510075 0x12402380368047) (w 0x24c18a8123003a 0x6c2e780230ce6 0x6a000c01d0002 0x8e000801d80ca)) (q (w 0x105c00d813f0c09 0xb600685cf0d36 0x8403f40338af6 0x2741e8851b09fa) (w 0x141c08f83e707fe 0x16242c28493099e 0xcc33980930856 0x105c000801b048a)))))) (q (q (q (q (q (w 0x1f400685cf0d36 0x9a016c001005a 0x133c52380d30102 0x43b2858909ca) (w 0x1dc34d8605005a 0x8c0164027805a 0x6000803f004e 0x141c107889b00d1)) (q (w 0x16242c286bd0926 0x105c091842b0afa 0xff2011c00d07ce 0x77c02b40278586) (w 0x341f38068805b 0x3407880008067 0x3e09c800e8003 0x3201bc8350cf9))) (q (q (w 0xf9c48d403b80a6 0x1684019403f801a 0x1af4283820f007e 0xf9c400857d0b0a) (w 0xce006841b0002 0x401980370c85 0x43224033801a 0x15f413f867e806f)) (q (w 0x3420b80370852 0x15b401d85fa806f 0xfe2f982ab080a 0xfa020c8371001) (w 0x45419e83e10a1e 0x401b813102c2 0x84404140378066 0x4c40ef82a1088a)))) (q (q (q (w 0xfc01b869a807f 0x1812019c033006e 0x5e01980f5002e 0x58201bc33d0075) (w 0x42f980370292 0x105c214857d0bf6 0xde00680170066 0x4541f0801f0b89)) (q (w 0x137436285bd0826 0x105c214858909ca 0x52401b8013001a 0x740008033002e) (w 0xb2009c033002e 0x4c019869b0572 0x44db803c8027 0x422b4017801a))) (q (q (w 0xa42948672803b 0x217c0b184c70d4a 0xd200fc0130582 0x5c160801f0b2a) (w 0x5c067801d0026 0x3c401e800c802f 0x4c000801701da 0x1fbc4914017801a)) (q (w 0x173c33f82ab0062 0x63c03d401f801a 0x6c160801d003e 0x6bc1d2401d8026) (w 0x58408a835104ee 0x4c089801d001e 0x1102007c00d002e 0x58413c836700c2))))) (q (q (q (q (w 0xe400086450056 0x5c0898433001e 0x3b406785950026 0x4c160801b001e) (w 0x21430e400186c2 0x7b2007c0010c0a 0x21421585850a0e 0x110c0c081b08027)) (q (w 0x141c07f82290892 0x20042c4858509ca 0xf9c21085ef02c6 0x340008007001e) (w 0x5c0358012802f 0x34003819307ce 0x14421340138002 0x6640c081b10892))) (q (q (w 0x106c1f3861d002a 0x3400080070842 0x540338214802b 0x4e00080130326) (w 0x5600081fb0479 0x5e0008007015e 0x1464162831108d1 0x9c1e484b90566)) (q (w 0x141c08f840507fe 0x15fc2c284930d62 0x1d404984270b12 0xf9c30e8023002e) (w 0x64c003841b0c12 0x2894000800d0026 0x106c00381930026 0xe1a009c001001a)))) (q (q (q (w 0x13942f7816301fe 0x4430d842b0b12 0x8e4000800d0b72 0x186a00bc0010c3a) (w 0x6e00080110c4e 0x17bc30e81e30011 0x5c000800d0036 0x2600085b90026)) (q (w 0x71c026830b100d 0x10ac2f7861d028e 0x5e00080110c36 0x13ec11483e308e9) (w 0xa0418580210892 0x21cc06682c500fe 0x133c20b81d10102 0x6642c285070b12))) (q (q (w 0x15fc358861d002e 0x4430d85b90856 0x34304800900ea 0x1624267889f0002) (w 0x4008861b0856 0x5c091826a802f 0x1624249800900ea 0x4430d85b90856)) (q (w 0x61413c40098002 0x6c4220806102aa 0x58c30e87170056 0x186c2dc80130bde) (w 0x8ac00080090022 0x1840c88278802f 0xac008861b002a 0x187400080130e2e))))))) (q (q (q (q (q (w 0xa4a00dc0010012 0xac0c8886500c2 0x15fc358861d0e2e 0x6c03a84290126) (w 0x16e40098009002e 0x4008861b082e 0x3c2e74009801a 0x2142278108801f)) (q (w 0x46007800900f6 0xf14039850700dd 0x12c08483010b0a 0x4c067800f010a) (w 0x100a007c0110012 0x24001800f011a 0x22007c0670007 0x38a008c00f0f66))) (q (q (w 0x34004800f0242 0x3c00880ce801f 0x85403d819c801f 0x3e000800f0012) (w 0x1a6c00780a70005 0x94c33f4011801e 0x4bc0ff84f10a0a 0x191400682ab0062)) (q (w 0x2400182390162 0x73c00140178022 0x2f200dc0030086 0x1e1c32282bb0196) (w 0x16c36a84f1096a 0x2c400d8081143e 0x240018011002e 0x85403d40038782)))) (q (q (q (w 0xc0ce80090006 0x25400840038002 0x1e2008c0030026 0x4410a85cd0f4a) (w 0x240098003001e 0x1872004c0c30007 0x26c062400f8002 0x262008c0010006)) (q (w 0x712009c00305d2 0x1424112860b0016 0x161c0b1801309ca 0x3c40081a30b12) (w 0xafc304859f0bde 0x3400480010172 0xc6c00c40098006 0x5ec2a383d10fce))) (q (q (w 0xf8c2be858707a6 0x424155823b07d2 0x17ec00985f3011e 0x17c42ce86050346) (w 0x2405c8417057e 0x340208003001a 0x29a400081f28013 0x2600684170012)) (q (w 0x183c0a381c70099 0x44004869b057e 0x2c017861a8017 0x4008800901ce) (w 0x52004c0030136 0x2415d800f0196 0x32c0a9804e8017 0x4c04480bb000a))))) (q (q (q (w 0x4415d80f3064e 0x34001800905ca 0x4e0a98090801f 0x7640b2805f0bed) (w 0x9e403981950786 0x181400980550576 0x3c05c80ad000a 0x181406c8003001a)) (q (w 0x83c08340058012 0x7e4103829707ce 0x49435e86b3004a 0x104c2be85890232) (w 0x143c1842509ee 0x2c00780810172 0x26c001800d082e 0x4434d40038006))) (q (w 0x2406c40058006 0x140008003000e 0xe24e800c8003 0xc0ec80011419) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h22 h28 h30 h44 h52 h56 h58 h62 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u22 (R u20 Z1195 20) 22) 56)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1653 u92 92) u95 95),(R u56 (R (R Z2882 u24 24) u52 52) 56),Z4029⟩,⟨Z440,(R u37 Z1910 37),Z3319,(R Z4146 u107 107)⟩,⟨Z703,(R u105 (R u101 Z2307 101) 105),Z3652,Z703⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R Z2562 u52 52) u58 58),Z3860,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩⟩,⟨⟨Z87,Z1735,Z3052,Z4079⟩,⟨Z460,(R u101 (R u71 Z1999 71) 101),Z3380,Z460⟩,⟨Z770,Z2359,Z3710,Z770⟩,⟨Z1129,Z2626,Z3915,Z1129⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R Z3205 u122 122) u125 125),Z4109⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3469,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107)⟩,⟨Z796,Z2385,Z3759,Z796⟩,⟨(R (R Z1312 u28 28) u58 58),(R u101 Z2742 101),Z3950,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z1870,(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z4128 u62 62)⟩,⟨(R u93 Z635 93),Z2260,Z3568,(R u93 Z635 93)⟩,⟨(R u22 Z869 22),(R Z2459 u64 64),Z3791,(R u22 Z869 22)⟩,⟨(R u93 Z1532 93),Z2806,(R Z3972 u107 107),(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1657 u92 92) u95 95),(R u57 Z2919 57),Z4065⟩,⟨Z446,(R u37 Z1915 37),Z3328,(R Z4151 u62 62)⟩,⟨(R u7 Z719 7),(R u105 (R u101 Z2320 101) 105),Z3658,(R u7 Z719 7)⟩,⟨(R (R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28) u52 52),(R (R Z2567 u52 52) u58 58),Z3864,(R (R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z155 20),Z1751,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z4089⟩,⟨Z479,(R u56 Z2025 56),Z3386,Z479⟩,⟨Z774,Z2368,Z3716,Z774⟩,⟨(R u71 Z1165 71),Z2676,Z3925,(R u71 Z1165 71)⟩⟩,⟨⟨Z284,Z1822,(R (R Z3209 u122 122) u125 125),Z4114⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R (R Z2142 u41 41) u58 58),Z3510,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z801,Z2394,Z3763,Z801⟩,⟨(R (R Z1335 u89 89) u92 92),(R u56 (R u22 Z2757 22) 56),Z3954,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 Z1880 37),Z3296,(R Z4132 u107 107)⟩,⟨Z667,Z2264,Z3610,Z667⟩,⟨(R u20 Z878 20),Z2481,Z3823,(R u20 Z878 20)⟩,⟨Z1539,(R u56 Z2813 56),Z3977,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),Z4070⟩,⟨Z452,(R u101 Z1939 101),Z3337,(R Z4156 u62 62)⟩,⟨(R u75 (R u71 Z742 71) 75),Z2336,Z3665,(R u75 (R u71 Z742 71) 75)⟩,⟨(R u93 Z1060 93),(R (R Z2589 u113 113) u122 122),Z3880,(R u93 Z1060 93)⟩⟩,⟨⟨(R u20 Z161 20),Z1755,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4099 u62 62)⟩,⟨Z483,(R u56 Z2031 56),Z3432,Z483⟩,⟨Z778,Z2372,Z3722,Z778⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z2696 u84 84) u120 120),(R Z3935 u62 62),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1842 u44 44) u52 52),(R Z3233 u64 64),Z4118⟩,⟨(R u75 Z573 75),(R u105 Z2150 105),Z3521,(R u75 Z573 75)⟩,⟨Z811,(R Z2430 u107 107),Z3778,Z811⟩,⟨(R (R Z1339 u89 89) u122 122),(R u56 (R u22 Z2769 22) 56),Z3959,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1892 101),Z3303,Z4137⟩,⟨Z682,Z2268,Z3616,Z682⟩,⟨Z884,Z2486,Z3828,Z884⟩,⟨Z1562,Z2832,Z4020,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1728,(R u57 Z3002 57),Z4074⟩,⟨Z456,(R u37 (R u7 Z1973 7) 37),Z3352,Z4161⟩,⟨Z761,(R Z2353 u62 62),Z3690,Z761⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z2615 u52 52),Z3895,(R (R (R u22 Z1097 22) u24 24) u30 30)⟩⟩,⟨⟨Z185,Z1765,(R u57 Z3116 57),Z4105⟩,⟨(R Z488 u73 73),(R Z2060 u120 120),Z3437,(R Z488 u73 73)⟩,⟨Z790,Z2379,Z3745,Z790⟩,⟨(R u57 Z1245 57),(R u37 Z2703 37),Z3945,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1865,(R (R Z3258 u123 123) u125 125),Z4122⟩,⟨Z583,(R (R Z2191 u41 41) u44 44),Z3534,Z583⟩,⟨Z864,Z2439,Z3784,Z864⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R Z2801 u86 86) u120 120),Z3968,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3315 u120 120),(R Z4141 u107 107)⟩,⟨Z690,Z2276,Z3620,Z690⟩,⟨(R (R Z913 u84 84) u86 86),(R u57 Z2497 57),Z3832,(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z2856 u120 120),Z4025,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1654 u92 92) u95 95),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4031⟩,⟨Z441,(R u37 Z1911 37),Z3321,Z4147⟩,⟨Z704,(R u101 Z2311 101),Z3653,Z704⟩,⟨(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28),(R (R Z2563 u52 52) u58 58),Z3861,(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1737,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z4082⟩,⟨Z462,(R u101 (R u71 Z2000 71) 101),Z3382,Z462⟩,⟨Z771,Z2361,Z3712,Z771⟩,⟨(R u7 Z1143 7),(R u83 Z2627 83),Z3918,(R u7 Z1143 7)⟩⟩,⟨⟨(R u22 Z264 22),(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R Z3206 u122 122) u125 125),Z4111⟩,⟨Z546,(R (R Z2139 u41 41) u44 44),Z3472,Z546⟩,⟨Z797,Z2388,Z3760,Z797⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z2748 u113 113) u125 125),Z3951,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1873 37),Z3291,(R Z4129 u62 62)⟩,⟨(R (R Z647 u69 69) u73 73),Z2261,Z3569,(R (R Z647 u69 69) u73 73)⟩,⟨(R u22 (R u20 Z875 20) 22),(R (R Z2460 u44 44) u64 64),Z3792,(R u22 (R u20 Z875 20) 22)⟩,⟨(R u93 Z1533 93),(R u56 Z2807 56),Z3973,(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1658 u92 92),(R u57 Z2920 57),Z4067⟩,⟨Z447,(R u101 Z1934 101),Z3331,Z4152⟩,⟨(R u7 Z725 7),Z2329,Z3660,(R u7 Z725 7)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2579,Z3866,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z157 20),Z1752,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4091⟩,⟨Z480,(R u56 Z2028 56),Z3390,Z480⟩,⟨Z775,Z2369,Z3718,Z775⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2681,Z3927,(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨Z288,Z1825,Z3211,Z4115⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u105 Z2144 105),Z3512,(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨Z802,Z2401,Z3764,Z802⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u22 Z2760 22),Z3955,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R u37 (R Z1888 u5 5) 37),Z3297,Z4133⟩,⟨Z670,Z2265,Z3613,Z670⟩,⟨(R u20 Z879 20),Z2482,Z3825,(R u20 Z879 20)⟩,⟨Z1542,(R u56 Z2815 56),(R Z3978 u62 62),Z1542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1712,(R u57 Z2927 57),(R Z4071 u107 107)⟩,⟨Z453,Z1958,Z3339,Z4157⟩,⟨(R u71 Z746 71),Z2340,Z3666,(R u71 Z746 71)⟩,⟨(R u93 Z1064 93),(R (R Z2591 u113 113) u122 122),Z3881,(R u93 Z1064 93)⟩⟩,⟨⟨Z163,Z1758,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4101⟩,⟨Z484,Z2033,Z3433,Z484⟩,⟨Z780,Z2374,Z3724,Z780⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z2698 u84 84) u120 120),Z3937,(R (R (R Z1231 u84 84) u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1843 u44 44) u52 52),(R Z3234 u64 64),Z4119⟩,⟨(R u75 Z576 75),(R u105 Z2152 105),Z3528,(R u75 Z576 75)⟩,⟨(R u83 (R u65 Z840 65) 83),(R Z2434 u107 107),Z3780,(R u83 (R u65 Z840 65) 83)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R u22 Z2772 22),Z3962,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1895 101),Z3306,(R Z4138 u62 62)⟩,⟨Z684,Z2269,Z3617,Z684⟩,⟨Z899,Z2487,Z3829,Z899⟩,⟨Z1563,Z2843,Z4022,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1729,(R u57 Z3010 57),Z4076⟩,⟨Z457,(R u37 (R u7 Z1974 7) 37),Z3353,(R Z4165 u62 62)⟩,⟨Z764,(R Z2354 u62 62),Z3691,Z764⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R Z2616 u19 19) u52 52),Z3897,(R (R (R u22 Z1098 22) u24 24) u30 30)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1773,(R u57 Z3117 57),(R Z4106 u107 107)⟩,⟨(R Z489 u73 73),(R u121 (R u105 Z2096 105) 121),Z3439,(R Z489 u73 73)⟩,⟨Z791,Z2380,Z3746,Z791⟩,⟨Z1288,Z2722,Z3946,Z1288⟩⟩,⟨⟨(R u71 Z321 71),Z1866,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4123⟩,⟨(R Z598 u92 92),(R (R (R Z2193 u11 11) u41 41) u44 44),Z3563,(R Z598 u92 92)⟩,⟨(R u22 (R u20 Z865 20) 22),(R (R Z2456 u44 44) u64 64),Z3786,(R u22 (R u20 Z865 20) 22)⟩,⟨(R u93 Z1527 93),(R (R Z2802 u86 86) u120 120),Z3969,(R u93 Z1527 93)⟩⟩,⟨⟨Z386,(R u37 Z1906 37),(R Z3316 u120 120),(R Z4142 u107 107)⟩,⟨Z694,(R u37 Z2278 37),Z3632,Z694⟩,⟨(R (R Z916 u84 84) u86 86),(R u57 Z2499 57),Z3854,(R (R Z916 u84 84) u86 86)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2857 u120 120),(R Z4026 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R Z1655 u92 92) u95 95),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z4032 u62 62)⟩,⟨Z443,(R u37 Z1912 37),Z3322,Z4148⟩,⟨(R u7 Z713 7),(R u105 (R u101 Z2313 101) 105),Z3654,(R u7 Z713 7)⟩,⟨(R (R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28) u52 52),(R (R Z2565 u52 52) u58 58),Z3862,(R (R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1749,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4085⟩,⟨Z477,Z2011,Z3384,Z477⟩,⟨Z772,Z2365,Z3713,Z772⟩,⟨(R u7 Z1149 7),(R (R Z2641 u113 113) u123 123),Z3921,(R u7 Z1149 7)⟩⟩,⟨⟨(R u22 Z267 22),Z1818,(R (R Z3207 u122 122) u125 125),(R Z4112 u62 62)⟩,⟨Z557,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3508,Z557⟩,⟨Z798,Z2389,Z3761,Z798⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2753,(R Z3952 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 Z1875 37),Z3293,Z4130⟩,⟨Z652,Z2262,Z3570,Z652⟩,⟨(R u22 (R u20 Z876 20) 22),(R (R Z2461 u44 44) u64 64),Z3809,(R u22 (R u20 Z876 20) 22)⟩,⟨(R u93 Z1536 93),(R u56 Z2808 56),Z3974,(R u93 Z1536 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2922 57),Z4068⟩,⟨Z450,(R u101 Z1936 101),Z3333,Z4153⟩,⟨(R u75 (R u71 Z736 71) 75),Z2330,Z3661,(R u75 (R u71 Z736 71) 75)⟩,⟨Z1023,Z2580,Z3868,Z1023⟩⟩,⟨⟨(R u20 Z158 20),Z1753,Z3095,Z4093⟩,⟨Z481,Z2029,Z3408,Z481⟩,⟨Z776,Z2370,Z3719,Z776⟩,⟨(R u71 Z1171 71),Z2687,Z3929,(R u71 Z1171 71)⟩⟩,⟨⟨Z291,Z1831,Z3231,(R Z4116 u107 107)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u105 Z2145 105),Z3514,(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z803,Z2411,Z3775,Z803⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u56 Z2765 56),Z3957,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1889 101),Z3300,Z4134⟩,⟨(R Z673 u30 30),Z2266,Z3614,(R Z673 u30 30)⟩,⟨(R u22 Z881 22),Z2484,Z3826,(R u22 Z881 22)⟩,⟨Z1545,Z2817,Z3979,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1723,(R u57 Z3000 57),Z4072⟩,⟨Z454,(R u37 (R u7 Z1962 7) 37),Z3341,Z4159⟩,⟨(R u75 (R u71 Z749 71) 75),Z2342,Z3670,(R u75 (R u71 Z749 71) 75)⟩,⟨(R u93 Z1067 93),(R (R Z2592 u113 113) u122 122),Z3883,(R u93 Z1067 93)⟩⟩,⟨⟨Z178,(R Z1760 u97 97),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4103⟩,⟨Z485,Z2048,Z3434,Z485⟩,⟨Z785,Z2375,Z3733,Z785⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z2699 u84 84) u120 120),Z3939,(R (R (R Z1234 u84 84) u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1844 u44 44) u52 52),(R Z3235 u64 64),Z4120⟩,⟨(R u75 Z577 75),Z2156,Z3530,(R u75 Z577 75)⟩,⟨(R u65 Z843 65),Z2435,Z3782,(R u65 Z843 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2784,Z3965,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1896 101),Z3309,Z4139⟩,⟨Z685,(R Z2270 u107 107),Z3618,Z685⟩,⟨Z910,(R u57 Z2490 57),Z3830,Z910⟩,⟨(R (R Z1579 u27 27) u29 29),Z2850,Z4023,(R (R Z1579 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1732,(R u57 Z3011 57),(R Z4077 u62 62)⟩,⟨Z458,(R u101 (R u71 Z1988 71) 101),Z3372,Z4166⟩,⟨Z768,(R Z2355 u62 62),Z3696,Z768⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R Z2618 u19 19) u52 52),Z3903,(R (R (R u22 Z1100 22) u24 24) u30 30)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1787,Z3199,Z4107⟩,⟨(R Z490 u73 73),(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3452,(R Z490 u73 73)⟩,⟨Z794,Z2382,Z3749,Z794⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2729 101),Z3948,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z1868,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4126⟩,⟨Z599,(R (R (R Z2194 u11 11) u41 41) u44 44),Z3564,Z599⟩,⟨(R u20 Z866 20),(R Z2457 u44 44),Z3787,(R u20 Z866 20)⟩,⟨(R u93 Z1529 93),(R (R Z2803 u86 86) u120 120),Z3970,(R u93 Z1529 93)⟩⟩,⟨⟨(R u1 Z395 1),(R u37 Z1907 37),Z3317,(R Z4144 u107 107)⟩,⟨Z701,(R Z2299 u41 41),Z3635,Z701⟩,⟨(R u91 (R u83 Z958 83) 91),Z2541,Z3858,(R u91 (R u83 Z958 83) 91)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4027,(R (R (R Z1631 u24 24) u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z1656 u95 95),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z4033⟩,⟨Z444,(R u37 Z1913 37),Z3324,Z4150⟩,⟨(R u7 Z714 7),(R u101 Z2317 101),Z3656,(R u7 Z714 7)⟩,⟨(R (R (R u20 (R Z993 u19 19) 20) u24 24) u52 52),(R Z2566 u58 58),Z3863,(R (R (R u20 (R Z993 u19 19) 20) u24 24) u52 52)⟩⟩,⟨⟨Z141,Z1750,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z4087 u107 107)⟩,⟨Z478,(R u56 Z2023 56),Z3385,Z478⟩,⟨Z773,Z2367,Z3715,Z773⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2675,(R Z3923 u107 107),(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨(R Z269 u5 5),Z1819,(R Z3208 u125 125),Z4113⟩,⟨(R (R Z568 u11 11) u44 44),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3509,(R (R Z568 u11 11) u44 44)⟩,⟨Z800,Z2392,Z3762,Z800⟩,⟨Z1331,(R u56 Z2754 56),Z3953,Z1331⟩⟩,⟨⟨Z334,(R u37 Z1879 37),Z3294,Z4131⟩,⟨Z665,Z2263,Z3609,Z665⟩,⟨(R u22 (R u20 Z877 20) 22),Z2462,Z3820,(R u22 (R u20 Z877 20) 22)⟩,⟨Z1538,(R u56 Z2811 56),Z3975,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z4069⟩,⟨Z451,(R u101 Z1937 101),Z3335,Z4155⟩,⟨(R u71 Z740 71),Z2333,Z3663,(R u71 Z740 71)⟩,⟨(R (R Z1049 u5 5) u29 29),(R (R Z2588 u113 113) u122 122),Z3875,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u20 Z160 20),Z1754,(R (R Z3099 u122 122) u123 123),Z4097⟩,⟨Z482,(R u56 Z2030 56),Z3412,Z482⟩,⟨Z777,Z2371,Z3721,Z777⟩,⟨(R u83 (R u71 Z1174 71) 83),(R (R Z2695 u84 84) u120 120),Z3933,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1839 u44 44) u52 52),(R Z3232 u64 64),(R Z4117 u107 107)⟩,⟨(R (R Z572 u28 28) u44 44),(R u105 Z2147 105),Z3515,(R (R Z572 u28 28) u44 44)⟩,⟨Z808,Z2418,Z3776,Z808⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u56 (R u22 Z2766 22) 56),(R Z3958 u62 62),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1891 101),Z3302,Z4135⟩,⟨(R Z675 u30 30),Z2267,Z3615,(R Z675 u30 30)⟩,⟨(R u22 Z882 22),Z2485,Z3827,(R u22 Z882 22)⟩,⟨(R Z1552 u86 86),Z2824,Z4019,(R Z1552 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1726,(R u57 Z3001 57),Z4073⟩,⟨Z455,(R u37 (R u7 Z1971 7) 37),Z3351,(R Z4160 u62 62)⟩,⟨Z758,Z2344,Z3689,Z758⟩,⟨(R (R Z1072 u69 69) u86 86),Z2594,Z3886,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨Z182,(R Z1763 u97 97),(R (R Z3103 u92 92) u123 123),Z4104⟩,⟨Z486,Z2055,Z3436,Z486⟩,⟨Z787,Z2377,Z3742,Z787⟩,⟨(R u57 Z1244 57),Z2700,Z3942,(R u57 Z1244 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1860,(R Z3236 u64 64),Z4121⟩,⟨(R u75 Z579 75),(R Z2169 u122 122),Z3531,(R u75 Z579 75)⟩,⟨(R u83 (R u65 Z849 65) 83),Z2437,Z3783,(R u83 (R u65 Z849 65) 83)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2796,Z3966,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1901 101),(R Z3314 u120 120),(R Z4140 u107 107)⟩,⟨Z687,(R Z2271 u107 107),Z3619,Z687⟩,⟨(R (R Z912 u84 84) u86 86),(R u57 Z2493 57),Z3831,(R (R Z912 u84 84) u86 86)⟩,⟨Z1606,(R Z2855 u120 120),Z4024,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1734,(R u57 Z3013 57),Z4078⟩,⟨Z459,(R u101 (R u71 Z1997 71) 101),Z3375,(R Z4167 u62 62)⟩,⟨Z769,Z2358,Z3708,Z769⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R Z2619 u19 19) u52 52),Z3909,(R (R (R u22 Z1102 22) u24 24) u30 30)⟩⟩,⟨⟨Z247,Z1788,Z3200,Z4108⟩,⟨(R u91 (R u75 Z525 75) 91),Z2117,Z3458,(R u91 (R u75 Z525 75) 91)⟩,⟨Z795,Z2383,Z3758,Z795⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2736 101),Z3949,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z1869,(R (R Z3262 u95 95) u123 123),Z4127⟩,⟨(R u93 Z628 93),(R (R Z2195 u11 11) u44 44),Z3566,(R u93 Z628 93)⟩,⟨(R u20 Z868 20),(R (R Z2458 u44 44) u64 64),Z3789,(R u20 Z868 20)⟩,⟨(R u93 Z1530 93),(R (R Z2805 u86 86) u120 120),Z3971,(R u93 Z1530 93)⟩⟩,⟨⟨(R (R Z410 u11 11) u41 41),(R u37 Z1908 37),Z3318,(R (R Z4145 u62 62) u107 107)⟩,⟨Z702,(R u101 Z2304 101),Z3645,Z702⟩,⟨(R u91 (R u83 Z961 83) 91),Z2560,Z3859,(R u91 (R u83 Z961 83) 91)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z4028,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
