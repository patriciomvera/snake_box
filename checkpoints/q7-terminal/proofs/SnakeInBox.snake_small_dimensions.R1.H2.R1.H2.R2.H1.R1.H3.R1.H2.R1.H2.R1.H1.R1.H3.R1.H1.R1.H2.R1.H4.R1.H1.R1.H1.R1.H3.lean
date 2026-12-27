import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 18 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 18) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 18 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 18, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 18, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 18 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012456
namespace Q7.Orbit012456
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
    (ports : Ports p a b c d e len = [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012456
namespace Cert012456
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
end Cert012456
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert012456
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9866092675) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198828687) (leaf 6420178585566483398790)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 44533509398543)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44531361882121)) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (.fork (leaf 44533509398537) (leaf 44533509529617)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114910844559503) (leaf 97316510998665))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039090167811)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830433718291))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371475) (leaf 47832447049751))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48932092846103))) (.fork (.fork (leaf 18143619751945) (leaf 31338296188949)) (.fork (leaf 31337759285257) (.fork (leaf 48932092846101) (leaf 31338296188937))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428007061)) (.fork (leaf 101715631349897) (leaf 119307817394313))) (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 33537319477269) (.fork (leaf 51129505521685) (leaf 33537319477261))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 103914386186381) (leaf 121506572230797)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 18144022421519) (leaf 34636831121431))) (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 52231030448159) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 7084274890716363292816)))) (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 38) (leaf 166)) (.fork (leaf 3154452519) (leaf 3691323431))) (.fork (.fork (leaf 3691372583) (leaf 6912598055)) (.fork (leaf 6912663591) (.fork (leaf 727939572700659322220980748294) (leaf 11745435815))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12282306727) (leaf 15503532199)) (.fork (leaf 12282355879) (leaf 15503581351))) (.fork (.fork (leaf 15503646887) (leaf 69519950026402713170100358)) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 31339370061863))) (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (leaf 57728185999399)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 58827831877675))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 24741897609229))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926672416781)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (.fork (leaf 97318390292621) (leaf 130304007577771))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 26941189316623)) (.fork (leaf 61026184060967) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155303) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 8781505959783715651726))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491159056) (leaf 106114751783085))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163411))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643))) (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 33538661834789) (leaf 29140480991253)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 64325524332597) (leaf 31339638464533))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (.fork (leaf 101716973740197) (leaf 103915996995749)) (.fork (leaf 99517816152213) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 134702591025301) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 31339772796967) (leaf 34638441930791)) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 101717107957927) (leaf 105015777091751)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 105015642841255) (leaf 100617327796375))) (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641405253634983526424)) (.fork (leaf 94300641436780481776779288) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))) (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487963) (leaf 33539064422427))) (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211743)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608588390430)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405495) (leaf 106115691405487))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356228145)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567473)) (.fork (leaf 35737953509409) (.fork (leaf 70922862534705) (leaf 70922862534689))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (leaf 106115691389105))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (leaf 141300197728441))) (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 106115288670369)))) (.fork (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 1630279)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630687899719)) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 7896134315035445444742)) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933703852101)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729259970569) (leaf 57729796874249))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107132035209)) (.fork (leaf 128107668906121) (leaf 8560262142083443769540))) (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 5302231115))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 6107553867) (leaf 7181295691)))) (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 70730204155725631133859978))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232238784587) (leaf 61028331806795)) (.fork (leaf 44535523139599) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858300615)) (.fork (leaf 122609573945547) (leaf 131405666967755))) (.fork (.fork (leaf 114912858300559) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 8781650092566125265038))) (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 101553901350691461298487312) (.fork (leaf 123709085573321) (leaf 132505178595529))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 63227757748243)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232775720983)) (.fork (leaf 52232641470535) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (.fork (leaf 9076798001593970114710) (leaf 1777753))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398278219)) (.fork (leaf 51133398212635) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 52232909938719)) (.fork (leaf 69825364451359) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 70925010329681) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 70925010313305)) (.fork (leaf 70925010313297) (leaf 70925010313249)))) (.fork (.fork (.fork (leaf 70925010214945) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025212113))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (.fork (leaf 123710025179297) (leaf 141302345490641)) (.fork (leaf 123710025113761) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 123709622460577)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63229100089443))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 8634112179769926238370))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 61029942616103) (leaf 65427989127207))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 65428391780391)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798918)) (.fork (leaf 128108608643239) (leaf 131407277777063))) (.fork (.fork (leaf 135805324288167) (leaf 128108608413863)) (.fork (leaf 131407143526567) (leaf 127008828350631)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394310) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498697) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (leaf 67627280851019))) (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186193) (leaf 62129722499121))) (.fork (.fork (leaf 70926084153425) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 132507191877809) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419347153))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 132507057660081)) (.fork (leaf 141303419314353) (leaf 132506789224625))) (.fork (.fork (leaf 141303419117745) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 139104933028053)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215895)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376855)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621139001) (leaf 66528440295513)) (.fork (leaf 66528440295481) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956283577) (leaf 136905641238745)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 70926889492573))) (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527069) (leaf 139104664527037)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 69826975227967) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647)))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3375365))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3522821) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162391) (leaf 3211543)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3293463) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3178789)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3162411) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3178801) (leaf 3211569)) (.fork (leaf 3244337) (leaf 3309873))) (.fork (.fork (leaf 3326257) (leaf 3195187)) (.fork (leaf 3277107) (leaf 3309875)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3277113) (leaf 3309881)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3244349))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3293509))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3375433)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3457357))) (.fork (.fork (leaf 3457359) (leaf 3539279)) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987))) (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3244381) (leaf 3277149))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3309923) (leaf 3342691)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3408231)))) (.fork (.fork (.fork (leaf 3424615) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (.fork (leaf 3178861) (leaf 3162479))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473779) (leaf 3506547)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1179664)) (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35) (leaf 163)) (.fork (leaf 1409068) (leaf 1474612))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1638472) (leaf 1736788)) (.fork (leaf 1753174) (leaf 1835104))) (.fork (.fork (leaf 1867876) (leaf 1966192)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012456
namespace Cert012456
open Q7.Orbit012456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 18, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 18 36 56 = [0, 1, 2, 4, 5, 6] := by decide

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
end Q7.Orbit012456
namespace Cert012456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 11] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.upC 7 0 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 0 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), (m.upC 9 0 [8, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 8, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 29] (by decide)), ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 7, 31] (by decide)), ⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 18 0 (by decide)), (m.pinC 18 1 (by decide))⟩, ⟨(m.upC 18 0 [19, 22] (by decide)), (m.upC 18 0 [19, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26] (by decide)), (m.upC 18 0 [22, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26] (by decide)), (m.upC 18 1 [19, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26] (by decide)), (m.upC 18 1 [22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 29] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), (m.upC 22 0 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), ⟨(m.upC 31 0 [27, 23, 63] (by decide)), (m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 51] (by decide)), ⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.pinC 36 0 (by decide))⟩, ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), (m.upC 36 0 [37, 52] (by decide))⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), (m.upC 36 0 [38, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 54] (by decide)), ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 36, 12] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 18] (by decide)), (m.upC 50 0 [51, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 58, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.upC 50 1 [58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 21] (by decide)), ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩, ⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), (m.upC 58 0 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [56, 62, 50] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 27] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [62, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 29] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩, ⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩, ⟨(m.bitC 12 2 (by decide)), ⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩, ⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩⟩, ⟨⟨(m.bitC 21 5 (by decide)), (m.bitC 22 0 (by decide))⟩, ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩, ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩, ⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 24 1 (by decide))⟩, ⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 27 3 (by decide)), (m.bitC 27 4 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), ⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩, ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 2 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩, ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 1 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩, ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩, ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩, ⟨(m.bitC 36 1 (by decide)), ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩, ⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 2 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), (m.bitC 56 0 (by decide))⟩, ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 3 (by decide)), (m.bitC 56 4 (by decide))⟩, ⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 7 0 (by decide))⟩, ⟨(m.unitC 11 0 (by decide)), ⟨(m.unitC 13 0 (by decide)), (m.unitC 14 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 16 0 (by decide)), (m.unitC 16 1 (by decide))⟩, ⟨(m.unitC 21 0 (by decide)), (m.unitC 25 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 35 0 (by decide)), (m.unitC 41 0 (by decide))⟩, ⟨(m.unitC 42 0 (by decide)), (m.unitC 47 0 (by decide))⟩⟩, ⟨⟨(m.unitC 49 0 (by decide)), (m.unitC 55 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012456
namespace Packed012456
open Replay
def s0 := Cert012456.trie
theorem start {f : Nat → Bool} (c : Cert012456.Roots f) : Good f s0 := init c
end Packed012456
namespace Packed012456
open Replay
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,464033908625423,340889143185424,393665701318673,464034445496338,464035519238163,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,107763146592283,90169885888540,230908448903197,107763145674782,230912744001567,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,125359090274354,138553229807667,406868431835188,420063108370485,406868430917686,543208410681399,420062571368504,402469310664761,420062570451002,3268289863133344099724308058171,55572860988,58794086461,63089053758,58794151999,63089119296,63089512513,282920816622902522117689410,178141555494979,239715280654404,239714206650437,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,450852653797451,521227842523212,486039173369933,521223545458766,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,490441517404249,486042933760090,552014168559707,486042931925084,552014705430621,244119770468446,230925093015647,226525972762720,244119232548961,512434434576482,525629111111779,543221297156196,512434433658981,508035313406054,525628573192295,543220759236712,239722260697193,239722258862186,244120305373291,235322064867436,525630184984685,521231601340526,521231599505519,525629647851632,525629646016625,516831405510770,31947657331,33021399156,31409672309,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33020285052,33019236477,26577834110,26576785535,22281818240,3664450022650534889795930886273,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,60940718223,56645750928,302267762492004626020765841,274910391472274,266113224183955,266113223659668,266113222611093,274909317206166,274909316681879,274909315633304,257312835670169,257312834621594,257308539654299,556419732115612,547622564827293,547622564303006,547622563254431,556418657849504,556418657325217,556418656276642,538822176313507,538822175264932,538817880297637,279308438048934,266113760596135,279307900129448,560817778692265,547623101763754,547623101239467,547623100190892,560817241297069,560817240772782,560817239724207,543220759761072,279309511921841,274910928015538,274910927491251,274910926442676,279308974526645,279308972953782,560818852565175,556420268658872,556420268134585,556420267086010,560818315169979,560818314645692,560818313597117,552017925607614,3723878398533908750322635641024,295011697808224143180173513,398064284766415,398065358508245,19797929666750622442888318721102041,468440545136863,30506893365331175986269552153202915,2416735833167861125340178551013,454574999821002989960433895,468433028944109,3723878398533656513549465063663,36011917996005155180787,28883389355891336869634975299932404,345287726633210,111413072123,102286266620,3773396000105323967916475683069,36750057930947762262273,113023029506,102285611267,86176993541,696956778759917285346620280948422588240135,468434102685965,111950074126,102285480207,109798592784,32470161148251430588691,308312981921943310526550292,295005647095979992025796885,1938453072505124126963317885607733932200215,250568889313218673551303019961871634715,297431763849446150641553692,61874471430925549456012246001924873723971799647032966716199203,3723878398533872666546276143396,3723878398533872686337485443365,30506576413988409151515739703447848,2416739461273719718727813075241,101210689834,3733781910583005487027845075243,33207976841616005435694,16771336546733791791863159814881778714424381751,2828570663971066168,101211738426,11151728447728343269381988608708802159084147014,28558900489821163078034899139006791,28558900489821163059899554081837384,3477198968457204041,3763492480381300689685441286474,110875087179,94768959820,696976719776319439693567222224401157886288,27747505070471363116819264557584722,27747901236672704834013159349850451,3763492480381300689674971222356,2109692849959353745546160935256,32470107067667943395674,3723878398533872701730917683547,30506011840789485334709264214954332,30506972598331164416485742591906145,3909597323735077218,249912470448704741061580556596462391657,3050483746679072898637832458602,17850630138011716246702509595726194,3909592900726428020,111412285813,1911606726309908463647973577079,162183665868291610893845926274540933553,1159812583711312742372148506089836276912606,2416716486811801264502432109027,350532648966992157237688467406723256527943986319678766964548342271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17152632173088384949816779418996803882680803733661813757163201320619934186313450164552236224063180205291073726683943080615280253613411108502388982987083560277359986590108362840430911598754429739527877842284796622549464811498211070181830276353892769561815172929228359050535843796002459389918001132194921878750407784566271734158360829771718522583505297172179375665427909317057203480012459613642785403250900828399898757818965351146857653758973379729367309785099760794932977402396006585262695095388235097085025304455029645183556085747945986546965521047568614588247780031351841202394279924288724828794688094042723213347187422359037050365431447036297884533073928040564789716466111147158289468027308033205083060834785890816614760421474121338816635807707401333102729978508132651533904730364606102083322579006283586350283518569370099337359530750815736141176145473150523485702261885912508262516574395170583084467770966543118602713164298835761653260101979019300019631299000511638420926781515723007647982031632241795327823155858262200603489034039877928312981890177202329502956710118832174204440040203007745093839674143103499749000364154626413881729655398917457849573303181522574477647062087109889162942528119971706578954415667141210924448121277920083657563972376875997833835321225961413390248018316877923246892939476505031874562429825911450783410649298384901313695731096767119617706547783560823041945792053426693335449211232751575861471704073708259158176359950569870321321633893245762280027811848556551085188718214277758653721510900747408398676130886913262647610836085378269342342415284357949027358518441858819322685804414392622463686105837519829561374039369514767553821492101552202521506481784034856582330886183277719814179767205529333015166413375811510285846129275152112233672497738107771003924120552290687019545852794160621046023783539513609940253410109180492177472521954994004859732276111541146475342741842741658318481381596159470089004103185094794759240933348269976410025814517257308229734887394298594165647571723541444976573623599494405263318487010873844336910239173717803370197758864982892852375276068264319735292901123940125664780606028552376003592416850355309179807580660237105229051023033560130128165819677443096621849210740170632774518445499172371588624825473673511079316965542870026053049484814171697408966840562883036569997220535185030697864410686906805628746775118725595376713089312595296305988008155997500820018539094729635582276578383941990833896865345913516679211321154057667438635777856754438818683632882788915253522280770011158380123123268473425728827165034131140619537002018942082086161763057761272077827916873934297260919485765065773635932872642178666335764866156348680092635667904124803242969607832592946833842327944887374045753543606560148388254958472507672390007217085221866797227301855355718748183384176269263740315903010829506780758568305029362019709772203959148083789209896773382177800875239359992964337977511158288806648213744265760383929133703820551542918436720542145396886685565658425933816634490893805356674936714696195786148761612959380984928907800511558491779244870812776560073891708952406587319671058092409768312652834400314144494444740677743474609227962342696899313535062507176894191829259142903959770532809280170373040324110149215250048741053067258891158966536615595748351397893232393047239406579936421998611854378011133237125703197546987505078765333307570034312576143647034858265292700173576473610428884023642506915779476973713320749480193809161072763907078406655824631918908327594026221728539365851129102026336629458117986777613996866762322486906741379809597388364900495135399696366255446225900000224264784618548933767228288572428557699677240007720617013867706728971225333486699611435097826691359976873063503991118360099100274840262335208361427992578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521907741522755330183701,3763492480381354750475570647574,85080571636512317136627024050283909656,2466237714718169757560147808793,2972668251002507803,257530126738967899341623838,2535602259293131206185735328287,3855294611787321931,301055737060873274921718349,3098725050708693582,114097164879,212697006996060594799754327151199687254,295012731510465797989470812,141578684515252012563285128560360591980,20528215269236653302680787537269360,3603145811899355761,25962752096817538851023880478265972,295005647204097169408266886,11285489340842026963568479580609761617555624725,33207976830610420044568,162183341597344095097311435444065571616,30506011840789780536686226666984225,30992789678531565876372492133438248,30992789678531565498054730271527722,9367738266097500363859008588949920163481985273658901041984,567352831906628,39195906888,24795162540335207420745,29517817253581004346186,29517817271175069602635,30108185121534821667660,3134852824983638862,3711313577287062352,3711348761659151186,3711348765417247572,336089347386791491111818069,336094070185633119124132694,26861305980577678693207,31583672463447323906904,31584104822205959607129,31584104822205691007834,340930363327552033328272219,27451601799733551108956,32173968282603196322653,32174472690159508329310,26566410312165588341599,33649960036470056162144,33650104151658132018017,4143711926126646115,43978947499132458472293,3351060798986621799,4215751927441757033,4215778315720823659,4215778316257694573,129756600832878,402469848453999,411265941476208,398071264023409,411266478347122,402469310534515,411265403556724,27452034198080779260789,391706724319651455163306870,33650680691584670012279,31289353326164871091064,33650536567599693697913,33650680691583862575994,48110946184425621394300,48110946202019418051454,3855534333513405312,4143764709665117058,4143782301851161476,4143782303461774214,48701314078768254817160,4215848693592888202,191337842971531,472847183614860,481643276637069,468448598135694,481643813507983,472846644646800,481642737669009,226526510551954,235322603574163,52243088967314674127765,508035851195286,516831944217495,516832481088408,4215875087778288538,249914660988658786462048378788653044646,75534719864388787772738583632550599465855613010532700439712680,4467713782164788137,1393958758249761290440636549219833219945392,1053684231601756306665194544845422116651411183948829626,1181601953145122186738303717293139529962432,20771713134087215073809799312282563,2047375332365407694500056957029581749097413,10883945258839578067027118480121051464479937479,5983584019814269307677667186211475509870478889951322706934,249914660988658786462498758542601786364,4486062474086585341,30992789678531565876379095108883454,33264419554140552585536822415561727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1349783065395151685171770470485199948700498207845391920444613041326452029141887073978779529669872990011268949580373364899456021681774332309110584658052544159100279697453525618561038810822016271204693112600981318704288572039878693282014530712940598085041346215268320341675316630261094395703157059283155368395053803556760227841972649447748691594792329144239231574267178010399845121446550812334677874080705497936242429948759923725600926176851291605560309252560472390155707682112928004288208452865282092077720333470669948771044851886046406872604722654416832425811155500954586925862620257894819581962664640183740888724069205901008244067827114148097881094729052478663600834962695040235212092636939602385168848838740324595811030052868722986474786568703160558211106628656502397567637493212927791647088941202761108941398626126042947848437168889299150413117526649544047907306433129602926741163001570809294132569542770814402113845779335958584989865526808174070025578616551418539324040679527786673333182736212439398105530722301542382494942188802849505718151817949299218328114141703425548662421006289335285120949444482979531262144533236726228190159266920871594535000819092717496994736933802815170644053384137654937242967644510581015378258905164060360722749677664092818572370317936173075314725221650622350868020356181927380889705546966006342690667226676918866815414473428023275985926591094258133044403800234571060636843074726445976284546940293749871480255721176794175127490449607258595404320185179219113764349748414623683026412267797893247306019078864232678904461327122991875567615500709136983840146279889643723427681980770520662743727735080574705549368413158012160721411065660307780249506179442570124568447977317922465378252117361912951628213073896627907626425815811465995046493460420926292531502120808788424367488074094266998452732503047323481570173563757047838000294132883426679467509646744372251235412500779991518087035304378256692637919172265260805377758578996222531702806055223695835992445625383758636328156033222312520076093855035202791629824814145128876182304889433051062722485554209091159490214206255198630951564610995803937117399953368346282998765974753162802825569083149786401037773766074939136772010924495066549235862869417503107311768535143663487225946482941882760672982805461789231393024232897593406769710657688043823253946566959528650204310557830687605091429048226865150509183289649432900273303163646351721245271890401848909236239222290610104647487286286009410192788907428877577452530360751723802221616737722247105061015473612508402732535203092633499977891913075892273022034351536997648067212441841478037192527359496016029290040702741321265354354645787357696001217019794289909104606886236061036495614276519551764540312001866102899383647936769609744385699068336298038076287448751041360041064990944863676755345895508402647498136022078335789117964372826141208411999375353116925444062354054185325723161818817309792538013253574483232621176067167881675337372204764359459232401742646580372236702485779372144222166636030051392272375823697582357128180042368558542559153377351464669625039689212498696737090552775202367303214374854369018382233781300)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2436561010782828160068721874230,3356918203198875970415986726152545875967096574264612522246850112263498,93547479530522019664624067250888598668719336363400,38223563444901229499787,3763488852275532137509664200076,2069153403604909313644324564816465576990093,295012731618618168333964768,2416739460830457272853517997538,2535609513438380711120368276963,2476177509891185314930331719145,2535609505025602480425011156459,2386981745581888718978416481776,3289464025236919622014571438485212058641046269017624910283216267646462,19797969277204363813981559585150463]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2425342103320310905962432308856980328102393096845656442294545779475030860039171314182227343930561049270651365833420293563755993386052289765472654733024500768807776670717931248656806992840987580196812510393075839710157463629955193435636219156917877462737505999388970984021744278529540157510057544244157761148297520596014460148277699277459645362578963681645253118824436468362042801128034793887012971230149537587608115627911687440644951295058109839338603393236481328923121677081418960068839894443168061088734212514713361085856239892698174081929008770834435744372551183957154845553369606734459311658181718449699574550379718491546644190078605232542538681269459034137193731177776996399567394587783043143516553465790510540315194284321880643783458018807283913434719644626258463436539428680956761181588074478680067226555712061156929432491476356094677554980653982406740803899431287354346434994622917568051574249764651109878639657219820261811360200241325862225718570246023525005117950213436922853133275212763848811373203974362064556821711205874406750664236346651629486184199261238801127131707702106816944722867454962185362161396195719784331670108728821461267974347347141315430517408895214542225948516544298796341643313770955205669210589790833676271835252934148102728812994417283967030531038772731991066086661521373836057986811953956402990706312589065003976489358859345134287230215915016384560971821385253194129936798665622058227814971400842658259182693156283254088339419861844713672458204753197995583852871764455550039087061133941001637997255672507018179322427944454952199634991520392828553289437332632429230020273989660189425977952109346016620134863583409013236103369222858784256754597919038240490886545304009112912551038298285585005304493132252725521667445304273779825477967299069695898486091213386055854412180905453846411044133104143197603949084927583098909634294157725615177810947131067359516413083497093918274929038436287971672141725061213591395569128351275716477773529508532125973191568607899456517596693604806952141507313321609139800087104534544656379790783253357710634838128508356200952806345055569448880187607478890452854394169196785279854772462937433883948408170013987778523182016432353278028643597067683637563489515462038990490435924083338649960169074421063001646777316661756062257104274957396787362112468747635011573371948481983118451445696410286508138149611426424034030188996716819960724707860231227786719726174100764948359746341313338064135336317601217608756399663946203154600819855494181097227446459674608348242432261900972295419672913763640808205962789911914009572268545299984093616683875369438904961586453000549981563542798298456517796679228387339811215250494594582911587476397856240236902281234839549013333599988097103357390550871328000917420654589)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416732202847744546635873949184,899405343495681,101211411970,111411238403,102284432900,3773395991840137655824617051653,5709469936918560072515004448829761915332367879,5709469946223156043013043959928746906203985419,609134273762830,101557443197612856434628111,25962752021863400093065536457971216,4060585995976298829747195680273,4035508973682333202,49017005371816762516177075896338473549685007880952937057490503,37635699906033354151497,92082574923,20203696715578226576073574854596195,20203696715578226576055978371225190,32027385062549857801836,2416692306082340262381890442861,2466271571725911845520245134958,3289475547184520524669160821971063030134120267651757646688728012428997,301058098604396090381244102,1393966071681323238699775541481266995041997,2466271564641497293737410827983,20771713129250330392972684065052371,4169522296563682141103287572181,3773381483992414502928971339479,3050424501049752422387882792664,2466271564641623431916009690841,419653684047074223209553838654693453721373265296306100997473834725,301058098604371898172446438,2535609513438380746304740890343,233964330687431858985564340729951557355,1916635794394976446887844935023269713549038,28558900489821458297997672529565429,301058541002038669656856450,7847140514837791645316033302692898682260385391293930411914,1938453072505124126963317885607733932496779,28558900489821458297997672529565580,3763492480381030438512956446606,459410703171527897864083344,3763492480381300654490598872977,2069121502376488532259658396730630276781970,1845483489372092862130532050862519950992321161213877623915499247803628699309447161,16994496460508522024486961151914748796858865663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14297043306073562249938004484355017366069403444522329997574347442963620863129563980163345202467187020387334413697596478226041353628850321004428762469496511762873935291040362127327582149085375137191237228559600415756771738447840606762890202315966137627557313639923037146346035665697093017816387089512794007970076705846626137766979404543557473407074268345996512107447642765640470859823520897951970448854934301152592845558201263640885976485313354493112382511142942429436473556099189732967376456519567767946403281178314011926098489676458751221476564810680739455396230180143970046662662474756889970439039947790546115963349981148893462615688567261147892283235392642838821700491384770591424366171272928287504382887717055419569145884413443775232248195045640702548264835772188024462968530657803594902017586258282192430439735427344752888978592381368046694020818826007105647554117716117668896392742718579068434785580711418166877656069135334856677382040810452878956971459429117318633159486185765771016974528267722576132233355165765851896871608154302137002130312004626276341293246625186678435298838897340345112344853066701847084734777216799825162873153702942682200106015584217211515113125385928333871625795878970498978895055402776600671978648556589951481804138148217607906676700390769241168543079179809250479024492080081363939071155568036134862122334296861274892987258198812040209577443514376917658704596042065637981866998829545033566132499655179550247404823624942583807218710607083572017733315483164805189447933123742106998836055134207720250712375581508966320323761147025142186644843923282507759834474817131598280399947061850277119888861458324498823630047429780459398107919992792976287377732476209855275714525553127304691726810901393027765821186503900184259501760784982367945279252161925252769842515792807462242646105373168311400985251173553564527434064672459122265587409724851619694986711377761645369378744248573781472618893593832495715639636730503675584581340972980375885835468703751566127505705624017772443235908015213760333534251209661721659642329882773304249664075253030597856563516335525195264655795746086109996188314777283281494244687767700916227748659418383458507352929830417175099030010679912369393935311931889734037403390850529885916555068447090684839813027588585261223063786051701744367491606590163109988364529709708141804981434903595258476997684418670744954652213035117578331000338356070116154241264573982159628334627459739545361939235095575394716043921194639928913540096373325131087995757166358915768400932767676582073355104043998201522309251095174520657045800308785211767178773429990039991046325394867255372043604803994204485698111841309525723670413610936440148449181514564051113867434754768441702835755255882204841969397080509758148833801750791980863507672002452597538118483542535990277496602382044886329734505847693992808173524707522519531702920300073927504364408892522282357300)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8631972789051608322764595488724853165201670619470664570894,10385851615283155049269660640614423,393640733710361,3289464025236919622014571438485212057667450983080164925422930155935877,30506893365320402961618717065877655,19554352559233979247999911381571746,36011990053599193241765,547623098325158,4060598090105047969224826230954,2466271571725911779543372437677,3981650504696469762,275160580959274943604685319674409392388,295005647258146966304594252,2476113429001218344078231378254,2535609513437948295185249835343,272039746142385536235870546,113023686995,3496097431305398786334775843156,468448596138325,2416686261453242209024809802073,36749967902938632198490,2846466286233033051,36750256177291491481948,3793203032468739777818262509919,696982703330798930958641585321491863443809,9087618921352024811394728581339493,23762234893601007638889,27894593875670116112756,3289510102780224317890552686802610741652246764841692850975785481279900,308312834257907733994903969,696982703574227489305465317472948042209701,2416681425749873643331191478695,4467905097188940201,2109658994280714175353414523310,1388496958548881500465190639003944322734514,20771653702083816029053481523878323,26947289294740845543651126836051395129231388760098805741404883479389411768,2416716486811801240304585710011,1808427303846740751473130431639303828570376900443845270466058580049060854673578485,409779048514460640574450447019124134826292976704888056709246654975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5104782298671623208690504016301219649348062212645473621746551045506185647272935041223281910542925863464555711540486136122417181024681421279906980760233086081306629246827892965850129992900879417502613149082290190055508831035775388397760228333809730777449885136912481117296990586421325184037294777961911487929755015544818292351961756534039502828329021738897858128056562289744748813128693838866614143490824108582103797785372035253481601990704981945948098647010733168310120248038115597238006982849589009498829517398598619735704121838889146841606604771131506536254501180014752978318136076766288257594465832063750041113516185038763945824190465621452454529803725130729711386668810401057713444325419676398767282600664008351529525251417995945140001112400561377292169336845662451286325675541741782335079523578638872803393763345520319141245977591041330004982216261771586241359781389512180612795781151477104925508121014175840798919054523906679654641285547719790415570875062079872886325501548547607851674365125508048661059702110859233635339564126362338815333424958131189063552568166443461338407824645868654118021768136460372409868461338628517109640762080673130110224458980979487394877212315334198331249083768702907384874575100945197304342127202147166276536553089328780091757142064027597975893337179532968460500559190399580798813686548228440782217255189512493287397445971240384892150714451389706284029419198588330808916622046291123678744734716917117776296001710619350618626139014766006348509207711965869569497692393718388827697139567730018219012973250598118625897125203974956636816240371650375442350300168239943520850586077317975744450792015612456375725082361022420817248980485873002436191709085654490363125522021972098721446210455988387367910431526030539684939302272694956269352976002811484990632778444818910227831451169506434492461370867201324803008383240146438360654220075684155055697140553210022382603768107201589416662704500248282468496278449032607676615399194306147630630391049346528138670276106862727302464766988390722813464130066645541940923799408212019613425495675610342265944312575026508441469576149203065677269449494986291147621957979252746973322748588207192876871001512333149779264249231384837812674605100677505972963494885145984064229447312163139191644745270940252171001234118134994823487423715109217964908747828831027652651652414819208774677503407572219321623095749337093700340324822811475601803438614939975654653455164852808737595216680940785733952394451278671327723883778928137951541911539857603748123705227538876129750581930613627717488860758368761880768022145174066534984453979503816040302460484649974128043588465688783792529473396245433918755756337232908169522755137387884969643186233285644121227943304588448454175910183236330651557165690724381719081954561770496725818806534404303615855972806673692772271167695884656512435846212126697174239714690420358583639927073370551021562051785142921581549611741214235472452577263661)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [401545901518178664796700615049464362468608800403205399989878659673,2069121502376488532262019579972065099389566,9679683183549491135212634941420743557280864901,101553901350693110162791079,13737890662200313272906749523541115590641064616,6008103948468123398722363533178823849932343461513468713685,20284846161028591721209543445682917,4248716608564269051576838265576,257530126901150262483524332,3405101791461776109,309522645683396082896181999,3302990076113799589888629703546081115347252740129019077962014176451459,4233764126655847300,4630230433353636741,88066000787961100660617647260485692011685762964365,1815837997557928961651362956332331096735351398485140738493605562808947381853363197,1187031852347946070715854686703061683280895]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 122714795355682712157228351811865983945550392070784649445282974433848237076350409436006350532420150040300925084725510719635935239572589170194462021616203781527654127122695683104945713714384542751001101119284124208031551709782504760166536940199153587700245455458380069540673783469978404457386935505317540683153045850491174032268319789793978635695111322653630514912708275789079214947303988144552426033474977318131114531142322613262526238923738508290775933574073064787767057147571748810213805199543652437470353577212663512120943819175522068020478167757050470576087290239109533042663113372067608904654302065092197107938452783659370539051367943124239514241354709622738131699555469540909164464174528214906058373333816805581431462665527821998243804072467347145027681013093906939510991507422082884273598805724062922554562472993702097941995252580036616126657123490737692665599362493531582623087110906571580082518333657031842231108187468554789319472174377856258661057652148199731984361894900325377744225064659348995076090479358502290365755587281793902460877340271531253209647134479664646266285980455334196552067814592495285518170697516116323022653276199498780187209510588310775236465979084932463958363398356548845279819100060797786915035189852915751302792045489472858984311510396058326049024027217196003296772307468047561856240844028555039800116369461778526520680678375822333057057980557027236906948001194909309589616068893260627435635655303396633522146558257054973089962462241302426193995127026694131676349900308329257572055050071421254777233259334257891907620881090212098887427741760510431535504542334101809755746233154785876334909328885858005066961506965235262249994458420403570513615912182256563463127427679156075076144400322722837534897951072442254974020972956815026573410682050138645790714166815078776610490523699590191862234023587650362533416550642258205849844721812490618887591510930643767345217791388534361799524875770861320430089696734480822189436589969694812448742509383464832337440254420012363700066653319625580681325069040536157756575077107066823709491038413764901587980494678046025890368989733303067421988473453576088869628721947801088823668297700001031248721383020765193593778843473862201867442668111245577342778485021003078014552267015781416924957251859065792191715993240435390577923441147897277000100078847183835054835682048605000181420222113950974034511947071121834305149256903376652547010553563279064637522768364053023883572489096355094053404609712073372366227299239545915780621028044565951239201590320836259297003116524004654933827341260383132393856184013227655133079497424617138145851858810818041435955111301782751001179623147877344334835574022299466689480780995932747939561443122231957085852180955460580629303313672368366875648667840740054503407510229558143165406944331176416578467010045)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [42789531804390510888134505470839252821249188611913332818058278,297428516934245611226209319,295010370129103360006691881,166173703189637101787670385428721015854,309521907705489559727774767,110339333218,110874172515,2535609509748563508814213520493,2337513710559841927693408279664,309522350427347328759078001,20284846161032871924516318848425074,115168025715,101209382004,114632465525,309517775202462680950512758,2535609512109710710468713061526,37783526058004213341336,112486948027,3733781919438559667069225147581,3169340499331282292443806964926,2525698738978848183778019122367,3486308759976618446889656786112,3525797111177821447951516572865,396609387282256687631588607625920604962346813234608663436267232456,169494257635361510844028435956245077193,152738340438469467284614626496440655161901146316024,15255386704402389134323853353212505493435358462,20771415992205140432098727211343109,101211872654,2416692303573204730794384956816,396609387772655260708673042300591653650445751992605182535019929007,20771693319789193640304440762834354,396609386889904893865148398656196316423241192611292746803425975745,2505891697611853758122102267331,362053791946310290554147580798219530873783564124800875630010965448,2466267939487315681810770140627,25962752021863400147132921242688980,25962752021863400093065536457973205,3525934928721257509071503891926,261155133526665655663467991,1845483489372079382158806002199874447170716260445024264482773139732830188623928824,50021856579959196911598514572576176207548946598233299592191487]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21654236472362126746029649720761551174063318777110666507501652483178511434937890010335257502377629245159476570594909130332087920957521041467948700979590549891210868046025002098608345909593539120011276267696409794256849794712448297858477822407915194979378181574937945239913175189980566551493538822374232232234598019935591900358308504990324147944119466522802689169912556782360913891622518475165577985363527334135196251977910650275978667643906950436404004174019907696422373110204981689589012104081829774402842290006151770734972091908267012934098986893078822685118597136895372221204778992110960348870335184378499797203981682734799004907860645855814790694898455959456822637915134333214678012466300834652884417630237651328410560861856033543333955239511822923370554755590248449219889112709602802246301441418308781035288077772327188044441121825850243659367882868648736953397096039893610607296129672855956125583629949039815681738911253410893083656102457983914966443568011921973449138995692410936075857401914127116005206725397802954913407475284954229899525762336179641312786622792418824825459482049607301820372585683301983514908681393994515385340469183757685785809062611875072653298463732711432477059391006843245977843489126049854549520050174042953160170888537725211016449536912513443725010983388632043088745275809802591429214951731744693547481143728170938109127205693587447683327974112346924611955672438186904635946874127576954098597210767106357919886374647808659602716740955791793338318586102476005814701230610334772984850442543734630363505979776419277328866951291590932903630346452593992113053764080138650760319908378340999306059073002176534914028095283326460562945348554426452257461488417105005637611237451875656628241795877916850785924905288423851943975085667246856312706185126944421787106870241174490690452881824910760926421469500113623386464509967827945037454060037027729340643955815215642465242411977541264085737731862949968894756751303998819859224812578648755031775209078651284693681609973684913711028382725402733176394483129808338942580304194037954094956858958897294768346258387124279295379757070077959524180616466345520559678607290606191512717697058232571980095771680188047080697715569008390300289282849802308552650785802686290419594734263527463196114262252203966356314082420397252664609060580939380402963775108133653371609590150637448459026951466186910979854773722554640954147126873849838060339524334361417823295569117268574621594668810038264275626975140248454950461930417624931420261643500528663155052605768395157956500784543814070226523880700380373620037959987227717221562364920711390025062084124701144165892696207554885709747750154387090367420865936444614972131458669228957277194721873498015144278257777344999877442198747398197731807873038223519212367547143256281702397930261966690509022738450982062011700478340756836963367490905532693202620355266496261663021962511894821019998793244496)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [95841590936,237277583079404843588110059891242180255,113021460128,102284041889,696981373615926288814909220071280999538343,309522350427347328489660072,3783299521305122741461758975657,3783298311640982981925326921386,2047375331797450693488095628601432407678765,111949291313,5223214782010323599238232647183413193478199487707517951927,2900663432448319420,167502200840368185860079440819627007936,37339615071783410507716,298635670749404501880971205,20771653708129330552812377542401990,302259202013680962824380359,308312096280054001072414666,2139414292858685480646556491729,1808415543712637171314422276730826494941017622321882059959109878622458164489101271,267204042215243726046404569,301051014243997462827769818,30993433484732839216586597277999072,27585552831790244359244673040818151,3621230590160052200,31732021037371931009001,2139420336602033732033748541419,28640030164507824100883262134853622,36750112053307322605560,295011697808224134318661625,2179001774795568617424694124538,308312834257920928134242300,30506001942105612290022095569297405,30830500685095895032009041818558463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6669325482765283110396603520135371515975177370629920846133632338652645100231557124030180483805953240686625489490605173015150829972438809847693609958886811084972274991202816798959124637988266004293160962049843313559052024094775433498676620718249152040540016246200358725359994656326462743904331328310909372029713105400241034027522548658432976255251769165217534756613754722973858932111220630356519511775900992548565211228455038652155049655800165110736805851866712670876167236198033044790797282345850563013151549214124410770724636278228977898168176880456816960448728516134789112338631850368757780110897658001740301982920870204539760402966721155346909873505996034153489941874292916718220408509395824007407362350445071428046793917550614625388986925736930274730333780699634042126218882227646620737490272213083370272371984642174756726459053347579208149566358040820865322759453611572727513828009974212502455063314008670411920330408592356897511511138638544896968524937450899603439363804386928481403701352762130414472216851114962314545634308701552631439875542856360176721888793227732096274957391033927533929477848130011836604007375513713507252870507957514826957878709568570451522590366658251264343527080279913442863777207633571179335674390270121263071058869916051269662302305222223116993854935587728665608002031615309700250943493086092780976915544958894225555932522739983401474454900644725286065992602715939819702194788576650621816494195918266952955009376630061042217343836030288167934950846616359702951150301353764484665637029034448446892417815219895304463192250864155124162297210150573721033373217680238637932679143229297757115112363952248063425556471447341090148151981665589957669171833471484827398812113256322332835685628311363752773414118272927326512964257346756188827598187435942480593261449102189652422600829315283183598040494211354148255164960303466905514353631023678446637528555828118214119833891803801686394606831540761144721126140593946970043393142365122367566108709892091956944419477898190680304726224699373969980076137317848620789912403094351293090289670101467819823484501311296609763114763904635265614399136002434090756215129898516658861450687497537864574543894505507678847266603619554735499214141957781208978201141140724470230389209219644785187336581039948961674519482678367603734293791138644680999225884580836678270609404945034008594894122863184461957610566168583087049348091254624719696595518049849849895505043371086918705892938405684664939332931142303452779528390112627248369165935002244840954351537990910431703955361973110758361597087422573295524130569343582950570602988651959710024675988126085597250566818085124318259058095604552825003273947858252311708825402810582836566239909294285682495442001381410663238665911387258237174117426150348179761327666396741216779727622088692741845256976197365393302933718584860603188148273490419288505335685)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3763488853161065929439659827200,301051014243997454774673409,1897362869031305682240679273038008524532711178452050727634062515426844893664911369,110876401674,92084543500,113022509069,3909566521305735183,3441099793833664528,3909566521306521617,309522350517476503427227667,3333000191993847829,4558164037853519894,86177914904,115169992729,91546624026,111948767259,101211349020,309521021829358088429117469,261157642067684695001964580,279293744178296237845061676,111947718702,115708043311,116243079216,3441099793833467954,543216461881395,413470488450011326327758904,538817878433850,309522645665377284733542459,538809288499260,114634432573,4053725690921361470,525612734586944,101210300481,2139419128709628192471013138501,3733769825604958437173826887750,2466237717226872897385677889612,2828601454055202894,2079929089491877701312470163537,278081423725371495029710932,3060342529211794655077980971093,393664624468054,372358007887384040822153304,411048357058066173695500378,4630195248981483611,115170386013,3981650504697389150,3723869932510838033847187841120,305885389230775280165593186,3733781915305984538622387298403,5296942208059664631142525230886770245137858238776175730801,309521760131528172884664434,30505942512520507894589773817061495,547622561390712,85078462236202976420017857306657693818,30505942512520507606339600282034299,4053730104537194626,2525703575124884535462131933316,36601799413621196595334,295009779743183624014012551,102285090952,309521021829358072054554763,116241768588,3377206820907361338047855206542,37340551996459176796304,30993433484724132335303426693505169,308309292032646041167405203,393664624664724,20771713123204816301605542233120918,17526111601279579430322238547599515,85075865770822368599975559560033869980,268405146561409287078224029,327668424646815,2337496786336146917072230195364,111409930405,91545706662,3387273555357886358417650163879,305885979526554850129715368,2535602258555117275268959969449,3763488851832684163550658044075,3723874771756413820453822177455,2535602259293131199588933607601,2228519375481486008107172143288,116242686151,301054408678979835053252809,113020543178,19797543371422103634332423969349851,20528274693979708235415436524560605,3763492480381246611295070232798,301058836167914263832043743,301051014117890070554484960,229719520333741153487626465,20284875799048671740443613452083440,2228553230422868340097043964158,165506411576917374084186690055894606082,2535602259293131225977212674307,2466273990020489103136084238596,3733733552221550857218802983173,696978715159736631650144885105955707691270,93547211785441432194737451414709401635160091402531,295010370147111160102134052,212691814382254350476003811675922538789,114094940455,102283780392,28558900526089675608296515823444265,28558890615315806407566541582213418,4323598591941189931,15254194488525728526929091183092013,18256347678913287934654244387070256,37783417958417406107954,9858089164411217491131970223551321512183079223,301054408534926234663264569,2466248598445738116050577989947,4125695326173929797,3367302095947641991225313730886,3723878398533872664338930377034,22717170371062338806881139238248779,4017683700299800908,2139420337929748923379275768143,3260977809439727954,309521760131561166825890132,2505891698054629703074910249305,115708174682,261158970269176840963727707,170161387157154585189711884206973067612,2476164204180790063686679863645,3763492480381354750471275684190,305894982168248144163709279,229723652836803212342010208,2228553230421985696149980946789,111947456870,696981374102783336584288512231770889920872,2505848169197843091267099697514,538817876074859,4630261234711535980,3405119383649788269,85080409288097755299539031581388317039,85080409377229438570808282338099339633,637612614700276879378637357782970578440916521506709880,3387150241382492785279350120825,4486062470865822074,551988664082812,3387186512698874105117072892285,305886717450398385488667007,3405132584231772544,34399838300349620723728113476444548,4630248025539617158,301054408372735060392059271,3367340786149004507199608332680,2047364698541441415170712255066095569478025,205376111140952779020607747143664017807,35274390528624593084816,85080409565408419409273415886410097041,3723878398533872664343494795666,137391190420599654524171460926016194129685206802839,3723869935315049426208776003993,3773395996563116707419159273883,276875892503038181134442908,11062394778565036960462012813493161023825813924,464033369694629,4129922732009881355036944900518,32470161110855148249511,3367343204000643734258934489513,3783299521305050677263940034986,461828554846755164491030955,305894982708768070848749996,3060342538067312797524101570989,253902021312825652406755759,3763492480380868238557358760369,464033369760178,227301668694507496554766771,301058098532389076026007989,168831915574386437210405419417130967480,305890112173789270858408380,253902021276796855387791805,2178967920740494672309856379326,1851340786573205404646491160347910930571712,2228553227175755047148752347586,2505885651211994240328923128264,261159413819881673613484490,2047288275071379202564536148503400390861263,212689218214041012613627259220384555473,213350911158652800849216742856032133594,4630248007016653275,212694573364364616623779947950799593952,3377240671420984715371491238370,4485992089236021731,301058098586432271553438181,165507141783267514213567019254441714154,165506411458017094789034281427580101101,30992789678532008598214867998974447,29517763210385475903984,301050276302176912354681330,80427705743796209186721612236208447987,4630230441943572980,3763492480381300654496773186037,2069063687855008077195424680242260890788343,2525669720921750189614031708664,1377625204962054981138424988636404317823487]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 136103239051090214388806138685671815033520892573827274849721025022653145785319522723571882694548817659649711376021366840478331305841999714274409216438397847543045637034707491582779074033815865725730932683523945433479779054896989526712702411863966733019541400679315986496982868099169161374570247320639858754418548348143647984112332650882281936007444991394080280191318847856375575872528719483752442728717383806676590949077464217824422650329278437427677951317556159853726087681706694444679619826019402576910052904480809106685690575088737504932426957021250228340621076402178976968802329593758065660600711955057003131625870475231928185246832553616806255431396301166741973568654931838338851340076066542365131720233279137143050201776843545019432287226018152504604028093203842086883039158713593276876186667343065480454693787695371883083293286908287275403485595550896127614412639365895234769372437291971527268052783525471589850229510132572984863618332717653239572647293976940826848496560710204689468004548451290260449093633525101856975203404805636769259864182588073646685823156086124328851001253647319719329851451117617721848418595210062058940455282232368617203036703939922138458046554263784430036876253941920415298827051062297117983553410829806244430222791212052025366507202338628634613950335179365207764287587345162419755951795200950018022869654316896551644874251071477161758179900137228333178431570266169716713760778153407717161389271210098195132728234949076693002173388608002778911438856856690806429077559844420113385555603423570140546645139726708328842821292231121906182216391014985671111326208831514481107914904113252343507598795878457317050466664261844614042984776152762432211199095129610148173243170142257865551982537769979584951361128764348432537821451233642573006818899291937621723570514386384975442123964444056147025788493851058842519673755400419403025762368420180395961534690815497611124395889689303785642074690791769678019913608290863590702682008743997695803844880453941527121226280699198524472080322334390184631621516712973682450643984838552646672544143457859166692897211652153346940741400145330195691070479242162182858697357503867598838547043085384620688429422198549189168830321125845940567357675855113184329744911055699108533514870520759224119703955095645311461023697067048869351220113070975227519596001134794147069194081431593957389418732309931449082263816681594521625933915075565004819586456291396753576643178930892682715795924086936693169994276540109184617444698200074821729169442902723424063418819530953344456492179926716287672992580144802009370157605418606307724587070574198820838273718118492254960173302718717171189628349695816232263557932593015327176127089423528799730307805869511387993429545150870266304574440525645491251368361492444983343937296458238995512623808216840187620882798764945007808192467368244527920066145621832240228548806354197385059388317316417612033533573363435295427985033801904442902828895154790979774221941126297350996088584884834639280052924783969447589948157899863749567625467296768678467098959705989893981107259114187371655012375968272765778031452302225544905268004058413425211368559640989035684371787043929504406607927412984738418852950027997748722746385599373392895619437970450494033743203491567985085068703296080954414354336175674019932470707083615594188059636212788339521914083945841933336693400573620741787245484694900825559968351653210750354286312886631900238719919498807795214932512778451930322593103142593112767115375585223245662951970635575699428544905824459429686265550144845784397576769531233322578631963275477587554033828813075661400)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8609116764865172951459555762766826943852716551,3981527350535791117,1203342803647942690460396748613150670856727,13357449528459344740454269494832734680067910202588534625336713800998807043748896907831,33650464503393553621560,696962762638974782829834699979537490387515,102823141948,168167706273830821572112055185643938370,90989360890887612697430911022711485025384006820428,85080734143377154207030551772196119119,295012731600610368238527057,305894244658814945802494547,276875892503018377040208469,2069121502376488532259658396730630276260438,23762162853617411596890,3723878398533908695342758240859,308313424697861878548537948,309522645521213707139392094,2535607095586705494855033201266,20690444804067686752259155694723791,309521317409670403855229648,85080734133502650473727616095751119571,27666474501114692461457323891499739,3369037809536082652,9817686608908242480069699531580129,295011108088938316237152995,309518217924320462598316773,170161711527160271948743985524848075496,3909592909584802537,37340479921228655141612,85080409446555291025315261403993481967,32470161148255189770993,37783490024808610931443,33208156686498232378103,2535607091159018465829089354491,4486128434318418685,3763492480381300687475947512575,295011108088938300935807749,16771407327461332594139393022149968706108171019,33798488866542830002962,16771385549389606205713556529441638531110544149,33798524890939925078806,4053725705950602007,9318321265368873911149021615724841558600435135439221465890,30992789678531565876357098164429603,2387020436816935488611519832869,19473341769107181990339800780907307,291385068013400438760284972,10304702164991478401066422056657711,2535609509748473419240485954353,3367337155829698741366789120818,2535609509748473419229479871284,37635573774458804380470,20203587728492718965585551045698359,1393966072005891313583303992896390014182204,37635663831053085713213,20771713134087215055784415351219008,227318677565578017557153854616320648003,302259497341747723753038660,2476109802223597352983478248261,4558137662456603462,37340551996411657495370,28162535918188273711334195550930434428589877404004186855369089724193743708,1388520224420263812697748655451297620468615,8631778233222851401907958941755921613209529745087220687758,1393966072005891313579614427823081800901524,25962603507745050052983010431607702,301058541002001273374516119,3179184777706134175467579646884,35274444571820121531301,305890847160848200053203880,82955772841,58490900147502390790198005455852807083,1393966071681343049367623747492276603757487,3367453216250228667713392878512,275170723114814719611573815743854814132,1043089252669620199629628498613803935535954478799933260885760205218025551480736479953040155631,209398400548728485269775478216646194060559988098799835253221147300634539487100668104975359]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14123399269747638099321086337098244004751845128876448689230780948335058238648587534088586406894906803833343325075820024052445513420960165837290829148317708604117744819295734167414790325691842084502761497850594649204582540817530330067934312119579673071753683462516740341670017836293857737493033624257171561385377548537873331434570453360299095663397366787255646661016563782045341765540839702782288748196994190411865098325007192151170858925931117167299411810821131123558695863150153394002132590925219003021094385923839882584891246679197262966793077908423890076741297353753511193612020686374840237727813797233124093591748278981618770303300488289855817612113012546949932644645364046927647729833032802286734370071736875599523930190695248836811835425987426834254746133717390058027114699273190915790176131685806770882419372388940570740146366143324530063722837245022812059385241485490015904004532881440369979401442540571829473542055782465356896583765916261187379554174145344983660859702813916612136758588750921921978772954969269348588035528923743093564641188478022027508476878022206267097509077468201421241647639512517343325070010513102169196635837411953358367988773328862949836405708166156135974021540055536622492282024443067661197224358508770888459706464109073067362657984031005592275210805524721057885564555356881763259556477984813727886799173474825881577850801933915467915779161323750046549864267494570976273371897795624164948922971460839946017713005079609769377592907094367926045741636280518556088171272987723562173988590026561388344739840451559377942006640316800189446142001369240725374550114588985570203598229784397098047165694835845042059417267878664618237553202797598972070224812210969344124366985748395833208746123360515229647110518359637260688999571570875959179981154329540030025221085854251682395577279693046528146471869213427212625281654267438823962759765852460765971715709721600620114670837698628755138572976901322663390577385216973560397915938895676477121675941110967742463397579550128154188620672846171252043166056796919121340425547330716754442993246531140699631983837645215599476757265851564240930227086257796664154751400232073472714940890609601981066174860273685756366138205245490063769504477738034568021436708603085295029173178849798214683695485328508271482743777293399355122559445418585681661245767422796183211208121081700942965814397089714235252842182647217355753490428581691844488188152717130681272757685836443249236119220858090945117664201121102537101735433736791549365981655492710361488578853852139844153208295506113664595859409257001094068504998603160520798952550529382080564391081578011094102282995116227267937167242105844668957344307712541673209012473918344856345381820781806304927029376842656957239205486801192720566033733054886361478181640609001483873345947936507418869922228144385765314509434676018626702875655579937882496681017943595136391481738254839941139354851296689172338393022508997216180096059283347848888705211767889405920698754189841009056483158805504486304140111130848375164833711200304076556316729165138)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [170161143768255052534732516515558237319,766338759883163532131249006029093184024580621872014485,3723869934872273547238477407384,696975387951878086046353748768245974443197,6253339161641029494325321451467545693699802522866835498335,305890848944425402276652387,102822356324,696982703330798934589699265315005591987558,1306768704853120661116066561832734226916712,11285532918920581723215765272898383817645663613,128159419940173977735013760,4558128864216098177,15165884363526664913933218418854405305583412613,3367308141019678125708655863174,418008983081434657056441001135690620090125367706591537512533763487,1030864052447139639864168294708157855251325936730196185881417902004946350515186184465236338107,1043088257780284121229160276177392035724668519891586876548628111681953182321451160498015446503,14319479043935595929981761494941986524300647617103745775049048299168572357818394044668623022335487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1978330299918282616229297601032421703238560799090043638248863050611699487770757429148703916529066389276205841285462980772240799740458136647720487780476764396307284229141294127921983056051930327042499796116188227265841016698145705312978082427261619592283640304582203827400774491122628135079585563095485954990725409092179047174079776795521335346879392116316200085684568790246928372643889737447151090528317086019360343493295860835833353108354434239286082291972315130195689361006757197330614424840788052141056467286293814135186221266218071643016478832450802095416143081800442439334772623037248883937205258750568239015023677462191378814660937788800568007588031823054804308268016598272058002782384220842425729569539400456249262243747498439198185111379938220046826982402997979520103682832349294369525601051096648136201894770093031060525863709943925713650288053373629691832626628358072152558302185182574790916039864384917456698026032843635286419055230721127646101642858907301331064950515320690909585093397516626786769222944789438842662660476960563282016854603915890069122055635039788288522480367168616371457126276874442022046380991186399092937307428042472153270341153632491177236637640790029006291076605710348521938507872041505694939696680301383053634568869649279975778679535410010368424928829243988550289889977409442854347029900920174622015627289127097896498020577327182378648146952343757979435061106523515792071181857802852097499022084228178696577596986973159152435698453645175703493707141624387190373901547380144150719539613100216920085905502796526077515708319766999631286344361491098371218054343182976542925037879157905403036497072572665120705540301988194286990505294367858639275927016340949385425472358458207164044260160389195219030177955783895932943134887587312391572994663260146944582454784828933362069588755828688603408054276031256559302023897077533384676108935509760615264357357179010621556465896793227841737405178889801780800552587208172693789203507508896668340697939684611173255431475225249138630845278937295101394441909979356769911835638447281802455900938232233151920001253632645270184860292619605216904829072967691835817532701775589446160131938184811585783418918080556480400307434749028302694000074917252377518290457420788777144753862661169487507571362139495723518861705892610487251982734802928347140613747960264028090091086176428407721047238765417702594504378603600029254828259362150375576540967156545436131248026058587347285379150084944835259123564941542271446509439622094168921764499061568582146025422310196453159815405750555961330594865892694105316179268971569434887652083775886603773363771485273036841442507209943837496103346238656996282919350426168080959232974289947620784993876158032298376071188843860689284844057239381248191493368468004801020785894169283228213559318077163314365)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [114096776763,2436534410725430145578361464385,28558890615315806407443396011271954,27941464329183136103464303554120079970708800249171955647221163496269031245,864220971411283,50825227534324406443157845764373343906832518109485360449300354,1875119929628015826400852976820234938415660392945779505719085897273107731483600822,15745703730707818634855281677929652462367156156,170161387176995477807352392929375725501,11419359170177658461755825555295426930434811842,2505877187550125012810652821451,228896475784669901688034150808870257469544226773901589876921661886031422695388,579279477569615618193962788252520004592968712099428988870376171502,29089690783924584372350406079293465428588848039762197141223694494675237070817202349470143296236955478054628152561854956840959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 38738799626335508306299095306154586432047124976913392472546468538486644178147455981533897372917505539850996611952391900750706518831055961601190257229820764621417619834548513887495848586297491159312909668991304780318204561392393009678079290857500162475192086135196901460673486378464787073371688428662850111920736096484197114639325199609159427428892026157211380413060422052268729060605339203199723536416786706506624043845015548866705739659839399897777243016173712336415206765292349719286653449172270582069128765587252298191856902974420523029840211605947199127252813272646945793242339477078138645826017721133651142535646714217972955071335145395439427269572734592607514337424961940123284081439635027750817360361154146718531309860882296300525700286326675929519173677152450882155538610485043967015006518768912609536000992147462078187937220163840071531250670685148545588500673716823200008683334076506154538654822277745418377589810620471137908613723253102155128904368797354985763028004418119073135098316126251610602825072968717064183616668301544006804405363860325173990676628478658091010012680995414173460837216010563264986499289010767022777730703192365855308808286560030541831258571009822846214343163370575673360738297889513057192989525689796562105417399145097171750907406894268345930074061087775561288106425031327691630084321384677386268637846239148304078292541601984451729176655613274343750435895124265706421475877119988778106803248183805861794339369121281787628199297650535706989724224889416041981151569469534808163923563170264919235756183366153877311875598508934932933584120339270120383585925504232199242441939637676366284651367070701733034615061245470023194449743493029966090287431017079734147010234520817961000625758788129023895003286307201023055541428833916002851575912001795621287267658510696248362463861794038637896585104704188828104794851606313475317411224671269177629772389964332249037159853109209775816289254415003522423373121340336157515502452275060910100896424069131371252297459800054930246579555234606511926705061310557412460424958508238894459213432601235047277342875855418358364999668833295476488211124626613700764869937454165052016682854311281173978059045792399057068488136190469687902309085133230305335493110091220579829409197854098320808908961139400529128663750854064580712143434948074168031549518260988756654786703569235803261689225755962582930331170823533266643858900978528577302585348007082793321736026859864213036559906355699358477738963986945009701797470187716825950397161623426542934306795484275434502732360378846757153334108495117606920089201719381985868240468864716379392733595749357860230774456319649344874239721521317880787850267757242864964502566390671882972949167138741961670271718724056976519985325310234267413601056384725189195809856278527253174422508)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [225993748123297664182642430146966595678,4269801720039975008,4558164054496520289,20771653705711036570010122649643109,4486062439458416746,15165900697084577683212991300057834766845225071,2476109802223759482598521219342,20771653708129330787032541903137045,302259497341730100159818006,22717170354137377332263135310555415,301058983327531287866419481,696978715322035523773821349377396588554527,115706865952,3387157494051966750919270115617,3152895787706755363,302259497341747719458072868,3410823282370031837067251726492791964428363609666003100992053543315751,58441194949686898075944,512428528085291,5709682301696516845443603174216382146270603574,163513948826715592325604758328233830715,2535609513438380744113234323775,35274372424054317787456,35274372443847674571073,30992789678531565876357098969737538,4594223630059448644,4288379048182891878979671697733,1897366487975846542962225387532548606861427156598238191081965150454831505287031110,27747218134252147845448,3387150244924393752633693907274,265991427100954327112657228,308311653612226236653709645,19797890041791246993900453969013072,2047288275395967057894539212131096501954909,2228558057861086761056303720798,19554471415985302552983754734676322,1312278362846898468201512376664808138582385,3179184781838168748804972128628,25962752079892577376412468519676277,19428356521048454772126651239643164756444240822488603779301445747586417495383606438268,3723995678507222218809292892546,2079954478262363281442927651203,3723877190198438995841274096004,261155133526670056931207583,2139353838155034741221621410209,2535609513438380717723344644521,29856974738307892383735692444314026,3477168185889270187,19878871016161662098754588254841272,696981374102783347463882910898697907349948,2179007819424666690570567657917,49217995226991306189177864105457600366148682965777746046888429,3050428136091370625695794997742,10385792148212051807656014795909616,85080409446555289696609179166680164849,2525689064472805861821340199411,2864621454982064628,237277583079410889398664550437978122747,15878827562727825330490949661156733573448608255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 170548025572524162127435498702906072673329365522478334944278709784710985641520647722485573740007123359632427003357163592528553691586973705811361904414621729072515766000261893328596153635540792591097837919115094869662202721237873484016124437691842210199270512559188154068704749474112178037007074846970215731882476526228999937611214865466694629370597751716848411163198594367698936166746062269644053870229188181217532812715158321219635329652543850903878897542307014246642180808329449066379529052602924501823115119368384019198378351987765591585898972623673948230330452823536167506524493186708125579643937617190989196233657343378494041413583367952803547970945971699260396619128841554422830025912920563313305494394802817486415713825222205032639956756631020111884784423192177118473596635250749072978039445512659217551197279797515792380383367944183892151192217663526561481474367058952484619275079687562987113843149683093629529087606631032730989001122894941708952812860453876415127867893316760029007406964277536611645954343929011799035235082096620411471994455250764359021876629856152890848429475354745451660828150422990620063077301768448541537405507133141153976199279655649773261258339377111955527210472318009690127119485322401854975911692039503866205079255487345484475592695968553452566724911142474880057757793434483384607121950071908367107448976258780599025156521207016782289367762574579888039858352304915479261288200002625784563718936199265230783581189522040898347379393974260790083271497887501679485793632337422909891616666720105875988678128459151478990377877041042941403998502107549681862046724076689563335706239291327593801057219835687837972774099265318049671454453667159006357528536573564547148396140208298833074499326804794608243465761099530110597820649503658196448901907677085981570194079523285373374738734484761890140432688817453231355418892223564033833553683609223479473009501756728166417614720544471725094182758381357846416399199154103702042795070980514193015472298858168033000985408182628961666654906519190355764022515247813723581000348377792401799135113839416456737297718216510299828102479064415850245709676212700452544720708845781458058763352683955579530024234400747758194858705573534252012017818893923333838027054418458317104989131858505135854256757001328782949515824090001595648992916032277524234914015473226932783211547035431606615876308156670234140509634973728528033147287111815178194310678252485616917888951784026408232834350397527052565495754459722652692917132882136480835547701114299870063357982790563371112833623808706012087678017106365739525246706187460707390347395966156104572717524161915730009358178929274709026087914063538086787664109136391418912013744112470382018541612938706745993764692884054698371734442474314393524850741497394291828594562013275831696958131423604663488402145278398174275747921570609438497491791648830871101867225552248239990329740544182699012103379392251735819597852821326330627772187767260403001705140856917748982515332308210843231001665289066585)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696981374021653717518251031100181190552064,2535609509748563508813944891905,169494825839859850746049132513605593605,85080734133502651802055275002784918023,49217995226954402782202518921299266162043203162106167149341429,120903798879048162997316345,151279871043618473493724145106590477321612292139776,85080409327713050205361769213288131331,3733781910583041524623105076048,18760786446348408603548569205095420566860419812655214305994256376000091898152596155239,15482517843998119363170944779908938742945462554543195110740593659592466595883235027925,2535609513880561791650951244761,11419370061872261640899817294064238734451944421,2535609513438380735317409573865,28272990846015881404442186305094614919286075586377290770070788644793232383]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10183338569914201083423481016026424106697390323932836391519091399842230359668751494700054748316010091781202918934700527364155221480574366374582087868245227552082851786074974022810135553687200324268999880499287181153459718584291008542816122160550955778217818458395989664875846201124088494722661523037718071380561692339437539404682940132441129935214127995576741440097879713288230191262775786369048683471595711955953852835072252724058048178333361663700303094135475312774080363329213068431028195967313136737528131614984761255770510649064672615198686960685542875148252384146270699019921600629037726470200604254982944568915818858346222368385692249286210159645626161025764720885106175205356225011495699305003679012344336409042243251296981515782425395999928981223794184776881297978362968499874020598148090496028363062017258701763028038521024763195340518845843466179184556212961882348181127978604483740303207250988797156477912198220662418317751465161611135234994209956787670933043219534657755402780875373295025923804850711846912488639264643992120914564162397071642271557212493414049519657261639366598959342408457971486017971884694137942065661476445215555135954054139732215099893905746698637380874367871979814628684548952957458020322383068335373143216437056032281710171917836925209815670477787912154836271218115294734780252333905516449081964519093182446215754123741767616259028283820787560815906802299992816566421990435282717803270666875770584516060695869874603970038099644889257463579730657108329035519558789866227925512653141437189783189622344528326420181426969714712227177608787346910294307800749148572874197487077367359011053913819929831299943432368074999799290602609493002749252293853027490182659028216008908433909480814166885624226720348387518631536804816179360728487526706327550812959566580114815885263362838990697684807341446389971743741099393985367444964990746897623883369154608897951196040786682375448452018316883096226978999587268486921992443444447450966605679861871062581654209201723487236725745549568023872181096368965849395227315824529342773028805708945842336539923890430909063200757286941122794764573313484547746332614388717907508396714318595720027950947679993773771518769044826975996656845818531178868933514701602818037155683029803194578638775455060131219269986339535626491648035343692005933859784432637409669442528786129317388571618075955182893393182390672891202431602723488422161569948547140197509335052684289748910368268901619599982912578063853594835981125359368043823058249299773139905423567640734370642552593417328861827745072169293918035478106597302877905403639997724942297123610826327286937487677348298341416955105316712899947106725706303362570173062169638157095244296607584215814087046221154791995326463037956438421563557890088537501473744876)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [265995560126508718927522969,295012731618618159744036075,2535607095586705459666366147949,5709649635920062280537047598425715604206923119,20771713134086034446171294494174577,2535609513881156660471224085877,560817236553078,3723878398533872664346716024183,309520579431803472500272505,37635916076618324094340,37635916048028336598407,419654487050187733608634647100667462638974419985591520163423989131,3260969004756774284,37635663806857926159758,37635807867068273143183,20771713134083672740419935598292372,2228553225847157128276899802517,127330230972053134337073834901008391843087067290935543030264719981198241122101860375866817,2228553225847193157073919126979,18555613971247211487010452786793927653337116111,1388501613280131897320932553352704697347542,8430667247133718657645602095125535509067640292,25962752021863695313028309848731109,20771713135295107641551540827729385,10201056660954555071555005802014200553407575329062788148727,85080409327709419738482046385229803000,3289483775310325736084339222733350523365028258829034571296835924798971,275160580959280988233873473608922836479]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 158566791246747634834516922484401277256206437825189155871649843585229452908488307893253919653461436419268915024997219091620062109350189523479101788643551700598465899523987503818544593314460794724113460329943629425527318779171782323167912756373962717169556119015792878440942734351804473748395318368098930854505092654631432320477499043563514773842122456511667411499656213590884032355528823998676088955280617325446428560376680433785916410308100485135968693971848127603525379952344900219330379673791375844712126366951694958130534541291541490360003465467053183000221967417685648327676546878774505684933069305009673829532993345049071562659155978511170977767020614732653710884060344896184778239897925916051094887999173264886088722878657312053953461941420552613420973517982085123169081502635024458857040334726757364257774733092163803403866927169183885248972692846226320879227704699651118628656861135325347320357617566883338698318967334609244199174449768840309821278381444184465304829778667533383533996752096986863705534348062187441311711749730985043228365432919312314792421560354207390139711153133064317887253101315984267228382449676834095668845394209396399555089663634918135528010469349232867951672722841499988107439802481482095500407760654494381001027538630965186235141949322742916975622515995079603402190033618312540647316748038223957880765192044641196203309530478567376441042116715615666885686480569149725673692494060541157318866054535939991774414424568015277284631265592203485758334578935259295368775255335570780466653619574835303080768198013376993371113579680583543606311661446187644277220628483992520869749786889184916207344679158899929844475647389761400473689967897708757637251541991165452296747818143509523842305606835120119472274351628846747600289607528544329357679719795725251291511806597991953029965556974126802895418507250734042553394136122851679900197281923422198102756676939748115423482691352161508108354075935992358831919944935159757428984648320248346186601758331468527903778155752660024399440515705261380515733389399437194745925904362047647775728751805035549509276863253300972166311399650938489580893434890396815258920642985422498495024956792335785362447784715610505795758316498274427861917894080438116333362603577772120836029684187163013235447921765318198467802686000493780859037675526756519131815548803393567091234879927563364393513554577805231893094595576797492904976605712409570455773639687807419104499259491994885178241627570216044319466802862538749090868538528762285375109797612143507972743464840896119733332256177883201301159918826193094798766302372831589794485206534636693886247815328329594369484964644923468087730597476830841387919454307872502523424996675661494576445319567879542998520558631459448408269702054785166246137363818615612452173287238573914834164851203043365555503761212796034864833133837892215043989306683076256313746786784776722801995032315451516402247698801)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [275160580959274943604685319674408873648,1125519960302781522809183180532030387459963552176942781,169494825839859850747184156176257068739,231612340889211071657205602198635214341563327282207098341563141260437834837753,4053593748449144598,1203318877138132679369183726364640592932631,20771713103860527412232169717477148,20771713129248412454085742837116702,6253336164101260362844176832442475063791823331017885888416,2525686645587860659281306333091,2525686645587860679074663116708,15543241085455704942577025762887775133757578289585504591475823093357676652761314373629,34536286567498055397375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6232362406458163318534415555357292588484010579185631090954212962935880968490565685066409737277083259123903822218865172092422488826955800333141591414400565812036153287487997484095733249959209842517150107244930060999298751136080981725934273934959677916144862696387152891350152002711117069888069962916026519182574264932865690365903721079989632142450759137227044941581348743798996237927904508677582154765572958767886812529683154301111071423172164676641113461057288802954201764826553258433551844891763215390612990646178380465940466855610720011604601390203006864499136610419347494636416335561595297533668988728436393335189164160165217645644372120261210881036426786709179839372008109372822310332279980761373696579648089870298622224140371539987338700932215136756186216489543892857905876952632090131955049473410661603137001686650810124015157331382705377810167029205912961102903929991299252703023307691513541688994372912193841892667213510035273609241805731263757387323931727571855200870316997616109226866707267402909854277515765967162808505913328727639628708011350546447789137933467308461581991591578703465833792954494527864681075369798007707865470093245508348070716180278432308402654765326749215787831150723045278254665675702561784506431933536618333459804177998365119344778381233024198958023138661849983502531017293787971925931267876344205726590172458162105090353388719131026337804300819169033781716332012232807477526887512210538590627911507116570677308748742376829051730389594706667302812995424821337722466868561524311625193366822492084794100478062895943117475489450848106683491613646861614050069899126650704261823699978698830536535467106938282457025279207117410494106767013556196974463063679971655093640030997491070560333430044617794848134487046473882657572136632900955290091408340520505612820873073775373851042470626938928278886650230447787567761923699164705395036674643740146212550882959605928328075570538720636569818561866093611403850368300980705057273757180740445421525244086612240046957858651074501338341450476078992260875228085585627327465635553102356398041438061594762216117691931093632791004797668677535760377131715224978463319009991393636339059148229724308479951097094978794612204146942178381565531986268599847291934396400985918752099542986433399659821154461308017579923559151300326029276373880271523071680494183360493813850901892593687078198953283699833119624514660116282937292761662862356093012885315011697048015876991924551806559923306861919184541085989419626775859827421338393199767681810723698180622405146388981333968711448452046751898480877804557434394390142189542697977129939875646720444983165126448243993031261997342237977163606025563324789808672275757961380094396852766145225823332656035420542923731122189543922022727069407506550818087658986316238737213180483692)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393966071437825365387176421834016080834568,3773395991840173693419877052425,3377386961038708142478320349228,308311358410295443220344926,27585225991437814761618774327341152,170161873994446093104884662605880504421,5709671416650001093298491197036747552300445861,26611551472499923318391359467466933,1897368296564417107248172090109457549956872258748812918209433994656263307054428484,35569538438201992589637,37635880019229707383151,127330231023945179197920540314989905236152134317398354734640773305355804857280361180311943,5709671415985387214280922161650049456648630664,3333000207026237834,2535609513290770745133011087755,295011697790203145453449614,20771713126829232270789476226216339,2535573241236033110836876554646,309518217924320449979265439,4100212171066924124447533019552,70000534785041977654000073588384765286125121028271379232654010037434160303657110211162214573902279111,20771713134085296324112199046672843,4053593715431584205,70000534776893833748610240816952385346928338774633594912946828603328360415873885037668809829647528447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1105239787508614798991113039950621885908226070651657033126020148665302005644576619885025019281779768703755890693499055407952356174962838407525567267648786883701605380137272131298625161789339177888244824546672199337645748613140832467583233415806375850090451008681571652921144411594402598126052803759233009866209044470793886056368540091177662799530921732556834709825882512079702111848639197987288926433501828748049031284745037844216392885947137351049340873117620398317151786702200985415574082255526640500636151343808553734466568799866550550097120645553803430021893677761781649412957914523754128618701816938482983918241911351975391972163895251208446667654903415519286760493741366914027248702531114095763956834695343449754651749136837930037530392162574536523496359844064930493016819583477896625421415595223021132861428113512259504612875937316506286002491747372905232287489483398294180889208316033583610889161122262971477813026154791822327022281233019044320289099467607913184006033149857474324042252142067259895475514127466453306700211518175652475227773905247868750961081740543872661793209335790566290928698585501217130665653904534564497814185684890704572349021151771555760353023974435080936702123643089897284414607354723149003662373565134186583641163957107521755086847063487219699259377962815394723929146224280173983340122977062791090048619557411854637584781291286820558109297627851577892278426196643579940926395923656435120612975174431964123651513389225363988314687191040685043442239327880290515056122940858793281187377141111990399225870833882068866655287748773157664366065457259475237305292978117537390642548877670607353309775585239728602108651947933195925503661996333759028109291146948064513032042389062688390627529364217898983761028340096739699395122461708663285111116405165900538650853090489885109912275813372762329996720317725734910265472867750956950385802666940296996843831860664278463250141488745265022733307910136467069809042763532797749982317289262856187093659447357106662564995213756440126474394753294753741824880002725990028022429210572017244745787008177312312163020400429608511543102150927532843150088881192122622238872770637579976293257495382418645786520385207592355595621681168000987088567570135993883378564859920414392278945577680420480472274900040055490137838026677428755515110390436644754221763987693136615183657489070819107130332633092278183298794010371787902116022523274596099011292102299011409845278202780792400718974043617191085260779761441755019622772442281158837804352001338752761403166920149163140506726258280062485831648844016105006176821559329888455483031730816875236110820529265853043350431346283823669533110459731412956359006682456426206890225129706450288076271347401105455306497788059732151597529499267184313395470963970738295624079178544080355083800871069012493384793492072457356990174190295012347157)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4594197233455870488,309522645683371894986715745,3763492480381300654498920673890,58441194852920746947171,6253255348171199155426061618891072164127484717834789597803,696981371668616879535610481117577068819060,295011108016880720856887960,295010370147117771401081498,2535609512847940792173610349213,3773381483992360453135567303363,170161873717110042143558576968635265925,308311358410288846150579078,170161873717110042143486514976281899919,3333061792829813648,28272990831202523395654947122109796337526524674437081822000379831863358357,1372178029283474065472492098788478952682397,37635699906023689302943,1897368294466245769671496200657685392788445722345951179674447760634115442146948080,509801938366826921363226182410674225470081161663205106640770144036625276002567448536362103372410807407926819917280255]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2272204650232508675043218371223567908263060448041037412756006535668100671126311401211999748855179289237201348809422994727881176095572191707916124778926816386185822314059253699285290497885459031965934082483506846323318096614269304189914150102381664404097404895649409266672217700704975297247127219488651319500936487317194209467986940108838984904267562945307802814898996875970968316806534904033354791595833600010897775485759532232065021854544813077684731638237445430806326371341450266875421004507117738948078935125134504422557164229723821126877562337108044836831868401649001761287237711595536665062596344603612238119752982181943438514399513419008266901281838771445296878702156044271501095985198720548610638729800201402839198197320244529844685095518413581014412987551818517018721560500892100191141092595260314901187517399617746605013863631085986966898045634085253091657664821478728001673358532665415399157347428046409946433767077641966395438126245451481705911682458098491337381131765426092104227463181105595434052610796526515727365773966694045910145036579351002056889884596521476927273217678000362164485875311088516701242691784656467035827669956798061954755446773131979831380241256791323876893936780744033415298120805752994554333509677577887685951280068988164184882417720780944619249381375485216259817396084982066197214182179139606717861548256770690819791686773652426846709149046695651027583703058097874786483281598548651498701826920440398733360947912187205936997896700727632916901566505682303891700268207474165901689801744933213402572221286171659978926390472756888882503541443770274342918590750612609730315756843770632369752791880515396426000065444699630882360377974499768042399921401191848310638986595881042594798473453838862858499738238966536049908791182937708875809428952326030253783546711652073258938648105679467568991869728136694386141940702008984975581820326734025642007204244737828389911510377101975557773423758499120848066339655342311611991208430266568404330984003449452241002889892668363522300056774740645228448638734688307648867441184933106079117426571958515722575100525222675307026720524249695626198214678011132061656439192670831330615903715577010853249613721168873649295579888357888916940505538643903127604462609979445122635275554924248191391570384789972556603649703763683423273266077104983586910528990442615054054961808637973018026735332366558927798522763649393801504789641693067834278197873501257075107448008437960240143202387543563478805093615262034660147164826756421622295524590514011053825322057220306175201782769259553536261738562190766408534989221168028591100391864206016724796106868478060120925760468650508663896875965831812009922073129797616590630654338281692686984412304151002484095540318760914835440674234238203101045951452123044505032388058026173834363953465260312815111267878437650313125380156239064340477)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4090336455013078189851198174325,28272990799936128412741028555718284971036430234207103963131725019468674392,15543241086360330572284440852189906476568996113290469893605345827369911432008121333118,22717160465124173262914251029001602,28883300214535773545686455465162125,166173703189609294426126588039360656782,3367337157157936372267916506560,1742395273742815926956245332824802439247298,25962752079892577412450061631665603,4697656368816718066343269122096283085927026017574801446077490280691521375026332616793103912199487672499189189,170159439827955167937602205390082029002,512264563754101577134913535331561958492590398779914053720973476356744438641681790080230961734498633082069132479968760,18466372864205593469673727424447567899274393087]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 106902158740470784254034045184901220804460289968344656513508971948212106721124266140220138052527094202683240980259661651634457529842977889638127002949095624530304237689196524624488380009789892746987717665407977980955563529490370169318458773817232063620785984221563040126278421751463140786131616233641794867947105622751644551353884654016506819646668230489825587767190670589369565238679958688178421603190351730580842145532969844736347601371553765427404725428321433861687838080743211717547452080580427987079980084266603466446528198922330332944343476384643493548341430940992053107593055136761487878420112826757958447471367211531502109626001708544792982327578082993772928786017822537302378609245054215102782746675587111251608808850926224746401019495327790796251532573083876205699845882596000746259805557919718566710114174449513692954776494034865308796508673603658458407520241500980153278707475231584716078148125451790141968695140057982488232254296699504042625657137680804925734184574751576332168884443814277445127262887879851378295668527963372527259950663058772504393506598791142592136369741285011757249004452355761707755314804451786112582772917609147510253680983098196649626623134147504418604039398919612725693110894085287099898035197103745260135395545492774413481868527319000155432947715301357103801610662097072866290204119371667044784023227681645590463013253191495126195214929283235062191953394574053059414533577736533696596460853432772146134007188431405210226997960125533591837370399232009591654199477036674552982593015900382442439265362365211787626646845232078352672822037751035805137400421307042609583962636944168710913799766793171151811082242206074730961785050172432681217586298608722988588741048224058924602168030269871207566400953728539180543411455543370368291112814592842906345356764739331888120372405149781554578001659805593153132884654910751722298589511584576348919168635426388938507597804444822372507659341576722187360856246223313983713258486958620109484882999280989902861647515067884054511201114389861323133356100352943455581226966631093959648086408326208475596253036715644986326557839252188747495951968873396405407649601984149992453020633332055179000680296479474570596241461486581285815363459870615905600387296543481104414411106741084740691492650511796712098409503235564686372679886353712620031682010333836690184696960288707309949245649656733111887499813308603439304376578928134636682402424590070617471785308816705334048463159477882682627011316998818882945563943938502251739766394451459592695949166339848730352824759680018095041717717586242393026435664916271953323360109387051993105693513262762585818368910617725367029141303379380920809843512891789852596023070662750469611832170448467954572649624029575752425224881780794281750004655582406837912391641455023425647632320959347558111925185616784869933437514697735672096097704)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [309521760077484973330576990,28272990799936128412474633710015301492528724455295257069974813258654299944,294999742732520198994540332,370281917947681114501868561583054852753889541663108901745817958190,45200429436949042405352010088474450011215254579215590622377775,1904751848412546163839103459686119428322550898665933139620359311350689080656672568,696981374021653712680776631060793294468921,18256308026141091786465079693555515,754331057167207212104915209938180958221350485939599175,295012141214655439283828552,252568654493521373645191966818897377101,26713858069393739003728,696981374021653712680776631060791145674578,28162158444373107850229335070114015857077193185336895443033276469175531349,2179001774795802811204803114840,2047282292328552606456527005912323101603682,152006206793912006289231765706030704293301541156712,206900552393192304171705722410760188687272850335633751313851347174854176343890940862150515,130939343416618824950044408346765571956,123321945666186998746068856,308309292032646025866491770,1548324404690320787090876581903304399893465742532907870684714367434092329223841714746582775696,2069142770024421090913625362110528729528211,3621195402294605716,33797804233620110849941,151275633902030752675248020321458175265466707228570,45200429074774321658380957928419311615793159478278947147495324,931804086687043296614729655947942796440414469804343822829544621496372728720119433071251380480749965817855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 759698749813170795437700817278728947361049977603390014900701008842668086276274570560037704084421199026431037216896607673349676421566760716221328050566400058665279928371780439808762838529308055401617288511016057721540030563451379501246610201014105333475472770379600918921438036897761716018968118730220957811040575173909702205558121766298601543216168824742360099589232599261213610384327197353561128625215076254250940155405822657962128879578552808452265826957465423303755928566592545171794263029430253015823288815602386042033144410872964270056698348959090517161547704674721304752952415692001609388368265044096750109341989797107542870652659727444777748810843617302846115705169872307491935903359877044281896482249014006164902208740855874561533666077824138151523734293007958630531904897697966091461307229933034584386498053955398142957501688663045132939355286752261225309582417779358950313934604643259528068932341270076149223007515322785175392320027783042134671072074027154834453594425139867451903498169468528453703405590746722654453770579272572665489379828605112008962671978722451928892435053025008857036621776241536520425781538161145218612026770546394661710467415514565743214246229736466858088135180168791440731292143732799327613112118356347833861649586426380839990668146801800013288059388596655615371813545895666525083455042835314837072386455884087023770272469045610187678310210632922061772922784315746978158158670577231816366779355101741259121550012852729887125803137745065491359242910815737235844355318821238831208065145398078133120260644521981657354172395238555675904801215288978816353439186074450450648935246237085706362223979142818135491161720612888115950929216850861284696611378052218067429985125060484841691588554713781139706549058478125848570583570907566155737139379186740222137664903157068741546139680199134343051737762610818467546753559115869417339985753582202646122421779198109235945924561322694309341273843828511255340643634170436682640403690204282302113780460487710598760318334110263745223819916777992868310316564585797326056361217253413536083461672017316505637842260490692401146714746658960634725783734176835374962031835931538563196935805520870960651749533756326031441717139308801262966978191721190223182277279557909910790538041385033945532688022238305958630240672043064558836612888284139964004116537345727271637038659052824196465346704477719810299592486849771766951863307615295363218165332171460528073453180189574704400001585775658008232302069066239961621634680770616198178349235424811959954490493621376070690688941302383563777536306425817271803311271449201886547518580295223550972797829396466700801555019803133838658246775443418309207844216574308195782755431484038406426300997778596824706153704409244504956120196603264950926944807298724198022185942082016881285522066258177172101254061025387282264363500)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [327668424521793,261151591571659518334744644,538787542874256,20690543876752105810274801710053570,3050424501049752422387882277193,265987294813891301225675082,2069037098021378679838680594260784024795497,28162333698840808611437422946590629418428780796012939290226123490386393561,15254164748946138554231537517640162,6130697597022384644687752352799506231237904507697198283246,17850382531873661657638972330719734,21073428831667348789636792324897739006961005447883205613358287036116132768271624296268521035915912307398491481110740807596543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 289065301009450169107040521550887860129973638008271847748825206951181415099789738925245133087224607725541621615143500632565607905706140572950367188429111207253917776841199880406171301546269986258953310128972227647150855003856587747539378983345789362562512276026982746305550545298081522649415880281632802521468111651526205148712740711637262019953619362675504455308375460667825876527971859528309676190959138967837203647864823475085639957113457406940268327428288943899090896421057194112125335726323895542076606755190969927502359609209973466845479594909028466206283915688097186288392824707035293359295546467636696406286361663005005381160192572129946195363771441063268987011228283009876116914197596637416904573883828798349912503302368960871032265085445913871390576398183316807209267211201055014135899407096850550498440499857816507781498619767810150522831524503805646152359428787270255534203307115965952558756430606729172672359071609424759485773352174743379903381859062725712754225149121612262303360644046649946460202084455592165277933920354760915395149488108219637714963970337068946815859082870068747666987325273641873880022875426291417277503213795179087599451256291097244548314933198921614022204712406050731160625456166896780283656655536241883835746218480923850366149732998144567119375668715598551564669523131371076156525605347402558731181582464259447190997987322475715425580788602400581551533153093667696367176326201453055107650053759463299128942794390430587224916301759229401053171651889855450068476287674719495939565352306713441918169657056945964998988936436933100636867902693656985172440318247369098364254982186322641242846730507465021722620093741633726630828757441225732046624777971168900971490546890787323042490042535638567261769634180853376051134136776637034144827694182009181860815019219478252601815870143197398161580004185718520131721983937721518247865529502703323697132607350161859687942084621537049093705850909266550893426824215073932104887584146141379279281086756419967032781745594173201443977100585493524901284691554992066376847356034406334883260855047271901552296964279964590684587009716510529372907330832686866053058780188344578059755470858461237620197946178347180601602486141106213091661984493102413711587907858740973585390015075782834504749558515564954052392243887022945069018730837630691502971845614181055552490374726774869918231144874787926878409991201522330888772535422222954851543813710964444460957602757624306624231026110479244747096764828653323573069012481431704209583520723235094649143738948022243626089319361342897979149717821549150038345582210516854886272094483442329176840065293562827518282080591336234067160835722151642178172787380057603191485045916364044740262249732853377309545750629339280275022599715863706039319968157505823392737804956444831320245742547694306426505708590349370440287229)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [34831632655246777530950,13738544065498457930364320006780606677332408908,332092512811597,2254150704003746720273533518983258851654316,272040188702045547884985062,10385792154261403776670171677899496,1252388665944710725471565893497861246728941,3437763481979139141873698128605239288982105285353740029114037972384529,15482428915673474676391310226284810460030795244022080495968370393702664811354005846814,35569466310229545761567,30506893262560675186602127021325088,30506893262560675186564740404755234,9679220397536312097135554548405518147987618595,464029343234852,3801475731665140517,36011575443127452580648,295006827147071980487457578,3909313615108520749,3909335605877947184,3909313611885722419,295010368921859365391842102,3909388382436473657,3909388382434507580,3909388385120893759,481642735680320,3909335605878340419,4017487970317318981,4017421996933462856,2720464469087763275,543190959209293,3909313615106947919,3909335605876374354,3549129003306859348,30108635455094245342038,30108635386924524419929,267189283504863284241677147,327677014588253,398123280267365522384545418252011800371291770264370016,538792912632674,538787543923556,464029343169381,538793987554150,4197618765568031593,2416732202847744535641564789612,4197618765567114095,3332927621004278640,3333035391398329202,3909388381899209587,3909388382436080501,3909388378676411255,295010370038993982719671160,261158675986180504375540601,2436561007091605847881825434490,309521317409705596817259387,538793986898813,3549056431244458880,4269685152475921283,538792913156997,4269929250501573511,4269685155698981770,4197601170159844237,19797929617176841428231210399316880,4197618762345888659,253900693057180352771144596,3404994012745972631,551988125055897,309521021829217316309449628,309521021829358071515528093,20284846005062992234076530401065888,393660598139809,2792522055609629603,3404848873453009829,3404862071351163816,3404848875600493483,3404994012746759085,26861179837974454254512,26861179837989486640052,26861179837989486836663,340889142705080,393665700838329,464034445015994,3296967002833238972,2720464469087959998,2720363298985622465,166173459523378544448469696753676827586,297428516934245598341315523,3188794843964259269,1822441184408178196353467169736,3404994014356585419,4629973125887441870,4629964329794419665,4629973128034925523,227298716170479831587109847,2900529283439934426,2900529283439999965,4630107279459367902,2900458905568951265,2900458905031949284,3332927624225504230,3332804475701967847,3404862067592543209,3404862069740026860,3333066162691521518,2416674169685748197033971170289,3333066177724300275,3333066162690604021,3332927624226421752,220749432961246611360598602913464721927106933508069313065776075139330804431870,3441027209422126079]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 9888218439070804607183099609488057957090366739713626483802960246367360903400408056118511109999245196646690213831054404220887779487590408056500573223681011959705831015499697009848068833135149282074351058690591681949603799087220032531588704323445196730622614303680820564581284578838491098209875352947547213023806834431226255276001004512141702420885234730843166030842057240678352145188639286384189572214712630617053328664145853001661988614558584969464286173561578904197794875568639875310795794221648619640308799100873887187968132580047365887941020456079859566690035374736804120190654974100661333982547541841510882825044628386088873041473848560397667501000551236573281348764382424405477615959396202915801265743787559180355414684307974298054457456382581598080767380012489276903016911565863210644474130886081059425299350072474986075466285654302522456904399057385146974790947428631368185187096022730941360010016182585147212275377487351068349765031045490188282036484919440455089658031717240030829180325580308427711508810878803963478682880883001530615361412205925564509099190397567496513670572221983792749927521491430041316322267768877296262490278041181134206746656407815369110974016024645432236765273810385776050917770351159539742281577544421447704871380455576860685792976561416410560747221572510746709954833185927951079812750924294644608253632034774087369970337510293138778453075547975928914608890155901265714812975224672890099203964199703462977225295103388207871113176601730510677653174076257939541671623852442445043376207883526055783437028575279276754548162666214224021625201490875076179828360094255311399323750856177390951238216758257944030000574514465038457056782933339391365405560315694637123832075944631826625015789200658877357635386062270409786184988214403645709575958520814720750182685814068718301985559190862684306247390533211286103008088318302014288858677582848297536979428374245679879788666607552111844599736095382783943844220004633669548696999504300162679555352356863226075132057558855172383510944731656731232067745663037162869781019170503389358842443518258858220134667751601264288163176421203913492982649572950206451908687142315897215372170710647165469121777105691102909490839496901661665352496761008046045656109027552299001354896681378430945752238541590745816752279806712298881041359112715303310848071040702357513653389116033709271656163282279415895915255382215675457060685585091536905883512873477867890552972670086628813522968943746470853822937530447862902679848779902584701308003581085009882704652331298721546256657313907012948588384917817881597331698506671675775605154223190888844999946779361275747626825448624071754864125995668878261302734109059927888889879398043324935378872867315201922414675032923407324710378325798751207424458953963424409488655059130144783997888356507102194508586190259513144134505493905405577499419464176681849467314002449390032502847649489874600594290253441339802956843832654226440961385785962729513478413259287269980126075111576623873756379664866749614400966521973022012202835497019018504742518271278822535139668093473196047768244014447957682295327234409126421977464946473656908017521554418931543600298111840653688267783006009270221784951624015849501)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4629977526081436674,3404862071350639621,2900529274313128968,2900384138241260555,2900529274312997902,4017487970315484177,2792522048093436948,3441091004450421781,4017551756753845270,2720464454055377945,3296967015181270043,2792359320372526110,1862040760768021310176846822434,3441027207811513379,3440890868369669158,4629977527156751401,4629977527157013547,4629977526083009582,4629977526082485297,4629977527155178548,4629977527156227127,4629977523933953081,4629977523935001659,4017487967631129661,543192569822270,543192570936383,551988661926977,543220756855874,3441027209423043653,222465965343991384744148038,261155133526670053709986887,295005647204031185825709128,295005647204097173703244873,27747218096864454392906,295005056800169633320156235,37783111678449780800588,309521317409705588227325005,229723652944902799149251662,20771604159083880686265386021043281,309517479982482315373722706,309521907705524752689806419,309521907705524744099871828,309517775202462693835422805,309517775202445088764476502,309517775130387494726548567,37783219778036588035160,309521317301597208548686937,309521907741557939702283354,20771663611648759644268030440979548,309521907741557948292217949,309513052187373504032685150,309513052259448690256657503,309513052259448694551624800,309513052259431098070613089,309512757039468324679859298,3404994008987876453,3981597727599246438,4630186451814726759,3404994011135360105,27893711073366799957099,212691814095047424034248826201458916460,3405128185109560429,228505427822304283288058994,3404835679313476725,3405075402644667510,265987294922175630145371255,265991427100947726281358456,265991427100947728428842105,268409573888082164520533114,268409573888073368427510907,34831632582670418066556,30108635455098540702846,267204780931709796950391937,30108635455098540309635,552017923554436,552013628587141,552013628652678,4630252431102327943,552017923619976,552017921391753,285334240503034159461448842,4269929250501966987,4269929247278513293,4269929250499738767,4269929247280348305,516831403195538,4305958048057801876,4233759698275679381,4269929244057287831,295012584026615990945004696,4269658764196854939,4630221644776750236,4269863279804300446,4269685155697147040,4269863276582681762,4269863279802072228,4269863276580846758,286545526587043738820197546,4269924866682535083,286549955228785302863789230,4269788517574786223,4269775323435252912,286549955228785302861954227,286549955228758911361662134,4269801711714319543,4305962459794521272,24794892168196845518011,24794892297939217595581,24794892297952102497471,24795396701117885365441,24795396701117885103299,24795396701105000201413,223678138114639618760293576,223678138114762767283829963,223678138114762767284747470,281713661005989285024939217,280502669871779273676963026,309520136601859309996358867,20284846138062690803795623184710868,280502669871783671723474133,2540322671742041302,3693261792425688279,3693261768534932697,3981522957050461402,3981536151189994715,30107626648766975098077,2900659046481542366,223678138114762764062604513,26861179736819384499428,27303361114260523236584,280502669871783687829601513,280502669691635288582143210,280501489100014571170839787,268413411711666180753931500,297427631382417280946879725,297428516934219210062249198,297428516826132819005357295,481642737188080,3981663689977642226,3981663682459221236,3981663679237995766,3981663689975414008,3945494130235161850,3945494157615578364,3945494137751354622,4017692487531314432,4017692479480085762,4017692487533477124,4017692479478250758,4017692487533149448,4017692476793896202,268409573888082166668016907,302259497161586142177213708,285334240503047360043433229,285332469507516692287601934,227304030166014491901705487,4143749286165003537,4143764709392563474,4143764709393022227,214005550966207424288570646,214005550966207418919861529,214005550966101865803595036,33945342142012089974046,3134881389465746720,230931693140413786476231971,230931693140550125918076198,230931693140550127528688937,4215751927169662250,3711403721937435948,269622632606906276981488943,269622632606972250363510066,269622632606972247679155509,309520136673969689182354742,309520136673916904034286903,302267762383909433500450104,3134819809297481018,3711348761386597691,2416686261009979831313793170749,3188924607005867326,86238320838236439354591455693865199818165680749890,23761586234516103380291,1916593254474117787731016725012141701086533,22286062947366245023049,19797870205722967851824703669189963,262354761052225875018038608,262351219097215336421571925,538793986374998,3981454772028718424,3981632903649836378,4629973128036498781,3981454775249943902,3981454775251778913,538793985326434,262354761052221473750302055,262354760872077488655482220,538792911584622,538783247908207,4414004872534048112,4413934498418933105,249912469606897051128860797345250065778,327677014457716,327661982072182,340888605834615,464033908145528,3981393199377563002,3981632892912418172,3981659301863243133,4630186457182518654,3981641709677198719,4630186459330002304,3981632896133643650,4017696910007614851,4017696907860131204,4630190858450255237,4017696894975229318,4630186444297616775,3909584125302160776,3909309213839211915,3909584115639270796,4197832093639916941,3909335605341076880,3909562118963477905,3909557720916966802,3909388385120828821,3909388385120435608,3909388381897637275,464035518758300,2139414292856811978797349846429,3981659314748145054,4629946733313408417,4629973121592475043,4629977519638986150,4629964329795468713,4629964325499452844,4629973125888490927,4629973128035974576,3909335605339504050,3909335602118278580,3909388385118862775,4630177648204594616,3765255604858535355,3765464512067812797,3765460114021301695,4017688098882207168,3765460118317055426,32173914188804359437765,4197792511221317062,4197726519855431112,4197862859297275338,4269924863460916683,4197862857149398477,4197862853927255503,4197726517707554257,4197832090420264402,4197832094176787923,4197814485347745236,4197862857148480982,4197862859295964632,4197726517706636762,4197726519854120412,4630212839019920861,4269924875272469982,4305962474826907103,4305953663701499360,4450068853925101025,543207871757794,543207871954403,543220755545572,543220756659685,3981536154948091366,310712679785004512639499755,310712679712929322119511536,310712679785004508343483893,310712679784986916157439482,269622631183768794732412414,307095495822172211012124159]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 33776122408097219633542409830820206936801506262851543238129100981147517307840331373939132958579454735392557835058051000955562792847681505284751147290134612510969886908720789104831290502901702836823269566540988070272766889639148300335861743394492987801709436048078179690287860342168610493639418325815109656942894380221837534083956111881633513041704785514672120447230014988464828400721587156035669643900051753975402910249872546071543586047338315997693710624488015516941349181534259802508780291146054806821861536239026058655441168120379648589981853129881096755093395361195733625879483876081989345427499960802091508549733469784532470638257553841743091636642736930315757181592455996345315363229714060112525588865825981465312871065175475947612732194966052069797467575278336777193174544439228281398099601983251129853405647606289289746161231763877529227325098207112049877459942935626348101053693919795370676272576955244459875507795728234668250776310157574812510966417692756245577127668941463000763735539405402595200300547666356382419858234921822834170850848092373935901499613941783234871180332884587567253925318762379966197950522271815031456551863205767494985496627297076012613036706858898166594775009106193053017839509899321291132792853427653396602088640200527802603381696538982209805105085075706010549843522471432135316351858479924618170724949815369974982949281154031447197800897912536963586344804312223831170693959816939921884777379165117696529022993704487792470884154396840183838880054888379344444301804906557889284308822536008468628948479629278433385423856127509816889129065100397030785730386459222481384774088676859098473270176285329308012174791363088176727487465622467270169964355766904938877175326986533666280817992235656700108737297917867857408711364871605867726474464297877012737454200726917520349381803571859567624930679303033539079720996965966362938311515778812339646893438608304861938378698940598803885030764420614995866539595531145913661410205630615200214988421527380798381937264957177851114462952549749753498401021810552057115863327704979193299277611006993314081561838918927382404202247323832310428815912010781913432225195200339057305250870874258552388764746183650283551369131651096463315686366545149367807966387824049634123745724613793439949321859890644927610657552382757610957677548787638561575449302553765330932415988619447394891991779165754402542229143762846710926208037099566743818338616046188137091700571405559943325503202134829036321755758053468560902532875838209700499395173737332294152788658850913046235453193592415115623777208528793177154156140380944019264104923785298633592757904472047023237669793035066099840566139850764119619298691739519188097811799254181821943105001240992587253621481319902006511496066242246878778587478623402016448285882417362506011480440278762224847909942779926307040568543836569704033553028937263618415160709860406883823357049360454681382410860417031972332648506489718941361963697339921029278325127806658313962948413515739407871733452595921001059757655392438652139290725619657630971383011132662387844705256129360008214557322330443239732466416663269015069630376786989237918590990554117884374036128792389562589081063868230770435092095449862177785883242411104997746935421189063050341234824134086872843757269108449128617702241158928963258750718359254334564177321017399596542686922508408566241074729483501859034408239366629765041734807657612528117977527901638280437810709254150511608116880899900443474492638977193986258548698717357193865725642835478247688392547417040752140565892052926556230342454554571579804273979531407078687790142960484047120247970968387330267980512388354058615011684261013832489292913922759632517327551899173038703116004584261792194178898141795191489982481198431209190014582293489426959806590655371595606242440480850986621731492899952976155103879719709566142968653159319121192593623678723830519617037687734270)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28188912916191249415684,3909531332636327429,4630177654647832070,3909531339078778375,3332995813542215176,3333017807532867081,3333035391397412363,3333066177723907597,3333035376365026831,3333035391398723089,3333035376365944339,3405128181887942164,4630116081994841621,3909531336394423830,4630107283754335767,4630190850398174744,265991427100934532141825561,265991426992848141084933658,285334240503047353600982555,285334240394947768404557340,2476107382894164710101504376352,3333017803774770721,2900529273776127522,3333052994590621219,194651372802360575288458792,3441156977833557545,3441139385647513130,4017564950893379115,3441104198589955628,3044734649991183917,3296967015181073967,2468265085220175408,3333066177722990130,3693384924576103988,3693384928871071286,3693384937729441335,393660597943864,402469310053945,402469307432506,402469307629115,309520136673969680592420412,287759176700890805498822205,309519841453954130643533374,4089701713528897087,3765460118316269121,302267467199971058545212994,37783183744840985624131,3188911412866334276,2972668238117617221,3080825021809442374,3044796200899722823,2972668251002781257,3044796222643256906,3044796222644829771,3044796213784886861,2972595670350184015,4215745300034666065,2337513710559445538330243382867,4215751927169203796,288967807336567059718389333,3333066159469379159,3333035373143801432,252695900208876776013217371,252695900208841591641128542,3044734633616621152,3188920201175383650,3188920201174728292,3188920188289826406,3765464516362780264,3765464516363566698,4197814496086474347,4269872090124402284,4305962468384456301,4017666091199184495,4017666091201019505,4017630921591045746,4017648513778925171,4017666099254083189,4017666099254410871,4017666088514829945,4017666099252248187,4017630924275400316,4017630922664787581,4522139652303306366,144901349133823219849134191889670356610,3188933395314916996,3188933395314261638,3441156982128524935,3188924613448318600,3188933382429359754,3441152570391608972,3441152570391805582,3441152553748610704,3441152570390691474,3441152553747693204,3441152552137080470,3729418120178450072,4161763684406017690,4161781306925727387,35274102256442300448412,3441134978205761182,3441134978204647072,3441134961561648802,4305931677227499171,3441126189897170596,3441134978205564582,3441134961562566312,3441134959951036074,4305949251964780204,4305958076243984045,4305958061211139758,4305826106662469295,4305896488559984304,4305896475406646962,4305949273708052147,2139414284150363155545570819765,2079920626715704056644019044023,2436561007091750084027724611259,278081128469113808173678270,297427630913880183925653184,288960574339203587943448260,261158970269240612908383943,1862017788374426322114429468362,2139411874859382312565744090828,2535586537648440792181857599183,227302258882196275537264338,279293744088092273029693140,34388009956585591946966,19797097653767791632988659221413592,20284826289905448847676945359847130,222468621639056402794036957,227299897410698060177751777,253896560878381844193492708,253896560878381844193558247,295012731402221048802197226,309521022027578026697703148,297429992673582371053256431,215210638998255837792583411,222468621639056406016048886,2139341748600753815682359770874,261155132806010540784631550,261148049256180663871880962,1584749446704686358186202906374,143569605772624238988365413941470871306,280502668286327467560156942,89161457982718273548535276255307956977545301999377,23761730499256014094098,166828499292906827820227497280958906131,143567333845580147722294597092966448922,2139339328387931393361793924895,24352170440183073259297,212689055726960237283932125161918971683,170160981231656687144048347234068348710,17931472532025100451799034669973292,261158970233207414619782959,1328608592659095868902732495505557891366706,2069063680715243330078709641502123759648564,295012731600467404611927862,2139414284445511014554293714746,2416724939404651450613618491196,227305210361248067991781183,261149820359863701973778243,261156904197888751336832838,9857588241515988626917533604753585257411657544,2179035627817570763241108291403,2535596211121753634608466640718,49214831793983334840627817792571896036102358334976503352278865,49214831793983334840627815132980089528466118983621336719572819,19878029173412437942420289149648724,2535562341126368820440664424283,355454296696336113812299782524448343528944686810562540226104934238,3195117361474314564127946967155873751871501929345950586451721137045344,6277724370165843471061116714369653680199899152738939453307,148219307371725043275922517547767447421,32470161141624292917119,1393942805972002060325963785051956774322055,170159033932141251440337205470414126986,28041321078955369512846,287757109908769475543449489,20771623968550035493797628031811475,2535598631334360073257549315989,2535603468218824695829374123926,20771663611648611601989458031820696,37767555982359568298903903778150311451313597927777706310778783,20771623995127216659456479262949285,170161468177813165923924059079623655337,288967954964510066754928554,15165900695090572202071140444275536405828616109,2367204931050850553443844571054,35273904049691459272623,295010370146974803480035249,3723985993964836054261940633523,32910720952708175347636,2139382852079269301783479730104,15497038643651601819842937451659196,2476109802223452991498623008703,309517774391616823043768258,2079954477524385385892320919493,1897363773435877300370821424453695881899985405383700248145983793432376142815444935,2535603468218752640433017274312,34536322565486465269706,34536232504485276041164,297429992673586770173771727,2347304792507642404501835005908,34977260795473318559702,2178967919116730649118830903258,4522067079435599835,34684058707055683256287,2535552680641041085551484878819,2179035627816958242905461047271,2535552680641041085551486451691,309520136169463166354866156,2139382852079341359376980787183,1214212565989171578701220236793348524654577,227316080436573298571631918611824426995,265991427100947724402311156,2178953410826303723212551110648,4449939106989621241,298632867258570470497599484,2047284944861694322636779961655707525070846,20771653708129330787032536799264767]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 385444273779931490097640267705838518974495735024797532584670132764362029462942052298274227478805670597889986567354265777705906693273359695136691388068605516561809032217847256926106075627796921507319176500650434815727796185473143918122225851906388746257192054624906981610787825645097312941002676482053012861382746160821636507648704953791369373748200249577824549256136759787151673097333087791421427753519590053192469081746402081934988256576845254649997305719302185686750583965375231432287230574082061023705345490957617551214996411710336671057567654559642796060500441018884366614331960183256929883372929384391564391523828619851766368893885454494362632707015114223981421717530458749141830035212740188530325814276704944930296282148285338860601281299324267767551711515485261174037340434940153382072196474110247659231899231726643487620728555431968212566928540313170397676507312854084583900665811677066430099255714473945490565224100884462012989755054514500850329332146039651371111682563382292782419792335171274408386647122223957083676985676773694341312756876210507212158981693522557299449014390624326733776867185854924061990756820843964020633968962480558501366718664493014139173178791651651247718746452681601077565436379553556197748009863808890862000776659865141423824393472202311010363536080570259421222077539877110843301343773637134955443060223225479377517743360608837015023747970986028756068396769195458239660467306237441532579757912086122770615879169712769845449701259062121085249677478211743005758220442965249749545595591841857388509669877422662096212620887446351573260926624479057608909006756057292010793413707100964717955480267312178043854537544456371634662838876210533845875426392135209862047315272670744973796959041033443565850791749700587775168201655244235360560548019691730052239361345695811175147148288105787566206199766978757188828422244360495739993907350254604959448465388204057165708505156218691975589481394729064467276031279680263450393150575872133940583155341687757492665585769584790395463791544890148174431416246987496988587971890248476375508545437682046305278166046826498175223957719096325396642800361157457818828336381080816914885668788869043653111174546949324017252866784037500078284514634287162982474220717836612434606807860047830735004563079773439442212261945459678220957021965935409144891473391800205914664007743804444160609775816939343938264824108301459809374447483419241995154034875759499841733967540218052386909920109745315181863608452114810709781217637755124741598828709701155754098460727099063656651096165412541931891397998727023939314314562918773597396300059234794122899414569265677794770027295280288879481455086229077621329870438085869415339383631193416048719175250935107848486023398891665678409436769262638874240758301505146365179483883958729925282370889780261980917763924335573751262979368887198253511415831067991119439273767825487481524697008488771735647651965637442670350908320582633614236296559631196213792928467657084278167834686720790314690645572444663096200191660384259360002249307139345285314146923972123770294180447633140369761072367180384763572021346687063692092226090019775378399059443328771318617937985376620279999155013605209830410450841941632701602372091594075799641831342395045215384606224591380862408626986799863223733750116883058185740744350009020355546178691297830202356651821115518809815609511803017778921136616500823970998084671412528543100368868893671811552240509436911606734399760238259631934866309579371745426359576586591812106976801919808812975659984765160147697214691500944879873279468503451130359275816648353110999556900232767510972510294062416768324499309863759774105)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20771623995146403237001125813043201,20771663582629964478425108410548227,309521021757291681923481604,2535603467923100116571523137543,2535603467923172352289665990665,35124870803259837333517,2198842661361722366229431205905,20771604179638571621174652308570132,17850580576883501996406935320903702,163513948826649093879038051512514002969,18555613885503892755397613913706258838600859675,309517479477901026290974752,2535523666421370264075031691300,37044827386399963758631,284125609867331494414270506,309521907543375366842171435,309517479982480116350468140,4269801719767416877,35273453658931121897519,2535588959633141468272687071284,1742384633346308998713275267159261731930166,309516888839801699788668985,28272464918047061277509563484732014777532250191800654360029756891016085564,43389681383544495091788202548243375094323133131158712691605567,24351954225629182443584,20365975776477002337445484609945667,2069015164136825738992925721650736446193732,15253837913429559394656975781249094,261155133094205713235591243,2911881592912004176803472845318524292507841790751030084057670334169166,33945288105411483811920,43389681383544495091788202548243375094323133131158712691605587,631589397821153278150074848169441715063209058409529428,332092513108053,83085188219319142924822189584050438239,287123064924724094276169424281807765602,213994186204497591103176816,281706577618392367849554073,10385831768338971542009828029907100,19148654818123022965204587353260192,2535598631332954807236491755734,3723878399419406515654096601548,1726891579626154928151084717563784940314818285911736280764114982022930415780774399]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 38269742174347430124609487950112472138511539879118225328942269954843229485807544090551180019475713588586591780297207780339155495478210873690703132824789197381151941348408228482342782164077798608935962680532378487975566545225809881124715963935223858723783321720950069776359944786348088018176031590526094386419042561114430368793056804127371180141433656316418856607360167720165172479748402715310190282917738849078431202754785714682535346380517165826433112218097529446574728835200011251212875252769819894147934389296088193977804092254684175920484552064234483967118124036118251053229587975751975372107914612693479897754728889211791496130801712288440325164855415084621999767154245502551819649505439267646104802088643326446025538475240906339132837802179626184613399875158420772131092153023183626809859023026381435166066358867707081086790121894689128558334461214597290288474455109535013138799105437556792805838094146783559588121014562726141307470507290171259255395578159248067897734578851633961491721185638883413617803683095666487740502722831224240434332240600411167391704513607146555058814096323919181926016183978421398306405952551743527409032275987328847343260855526968174653932887327882784301048974568290542208259336452046079342380825635142735954304209246378559324091616459308204943477831314966797650974352210825538793851955275287811331147093657353130265151882657686061142979262125619102668131866738134532414506408571466114244470316445726406552665561583400680016922313454865729293051644758186590978715165535920845850475324138403993175779657299649725225388245555917882314195602429912883239415300184554402695729344891737206539605125604687751761112601806433756372226451001629698973268946091496116936039118495553349189079790429830977373093500409426037580947465105222140790383588905808332716765506090027462438824649902450354159194687101433747463174286129701746990079230169618328883974027263206112542598237252217900955158302346930698858038873525641224019924547583859181565729635387100875942500279467128949840000587259226040835293125275127869564370485412941145114212377611509698710976797361512168747977249935581093491264107287602567810467998153952339805107023221674327888550363389691492832934705623299549604902064586091077578090231491880437816069767732790771409160132762296359305919135302877236881976583450577608465090569711802182417427162469686614267900243158623445551085849771370750137954026291823749675598768535468992553530343921729315634293205448753166293385183068709688116462876007983304279230851902661900675264373430026929386398328910982660129018457088682037398840731762322945716257686355633899981056502053312923792681574910623727912931584076399058854390663475168041157353053374426581129417533619683512391115360804484362335294356517311938318725550752049067394037948380019888206717343304118189218680154354220395427745077611684556639067428089831546117825822422176312322702337803291492103441678725915381190534209879129338816595804050124990668580834697154557)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [957899605026615088822857936150977802979080814088569351,109920881840247811457371566437640074573351927871370113303045046728912703324717636810588714,696981374021505145368362236227499430134422,421293362571204671916222062674160147902307235065122511212125930322,27747831922914379166236754385322837,275159607195621907837771331519640650585,227302996751809671010337627,4215789310565008258,218870587897577095749785085412398736230221779232842774513778312078,70711551617896981741057032886538160616909503411144958262428565,309517479045548845933937559,3723878398829110705291095983000,3451185855823133151959898408715468797977453497357383671427007511053217,1203383350537975331182300942282685817439161,11414550868537687673481367517598015066411473466638413722560327835433282926671982380031]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 922431589106990570586039951740237220212051873771991395174374245002724680282073712844217093225368388967763517347475293633189443453964573712038443746866065637527548971752148771757098253950877019476329416006209779185998386884388189432044355396585600038895470308409054137285075005270130321638154506928205160521184891787933398047234722217591760078916920649337520400012256924868211945696083492824521563275150168643015513923062948248582811281743290077843305958304905087504404384104523382890341085097391035713864495565556175745037273671804683718859622113028889253428178328495369012121925384899699616166333716764191990024917381407345569154852995170671579859065807330954533671762617939949991167678358851099334602468087510468308023438396870392171707524942779732361220292542115774097495697597770019688760466902520766181897186934581144786120925227390782393880638905382537914738832365883736296811569771724452143167887940314092572856304051203610071104358635047251092375330250793034856120569062696435533296170458982379017166575055679822108957168089488529547311868934773060417323982127905623043866426260504223841593362748666015119411618809527737195231483032272900692452116899848374179844998271286656422123934262681128203074182176847585621104905581325406101617225298290112697473254171266198226181368878817742863506512522399895973551635213727307712336460035436274178323855881026101387132905149579231802257257887667009471685071812406299535763051202934590479034472298005125285673486322763241283969052368673953173784572082695956097588414273536418097695370170202414773890902182241394138394416651191205557429231264479044410503677640553623834751943479203049681788554576731592686959903490867246757492130826302317715908087528487148187377584361939643675377371955924852120988261668134832934799116294337126768169251597550882549894946598502353855406841602853624294896042904417769362554464143457012535742867774783599544749124305847194560759020901107581351505112045809757333585358018496916025378752155819916188000664899030709938278488958661391427825201491222542422612104098929931498949778263359976051286901873162400558489923698929723940470277621977396939314718648290399729854751730591964462866775783092877359331627316894249019947889532702061605258214142584133324126172540615441372738162692517109737075341155222438576132129872517618725523832039689766189649878061130761094939906018162748787712216164468424736229924375001324446534018353385479024064770669210336695961188664829646926514001693811401463724687255507056492878938700935473439181110246872921909900143704861689717497433626459690872332573442680389739159013303474914055762626053071838202978481073772629234491206760818311901596161424464925110616200351234675064997514940430362277760024543009164975141344437266409042702948907520636350655017453523365233949546980745144599038440506584744544)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93909866286049974149907647263672397996089828328458,303475654573278418782077968,26717601061715953669583490221535498528501449044415625467937874,30992789678531565876372490521920623,1257898213499792208667982185674,3451143055428195178526414991286367676165993146603417382849059888448835,3451082171759574293902855257426613054197308785376388940394115989915059,133899181300166032911309582080744757105045455707317958797391158726485491205557,28272464959184675210539714538561642855056879035492489682642387984833463772,1393962748367885433997987246779476648936926,28272869498274265933829886854173981019454828033510459762171345881785058788,3733781919438559667073521173990,1897333009977710136070911668376586264617357070903533600680396669499095408828106226,165187890308160021600267944159917375101448265292096307679176177449942758558564103423760289735863608027345843385133111368730428927]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 675933716595338517490438010278680325231055461707615334989400547500588559923582041353979262835900398626147275645637766713936017506928106365958609339369248716005824430281380271728272661544407130321869743410398892577783896060669621746504563630355316595951480827218933806516942957929847353027863556713340669425056090047053195474577977935228893344334711200030181053081435719233672050417624311252594639237333954846852531031488092452806405966448989142575286432653011973934908921698428130683811800574973478159744858619710188130701134814432008575284890069910025430543726350628917122169838363832535437852522318445098486640898417471569487635222581089534918999049107953528374077924398329183760303052797284757266122826132588904126144967403213777354342609155925200341705326026827969683271641490553190565794398228827949839631731859071818508421173224143502537409063401106440397703298115988508469428512435351395166161029091744901260785962442716054501930648860069129699896380409972727522903238750644126021191553427062575375560991085694085688480048658309736189747977726747754380767896651259770718978982412933108824320022197169510501490148615783590010029608663606537331218825242996319949910586054892179265473133887171281989616491766632657498093146808928466212071441321920821156714020359457649822688713093889421135359921403839076195010826272916076561593197841886302185936033308312259952495328861004098904406901394117034783840151836643919626348899444339189550549870711138051331316217088166979415421764632110787154535591320901746893637335189983083034442371887052407586304203002891869340308908171094318504709776841492587389128826982444209033236220042153638800090909569916616689155525829441889721760931495172001126316483849844741730638254132312381331322879990948342347990640248034144631261960945078657670756854674920152896845690263874154821107401986152221833743720201319536042459494024389687496063257588691405987653876103585601743961478412617158733305313292858183570973552694710727767207909347942508399531169948754868936097260867562154061551337843804519952490580129006047625694671929068308262542764698914286591531775407948068356125614669228985187717046929751477520595794861780712888040739712843716153762595215451526447245765622794090612540499938318323267539625854328545683777527816015433237692279310788890275043842025798823363266762400423754763965931970334149684413870478548438074945889241389392123068553935373444541549319946525698439189982401400641412420863938083285369241964765354147588335068038950539729959550598423496802968148972449975251320610747721923911876057928175087083988730867537319400966976525623000187001510795755885490403031047869775142171373854680042920940493752716015875035234089398971863184025419376857793910544166111196236431595634093745965881052232103472278132683608)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1294228842714664705241039602823383504772786765135226191911419545536362,1862040760769246302469631133553,1143454043727507277455777829032186898208509790233020280,3783299521305050677263134082937,8385842514888769350011391796392486313036400528,15461623924826918383475911509837209201270698260165350488629422786814822313,13357404962966078070655097613919838242864686029045062820895860959040627690747927349177,1371123996768219679833848018913508611230215389426227604507938644072020838365415404,10928568530630543522657606722196963537263675374,1285061752666593495875732930941475372812273,83086648750906405624236197271744301043,295012730825764712262682613,162181069105775163267851509030330091513,546558147169128216726913058812821020054422511729216357916597913913256580444811525918503201225757237495807]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 658584623975741807558254971423256455986669805990642479028777929813688384341908551984625870118507006709581496559320032436839958271714352458708394297391947681065724884528292804228237844659694795159104722817651102395221401377163727156788513336083733084494354307617494604861254415583945031121429996365797607545745467977260147902194253681782507950566393606772565572324713364764436840009394310614330392769486945315461595148165410931022903967525249792097453036196937471229215596204301501338893606318712453191264310643971751314663137084837449505607570827913922256810889792984469414365439128416693406542488080103400177170328509245465641873182085239052358676364311886574926404324673203651597161285114385025053958447620957132147463882272222175144654592773507279503763796015314586086046700401994652905802020369545111692880922050925764115939684993368384147262990136303262708055330057083491164247088499665909801227832368324210628485325224167566329873032538802317575607872674420065759481692585288421562390470448391468680305385781631391163497852951244309968341194302761169485995923483454349699707890996771041819820197203914847672940307382327080533595426316829672722320491508360203919601490981087306325336242435419526540913352983951300898549246789606975185831927208384195338142441621268209356840729501362097098117439548170915164354920273292477110689450439510581550751304400642339810814251164462209440079864459837014537302821632971421742445636637202851744139710889885640774253546068540598877385417415323620284326217115412442573092993061040105083555129652653565501373914884676481410192140704628907983061021656232282069241496128216106618043891129804218531596684260979054442019639676554935744943371060797618865350582187138533466343507231710036558380859500204233416155489258811215292437874553229337944010597145735850428397475154688284270430849624648244849444581482005883332238254007003476266074563101186153078474539040644794939161362444021125228853279868016670635501609988066849973599076336645462693305240174416423071609782280404636838784345721458661357741485396514844697931259500399115281397400095816303705496041519356753246120239018098870200372421299449627002420560472602336737819007309137820225878612192032656397957938985078380606074934930367434727394512166443787497898232586044022253053664877552685619908037097147923290986590837740094982422437855930979050943914601561173761873468007611432117779885564644220130262377043493678291054142936073238817586713776825293914274268059199261008677806625532301867247373390486361458202937996838498252868676486456515826754410021759570490868717673947785463797614342950909861650926446835103591069315117318183257287547368535474921411082200614037244324945602659311180550089180122479316945893204140850983573727991144749545876957731937889767235014186)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [12488896484581893238355989401732150437699799065,20771663611646397596335467165927532,28272923434620033969960421053984073272627446996583046912213117470759241852,253228318989209752806616308317693298818,229723652836768020453738682,227304325025605711818475707,1307410975825811763841018513602,1916577303657048633845954260660472230332619,215211524946524076824807714,2535528504486444589916928035116,2535528504485831964019036932397,20771544751261949242626475716823344,1465880603761299216141966264700,2179001769039679858728206485886,151402691433995097022878646441232438203832853278712818446253574532,267203747914057069894879622,44396666100880800354935901415534539883111827640415305040087454,6174912035508645840106361322511962550658916601045566149497762104700444272601917878259231884462546,1148881009915213302163210263351693165971924,345591715528747045239533315014993491182922946968271801382018271723,696981373615767788967370575634322064132588,421122324237438625206655351184556810133338322321435638546568801565624703727816914130621585082001018472955,41785440842756280800223812325747831542883360224536305685023231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 31719361162572225316080149560358832648156005292050717270647997631824918483196219967494088998234246516836646441055863016491796253811482550808310951290156832812432043846295741219171800264606426159028929099650569420457925707629651292446975880260404003462728965308499070364461363790341372940407212111340562723624325079205195945585162531299906208868844493194891976086673822024155777844545787814280959233177548243536199786210980479390858650404247557227447014412463363692492655662811899914471349089925423758976401498772862699720667431705420942831691683283804778935740760360608091284346911420250236436944472099833951748896481406345542948721490205230974809539947602490595359512726860809367472567010599311581311874184443763984316911723361192396640620677269056356722266179196827028914025367553028025433654612578372254665882835417600548922257416338706826430997698871958634252942770782002734386376444700144517550033630275520982766618816618674764902753921789914029756929437424500986926228786513017187850796672441491509030208555183414932803274548827120108050237982427105440442355603242897141148484313737194967946999722625074967770678775276078693566552186790793781443040682328827244959048907063263122393384132363798752972113776462614058181396027244445800124133038135880433305801193136835276029094964681956719462156091475960168432970564195828044626441411238838639931708270166938632991613500339418654007890132984888058635935684538106626361482572581055519435422003042359246810323930805106440952446490663492720401099221891201536421714120973788430509240026816290569098240065194901053123715193320241124692539212051350305477076349217595202266474414661482078857900818023128231207116553505406847904360933086217708978838636689146942213432376666816119666170526770045928918346319263830000761534810958199271589170928538257149844814486968557546145472813453529414831686777905347524751854298136928922537417070675278864519035516870882326019346632965547612273872698690764320311218228066295222986101165493064553602840680851720252224919376756252880476905235191842954586480074196103802339061442288313775759480661852341887016820286576982561073340854961443058823872890681277343326463153703130664348143904443099551642141732048010196149819769685937795838697480770653322444573882279324102540607808718004854949498516109551182665458779013639865584101178454530704225841969939004354679536199937788060634389994795247547006155687229744318025134981359779511688233959301972056442208229698295525509652067909274133525565731020061286917613964613993288844999821029217766275848836965976660918690037707616909076983653859564970398537541049165556173457001834646175397659649187339980221532490238610901859356555203172833179047378031903852007845164193092418405436976410942920932563318029293316654682831651407888628651856193577050832634545496120486208386357851410974917328)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [46773628250644650302941334939132853495569905240692,178940502614072778361293632,227304325025605710206946114,14136461674526195385667220176176866255104526678594843167189140451811806131,120329354184815155770289863281320255762993681199205441966008793843941096180675,1531914719167241135137672743018972300481259891072496033838737561834006895309034187547708902343,15178471838177896760003812424053632782369364809653569368103250011813366613594609961950,285334240286808576361909215,64282132007875171815958339826539538560715824657361314323090403,116928650894816441124652716321225275884588466457575,900478330391265463887675684135074293957869719315406708454652595127709988796154980684498357228,716786676358583861792781302577638187352334866822150276905929160759411940127129329776884848466350555319293,154207973573100071851025018003109727231]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 25015699313810536387207551940681989920099656430707536539315541519165166004050613401716358129790437018428777138641697576583173108935549199987864451562952061548031192589910794111993612311224790221166097575200455467422996719090840982050936503656500768052571986942708252040920996789536602039085162782839388622977896451171711551999828573193198819129123703090053014146057979398518420848243361211592543830968631050883954397883013049382800206745127240742643438614877630476066475451848994776286455707786579441682644069850130841057753992570696148252474390127469252198926538264933541710029745963577780807970858345620067037701858912756319963023010753583096902663956836508616743230012692608856006420976070050906141534654538330490972114982578165318879911097282297423647578636529819588310732056632360754342279293478645873434274718100446204694901474586921390819368663056549216783125066442728954959596858322535385387755205225094054433421948309682910675914838737611347562015657881629750502353902992688747491626481193287793772991263145321905971687515797240202715233218142803413486167050002848921399958907783556630156137775894990209063474415878237645345471022314042396727245226103835560969458080462931719780344985831887217749162966986828080455213963250042532199166361941873693779396852556375303505575000020342747238777047605366855706454415328484438415679561880543099286122025766732005237447094909495093584796934917176646302987874673285507183299757507212761016078131496832845213018070356888991050068130141425899006100672791849211300622791205445615241376824331469333216600792364163830487923447756776730803720528763253961976678587456145858171900687949488785859865210681864207290910195533189706396830148580050853777384690873314137108158125178441949811989672502442604644288907280986670559559386246699647148341348826265868719976328048662993645244553707138420937033715783521631476392855882679873055322882161732539840145560846469705084859256971630647742318881955582337354133992936657744043176436195351782758431911550878598123336234351314542560001130157070998515233595309330348018995726943122288409294253293953645717728518934728223836412218511577008632219564021053365505617542649013378833584832095008106123134572667909557093142805742779044374651117691751265786779719613519704936501531736813224500767516781855681817582679945120141577382304866600595235849966045030666015272232681417248596642858508603546663720197656794923281388953129931897336698509945256328345291855596883517346669121461655445662377340636790694152061665390546055974302592501759015384924415028089407333427816740122584035033921458641432204086308949923464325271864928261453938722505571983036897885772955594029050782658149940964937508001831866672981671797522335538266590126109947388992984068258641621227262070014685301191933477402753267272948593129756)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [14688641868263568819615461826020795932352439991601712140201100218892176526,15461637459104111963808154482595822783026964196484795434379302931957697811,14136461666296462985636669999725690539886298461450977401756450890893643064,215211524946524076824612154,62868275123024976572206398,139326493825312344081969478006750220160008295270407880891136384603800364797276,3763492480381300654490599148893,9350042725722928415117526606040333085580314026149891357458296000549076220587702111645,227304324917462142935256479,4305947072536497568,148375621963952160584702518082177127813486543865458223637577765218496786091445,36828597518533202406651655481494302044135856420572472018501397776107271687744089985334644431836707739307650207164,15536681564782766220930019479897047632035340392413020152506461419893470122555416373992288628939047131476109362115427199765951,309521022045592425207647680,14085490831273952722895400939706813376243027210851516787209614039789553048871889948146,17039566107655635037905793526139544265137573365,9350042725722928415114234793383054878319674190702134650390812103067493780746137652729,143573500470628653304447621482047360508,93547211692881966366051330289827586020040267156991]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 355649120030637207479767767125176339684920110104551336926354816658813735707380812026960880577816808158303143653484249017914314010137697226294700275889862895868034004706107629901586872796392732983371647198252033418352572292301318829576190475078763376807285567377544380764828577931078372575907971365274606420559670366883037663649752624313560748690641418981747169441736774399996733389808508355889086363126809169915223506639299686281975014538403066779035771267916204392563757497577172025577362453517971377253938582355905756922521577118181661605113665737231779148789673867294282927529408759387236360391899970905951781495397597409851738140963728244984618074561512102519209608799399901094307203063309757676262953065913634279708511884105792046067292072787747588885268144407449377879668273777618740177097750055240103198155553813049062133759012972832363489764760072246256535580217517764575763313358905259427131402556602953404946631308285152046062495230148031829866115487146574076448725596750337674950350299135056990814996634525573032191172264407222573546356898808856203178527628141119475919166369934015401140006962985231536184072269672822919587893904072588062964274458221122067043479473289301922901381372047577464138564291034491138280953879440466406992608174959484455280528131731633985198224920472878231363779916869092128220304741892885355355303599080583018033178239599404315921643026939507376707539367935506974176579173761363852351270301545651288456666673941106226121332139742404709534399894057464500969437542308724852073579910726963760433028005309322204804357957845141279161650311033883821966988826412786226146403232283967569621582770404663303718752980689967285757554003107346778473366282652261677244648951385093008499407586219345267392425290144840823600260395608176060595557939204914856312765366644094989829418217736947825189705671077815823902669319049902843356375671266266637203165561578862106877172148149548494345267254398649848796223258800515771565094943148635964395801755164469635834267240570704614002008248905149673952527254047238799850437176330819623826808246037073757165570525019773499221789847588451522344049040870001591175907406099926979570637930670886557568803417363385294685216018227630055768494340614060805892026355062651585889666884014380865851128492804000961309203605983877164228064898324263455086200117383324279535550541752658692450274352257460875472061839967722693757368517207520435835053769297072893478764531170863451156304364490778179116067096909436985911216664678614565066237256715156088596502315996786236907618161716752997264888142737527564435054521144300508130320325634342830984246292211385020419391836990584724524496334440181931946390249590296772897598118111691288610864248650350434841634129809360061283424744528059325853500869114241251834764261568)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [22529295329204660862928367567925455124511374654255610447142153761339887193,2149291208982562845188321857274,205706551439007442662129716513173367321580086954176458039591325457,2535586532925065452409823219515,2535586537500866839592181190460,310712532192984739302920032,220745677683300585530128094770789142231358258486238077486429770876991781883903]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 814645172539207502246330353866254333707534928226535647787828785004084857179436307302909014523398500653831789388526042202567633247559200483657304460259418868498434996330155607682559837945197281580489486282917801107384675531189454765465602797180957880598324909310294535791666645270611229663727674738026247393527357030471652563804127604582164668510792643865611116566384102235695841027556649369008027281224931155327349120916687520597611569468695936667633292306442140006362331513782825924862825375746693710178666112907504629008679332288588083801628654393121184624447385427661776804034740962792966719686848500242990619346055879688410823559532228748278704797034851152694203346267321525681970154994072548163250230858652984912045537154375947124701622593284408025896109931824496300416428103971922173534910612125459442500801913716094309645993472073228930940210604096846451101513800347727455777104696233227616936030772110142041094012814456477210251228362342887595225965085716677826157238718862534810479504233888871039606931630777967326869398171974284336435793152763001837526945192190394040617028412654855497910305480920433777357098144261743707552508563243609650548642008775230013296697046981069171941020908178122198904130334491113263840784125251690761418025233284669835737573065453881947781493078155488964054033312921502555782225912005457182691640548522878842711678890280980056681401467068065435461953527479952683075230117434271285736568166283594443565423499864962143748610653067250822708158409774983939604715193354661696978425879225035018014533128665562813502698288062570912395212228856837751428323981080292916327337412482508246083524775712008308270058843005694245068571115472648604843408659853976899884563110932077167072879190781666545100478265798034886194876151714440590371056348586060460662335635068441627904096604189369415887815271740445998386536052028637346891123700456339138427491936642376464677627960978081388232161391867545776622599975786242100633538473669759454236374853351389904856113909242316642275900948090790677269246536267012954520077593419369325226873354666709922299777509749772489522243022373045520959819469905603291474837392670628190126923334105279786051464286009816701174295427863127467500940501073810850940135790412364632414529840112784531884937215181124800521902298535033839764032571111850396130857017393626855128236710046271291939096818894123355731255317687889260302022481060812180254593971683724306736935008279596416068577957209555946618101668330652629267978215927637049541584005633567110513457176677210103188380940522933210489079404543106463400566778832916471591736520209300996337371073447387168985902233099512823791809037393109605066676828895710318289490658165243830917113704098158830810687767221604335705423502601483446790520409584633778764912461946616455131330861251432445)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [85080896402660028639841881043818795013,50222846515958803514872560232434873930546914263500627458805772,3525789856442185996880531574798,80427462394490207673849234980856188947,1366659066207492733503746379583384257024021,114633658390,113022586903,102822039576,297427631382437072156184602,18481773856687392758568693504554198738103749978975121015197723,2476107376105762890976389386299,2476175091301586310109243396156,3585247971820228671,303463109778391991545778251,309521907561303985727098962,278081128271184132114960467,106350248047708567896282029534594486401,20365975771641299059039754670264468,170160980676984584779034500592588050584,2535598632218290407782499504282,295012731618618142563160219,297427631166138928536866972,20771049441046023515519247469793453,2535562346734827625166914179253,128988983101170572015581946255177935021575626870981,696982703249649489134168797501668012839111,2535528504485741876639500751053,26122913731888301887780,302263924560206647998697809,2416724941175538743136236753264,204061046881686236619707127497203335668829695746119046135145451903,19482031767178800026003,227297536119247087384547733,113996201147298905787015305550985491057555539319764777166190488073445897818555,282921259344760264836665788,265973125840879272042713536,30937186696569248111316751710353195050102054296660095900635595,297431911243254758980145653,109472188954836311552959963613853814725821764030944953638318106565108641714683,1465890275757773586184419430908,1176122210326929922856003288014086982095359]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 15981620316234060881251068945907776485681102471960702447225257215375884854110952013326321488008722734897465612835843560210380001755126875327682652490030676141092884636350543013104859728385675955781800752413502632121387202263927038781244578678169683792455221757025176588428611919190659412663416343175413589919179595998061165437368529841218501354551637582558526506879066094938286571533881517377304305142521909165368556051932385736741483494873201648666947318175602109253925389721400758662783415251918147573485649434458544939112397165263431350178099838998921096837726274904460087214368477312240565393569709684356423576810709755579343279484968814876961356906705753253119006741207140110870853006048466500196442861776970337625395323212205741490962450297997076249368437914603114702886455942428668867343356674854760377720647090008328110234705467281172771577981074837701023719964502290877233014194892747054564939704518253442644726652550886140551976395062917192498149396317035161001126632461011394735523938852454071160186808387804139621435376662152308016726126049838097157476580902154966209242412683587784110004067634093881951756385505438525760722582042749768751687301113714158434600661364607947126629205110440665063737275389107854798020771504101211481688088154831996855977683415448216737444825505932187526939063798811274399324393343952235766998171567862844370349237998339250092012572843580891418885938225937946865471971764109023571148413006126804653949115939807343312774128884766221976688167215736541546620202189324273597796400589526246209455282295044074609079898813285054327802953990741098708332305717246740825643728601318388725960763811277959378503334208480046774649381058183684868873111371275837342702822626059666919023988294071926688015596570672217637083602945692647193046369946353554278567748370801109963347809035237423811739622096293646015657508956405524605158935134510696668052505631905282898269911924098326213634745033056128308388374317481296703580208128281582529332696149435576405278331142064913102787347978587085237878987310171981997567166294582059226737801275877088996306096910939084019529600645841467030380825630304852939069653687827450257098292455860560402123157137013326526136266083246392915063758247553642775498374154386037859855386165082543563460761731115018241763791235502478433767586597581973986272175956052003009856440082399003911030685005132070324438096513339031820366910545627379926691797303320321386779389356921486256142608705520766426072356853256240667313974557652052132468955571039440077079026425982417175234394568322672195155026315897798116948264477135499890941805883658041754662328997606561600385031775288655661153053423629955133137290201093331838866426703912697362629569546954121240916240100083819816715055514796141688770023702952594334406058202646369664993543422508061280261994024819712892437526435376253424783742644205997627889190784802831042840872709905124431262020414948935912809428063136448576985003011893974658638073406461613818903048463189912672670928757906195886680819454582022235339572900229226243601)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2157014609785368923250775650811767500699520486667860287606420670665219,1465880602580131108274844881414,2535530924109241540995827782151,15416493375809273989673173392970315,84416120135610191061536125089752273513,696981374021416007640461382470852866134737,151402691433995097022611026607819757056065197936288986405156311859,1143436492044498122803382376224633691853639,16771336503528364846031643914741271408909505356,113091575234452800677546986997279653821566400708328774255886401823447665759067,34013828183880945139148437202904362404266756538282463590571857010046948192,1631236405786447721250835935724255810627081533391078647496593153086392,19285512615998686455611842822019696424159633707012479768482745,45718879956878591803317402680423262293115205944208960016967417082796987333,23855266368032772476275574789855756974423048661866710843970506141626160101,859694836451976056718806019347303497770930072456568727240425907914950125984704247665726215145,13114578799225312744914456327101718473477732753778423940024327924403129648885623051263]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 999017657355893102415062454001965992559854218033080328583246429754899265235999741354672873157240119658320158717717393855002298330415040744952807320365481658711135859662674917868204185673958498156518117751229552133625452223447268928679557789320736981369228066273518676548086671559975861789625577302899763169408711578098903432358166046144952176160523818328234956450188632186930418391914702225055420790664094195433941267180739600192599202552958953241547185871977588277323827734042984671741276947015971257080676507088077441155088849790206138954015196098621808128817121770687295761377438891225589998551596481644647965722654406777379156306694333670773676389607203162697862640647141010973668583026005436597895515894566076961155666728141531753542473148267196915272243601080689724576908365450150879352652839569564869627893001759594003360376879328615691049859600040984923832111453933870667843219445882093352267370658316750991561297881136664526870902894867783813399963569206730664867629997194569673202133117045204364433966636959451416687192888083952080176477375610710895313692900563477668364519417179226537727571963076512228158916060036936133641650123003020874211202694626021924600141747836448622380936028248112428445309933307565049613748452970554014901867526701325344744850315421287556918851606488723796452256102427661123231215992616594061023226341881180597321742895879977570808658474743737672327461546924171956027842433234663260515677336130716020537873379121338567268652787547926849364022329942477984364320895555355184402039836938546448628688204103527106996285776580490448739023042748790264933414394139256030760842064578048409348677817028148968544709634778114812871100169620331241185350168510015392284460459308721206548186354483755587658407789161370867076465808275137319929091929653767113379262910217777527374196958352847730902581124310361963163625491781491237714605083695302789242832264515601211354263458051223033073879918813602433810880235416333892655214905380432175965398171164082887356992985646954819829710953640912998507974829920546797073583917037990065137067070947564788279923866805708842524298180412145486873349564847325423290694410697765679116039008144509344742570658461386661178427315879207423469253727620906900868321829282340379118460179502377279300483086053634859823996180445357925306248587980146127192401914642876291601841777990047513674300331600101589229382579559230074213455090630987327332378266037088304744898994372430865963929976587973256415775577685295535437823376269442839698986003115079170604099526834538144313149474746067969069156749109349426097242625529541055785892539583870929150192122338167257910528243128852249612655722016048240046672294137867597453436271652556572506559004861975055364770219270840418886948979050599650597830317635273384244884660679858305562300813015252337325861415617169604)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1881855053772030354344215729168,199124533209722618493242219949531284153881488149218306545099625556,13915538389916724910548617106125173293802622118473815072910691521844630613,1862077030608663110708699845745,295009779274655323624330354,309516889110017677432476787,261155132914114527249060980,696982703574168036743981425088598631240991,1725587989389074929982359412762442025486145316212384289245808853931378,14246889653921449224653917066771448445973371561584710754195612163979236726,696982703573930319614703614703489028248961,3783299521305122719465619838338,157986919276692467439367990385597521529313091508378809961384400341,14929101456932643635886576963737048,233956379140965237546609262364006831580,27155877354625513444832,302791320320958599149005278450644365967793847684133837936061994492,696981373615767788967370575634322064135678,3367337155829698741366790706687]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 10682225699328803362790088821250655442118405196168571404268382172442876788374987979550080328808444095650666344179668649761113596486533932289745052503599915520603252932175036013967138041521015542492937736304607592144129062332630219285645306364404714854780952258726097277860229638278294179260618918437121608083926728697913419099148300824731479602130340691858345767748777492593314646234225317934392325029456197632657236075629112336579641394191182314059534692226895014656468768094407679659388800910999003129136963775518547708669428471415409849263372554095184927773539538833889304176860579706132425802122067176174663751339601860664045242039581773841988125288858183504903602856526984568675553404738005117883227050707134438609779333557833709414440123412331060321631542157328799141566887066573856412040788920798225384881718023300477031407178714279909292618846568562447139936275849364982138531577069584661618553055089096703388507008022577469071831541178127365845415390449994904830160842732981433728920448839934066785890741058640882614065262043870987441949124051798023941774044684051532764214078279806784082050416672614321530577852748299929132582289294430731984257297282616921994045012740304105494392963037784137430746459202174883171230200128157188195138781280578091054173373061529243307308508530955857872342048181726139820890164729288837943874049700930318534510401813622032985525780557798658476430793591589202560561646953605155580550251045712251401001855303404221595184598196976342308173112546860685209403233691354830625565650008396013906218795475524594621719862148550148835523679498082555701543147724089304049986224617308075262321166544581892837802494413171267072542660684178194428025208540648347285601870983102636809932219136818784121576504606419581673840809340540513317226153793663345054663678321077384196721986673658240854659245903328461153910361243645418275143937072847730272418530556557439076722184147711419939830313543387038729431972428694320969266350649449521904409101478182606011984057492900121242558789516888677035585663520218373694995941024744788591266626456381484853262321430847588866776454350434404727331361964900766919742160280147662596799075084207879069797997899297503832181066298594458807759985531094758350542930423745024243843826952112582029967722469708141057679528724823799402555531539709975369912159622370728453839277510165777578166822918463452730566142962948879297631836274502921193935029361364934188136833983972197100897542143788488995234770067665269406620015598364597436695064091101830609503081783909687244598511503500668625192531466905204149566890420341785681683466072289263024010378086641625032870375858016225727112741944638581451705886131498129762044176108073287465120401258655596102218362797088229736394849794483684598839279069033034452497660769856445174695715973952471331346136500651420377583263501517)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [165642466370473406644147712,18481773856687392490948860091873050970448407555143079917934175,33913100087572523981766689873876577,85080733846266708632088552369308718698,1862084287411306759111644632684,14136461674526195483755920834767694169807801742673158477297172556898522737,1862084287410189730055487116915,81488440516912331826547758967668107009205654574712,17850540996659252407963183596754554,146231631844632595875175642670782011004,282921554708838226303342205,80427056746302973590760540080161871494,1228152585295323912352819631756,3387273556539072474077889091217,36453720791757076977307,27748544975168081707646068865160861,27747218061667197408989,309519841453954113463637743,20770772142470139824442782507390763,20771009875323865203289469905426233,2367161405736433252528250476347,766334008129285576809480287614196562318130034286057285,4282244030260749220061427073347606618120443824,30506011840789780536712614140762034,25803894884639331349078084055101095657216243277957058743494892890007942040908584081407]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2044814773424865449692899120909546342858540790229489084795502488418016506987183985119235899667068306892103258020854572663851762271484787042766673106739098803028296769988683726231761704298533579509623151447382738203423751949980720071752218667241322067805009369744856977527357473970346338057694160545274525708748416945106114396739878825260721926911347834574690970416901966617477701925224271099964552027082996662661835015551231114120070615893484223707944806526890821165202037166865641562628498685276703301488747622885073942907766301420977762557890282818948945814185122205295999457803232947699067403673087476499642541849312144873179894181709286778418256404696791355388838766503754004789027305650396395739289123317290909598859928142948375923737384077711492856799122338518769397361425032222262874347377916675454020405037506734236068398449483894997191522368277177863056668114734829986827166152766853343633915175041543376850280560904729970345147840952867182326797987107498237962480913350759944868098037258356368712364522244272991638400583337454785732934222667464547804636767471119464064751971577560173497353855486267576093048850148859493358130489693074095432526245339967390033990696838875363708835364272047532727261951829035607827072476876582640071977980618083116671875011224844518084960233144104645007836990269392066209914618543369099206051440955410056362209923707666724146477221296323109510577669484801790441098127068093182298413902969704835233346990812767202295589711352033313319841590426527237819965780376808850044075480410482921721177695207165032530783594793583730880003823884669045552090400159615674968546382598821909530300467769315685906421320140880544166779102598132793216604013276733366408936489189286201447385170328146807396532683884051797693376585298205812708784288124651158582409883247270688079195806786032453964528144331827032196056790123289197480574404692888196569409165280628621443859742157909835272698477207722481926193303036836824726208182144293827186305905540330331377551007747584309460941958722966260386864741032098264712185731201735457708695650871036650570338401879923701847426465539375489760572269078327742315842474520253603215828348424246251190495686150090819387973617946524037346870844117159828777990748849069541195759264300724505036130357028425202583407615727252559955499475675384862992711890087797102719214107078351917969184577319653849795796252417876436073149810333732525587514567066185421610863781727902295113402174910138992643434231062367392760627258872945184787089376396898686921349816401125417833623502107600827878896790472515191332043781473386491281949253297516236156804894125396780849499814205065979600959110881882944233809556860186656647690919508085811621936706403836059760854099861252316471711275848431671676598304402618161159857495974520054474779071306377383291076249912402348994817313205933759662659782439813356799955849635920915265730)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20771505126306263556753721259874345,309521317247553995839920222,1393963412008169172878099115097922611337314,3060294170850303987673142155363,2070073923553399467178153269406,4197832094177286394,309521907597321788165478674,20771505051339579931934955896985958,1185824085365608420014605821891952742416611604312950511138254655364505281027529215]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 44976546401911995524997987659621385971557663097983166803461323832017833696623713762636551034953196608640552748185840479913408185178221819306046254393676650490297253338958728137533296974533112762046228038691231336435113373094977225683143798511541654942581802919373511563594429300334691110763460180325636956833388232263755153398544848802557589433649936697263833623538378112742309183173765645502485346362403687844111126773533026250436096347202730050730843918461298743923803127482066373773222779756913541650121544698642598535299154760725216436059090944724092129800453420223229795149440885686701380442488080133644033990745083388387669324519248394558407960253133238619925976966059025348989258680717695655094530747595721296778910350848799157951305308001268698826138718261278062187390515533225555473406131020310439637653940555832932577269397562173284167635869595577925785802306694683291807544755845528831401930408942099075837257756086653153769920655577781986288089418422749885745826503230275499169296295444153445044747876081713214014561910615780817884429252999666472864144962407185020068138805382035611918834002767827706156879533591874478821785278479362446821433555510105973688518502154770398473754157858787053219607850478735941786520923848376593817692877822984811761268304888167412766692419800802229739681169422305278992036978479959982152623475926381720354425675235153470086281331110659425736711611668928303397771825615848515852141289696170155228310411813274398071543440410574899744223188560038436468447980791299484117420644825044828672090306118056406039493125863586436461194400317138632359862993547394350362919580676010244216189266118961320979449181266411666346290858281445702156199094122657275020369153038809878447795905163056279546589567148429319985513286047425591513496551250832644697258477465464427516119698156891064930494074210569363182994557079695686707604850899043238609636518941415541815177327308415919143853543189269482544850993685579209868729316386700799103687667564487784376216729153552446462495234169842964738423254097300799994112308811703309337957888105551583440702148904676784426043761162027033302088774870006277905005166186827234294904374889043973060277680110647248374777842926740281322965618417948999236962657687007970014122554487358719852506158908968735540457797746554003787373098265141232937493655711515457126718039093647037338416890811784270310677483029601655850708413025208550742639128132607847458437724422962558339214507152908762892645466852192496027906785092784294107347084663745998333313089812849961083904912695395708479518776045102478676146637900012983246895557137118390765537118761016017455765096057092334140228551338150364309034819758540404020367069583124036748070965655992287525973557378192681306018586202768963420176849875843552389643103060874363798678844743704867456625065775129639387389)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [204716121522546432317279392719275907609,27586226269962689858565979925830230,236621487644028318372981568469512673997,19285512618991841184444665775029397106104533137121585886550881,227305210901653616742783843,309521317193286483294444424,205712175991902524081382218371720866007755654346315952882968583160,231611125426809308967209942239581805788134250689839422278698515763710923004922,559527798598591228135431575730113675380071543539738631621378104319]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 20656408005284777988368845384733100718492898408554090293796166604434944490595563220369967503339359569882079793245661943243132488181673283031806744002068215150813592058661083427652088369579684546730202233762193213015384219330614455885785202838264153243604610705290458250428836366822292017883511476091862932438534235494662453789451534682194799668616188973310575688477788583942883257005746095773675758753905081706412336875158710296496590470987028251959958616486478930312913404343400514351713154453739025862858743756419376652606547485501944770042380441615465361250381665905267295592088251605985136600763420901924985874080296782064939979189459423805808140017170390440419006537848964409738741669959754582754932130942357833404780184348217133165956115154315948651371987864180514011649260278777890751928802476342092049873654004123700646090262895013587626357498722571148379278275970265530589101052893153567621928977025189004076830381780862052127541233727143513873722422374328185301315879977182016906882684946037305449201212376018262266679990310500980749147926029479513883772155337385427062174183161530732646912532495059959967130727354604539517687808375897221558159255606011085206304654935234313036983912563559857452285666996637661096394911980907074668904394283903203393157284578043954348435228741968616141332929061106686434981150112622184442233955307662377246203055350337188463028997490847873391013456229236064698134533162049198228251278620225356561097389592132408766898129301701009243823827189385363081103803539502123248671442110710223854629936569566432181545223245022816653043499316119583982995347589212054564857012378403059763272208987303968916902113232484864309941187376381952114524611424533869432828926943665546428376065176606655784921426305641618677986244103511231509040511755578302933528982364779881244910872793152025707464765294208942185885439524675542399882373055164289693827793577823909781599268049806442235577025764685104110287305577281164222625866541695993773499725686659736253591367967985306822955217108439418815994516172220317539989555858183318987666253707002332851630239156515832148936986326878891477667388504784553294413392837076848296548046592112469087931820960120792932570802088806696236400752911928838678642907319110726428828829552853427518536757091527988988780966526404440448437583135040886917360424325802418407201139383645344821248147897276247039671559212790851430704942720983255940965876755509781759304038658060672050673370043593001502177047857258679860423969073968059495283640978467905756193431266088426477472733189560664164451266985787104015886062746445110445338753505480190369481626085441275883663140633327069613577564455682228092518421132688380808185056381780508019335184626118491406835357330711289869366481852114108365648985912694849361218264426894416567031083136672037308047063378331596539613855483773715017576)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [231611788749442426261241912650715329785767840429737314166412500112814725291025,1617748203524015006598137288299257357385607433540909022955131845631054,2198774960039219646396269223030,85080896432399607344208680686349737080,20771663597138697861373962836729129,170160413383582299936507903893625003308,34536322565486463114542,1240297430848462177209410532461110226590288826398327537119761742847324,170159196122080137613480484889288039775,3763492480676610742041685417312,106348300698696083983348496984814706038,36963498604677463203912102504857741283397535365585932288318876,11195671072365865904995880461569725013209111965,74902003107,178940502614059584221765029,114901268273140674622861383409442263251474211895253596353168130365258564001199,263307246763525374603229959551002000695218139373365656979293920702,32142095993612799875964606622575827757104416788414635279179245,1808343165263531393853820791282003573424023260147991080692738538659199399756062207]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 10095301588021060652410424116644960791703473392563171354908477162416162239925810091470590532905056731295152926507805168202616382256711672635663958495859113615397391292383755977940486995695437268737049419166512217745173596849444516069041222412942995787621534678253102950749619126888416904939546743806807664293124148310676819708777182176839028208503676887589508669607367643867112753021960904879150963384484343160387874403201149886575272761768029214927700475925362590352534567943667519490004364314787858069915348117676531620064047937081456857857725621547052330061751018634877377769792101847084619791534072408060361946266671884417616833672056894318505133239075440557597636518017636937796673096154505569737097463246057305081597733639669981122292176487614224668569066882686233700993303015162132782160670666768669314805399332114451081625811470176169158283081870618037729416339172596342395328907548521043981748100108812822054577848523239695438329630334175065782256609631360010648749509615619992960741208264301150968695681593945453385625936235238479652284562873451491937463355656591407057224086298273933256352184550668298175382696117475291344673500490947051750141672204109081876153415485565607597230587319307327529600856631150193225114414324797883994769269875032227236508239869223424487489811276521470013122212967612561354996397102763249233505663773043690248587421524768460128925651189156381734735684415905798214388243344555502912476095334650007663643404055884606349849879530197016805034222852400559795763229640223166682306737694046115382625948742695802312535096035399240434982358210173671838662777552017125745020550655520497900863428710254159899456708813325881971653411854390668414220017316792549515533747749969798884492163648741240418511905678400562338877514819585856073729101066675707687936598490554995763242749113167435578501152553157419025674812914409985139214864023486783574054727398101666032299281373219792588590226245085310435876678525548698187752560192656458224692569886960117938418393724932213446736815785462592842408506396319854437364862798298442634451943076107024300818104543265910709011640981122285648238045804754058999303913084694533892007969876636747971832508295980445789877484628845406677849705516430145849414776468400610218074015669514831722762167178176127449236415492371098121911018839292476040303641353653040057118171408338212163123244447569653298192964853643267659192297260519366368050615171955492153383909087294999794941337971991854357994687585262589400877187043190634996520472031240460816012571201014450673643296570559758487804358108733707200355762103547061212715075004992448268120237073486020277212109527927602255362152964637479329174676953939411503252812212968077713032114861808589309917921809182107240098711010093830015079193407241864426231185994540385810068056360847984785168920949946113768899350109755469617130810907932)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [304443655443973492813038657598388331612651711249107833412490157645,151403494976618918116383078079516967378768188474674088915230678821,2535598632220308038011507203878,3387157494051966757516339896103,4215745322583252776,17850105091843567815125831564975924,1181544793663738137769156596524914416607035,144231542195280534396027303168565632829,265987294922151439010520895,30830520495764186554722439661018945,295012731618341065364528962,2476148492572930182280358289219,2179035620733156281831045226309,24989127097901136785827553160257351,29074789135630457397064,29074608980639240216393,3549146580727160650,4129915477421837873158001614668,866419994681165,309521317301526822622420814,79291638120817755065834043360287882895715547537239,17850590534816694935412564659429212,20771544757308350255089959535927135,20771623995141681014752196869381984,195419581024426477098951613182269902195784606540103193632993571258638272716648,10142403245063541571758180453605226,5709671416650001142848737750096235078928359276,28272869465364173046263318892597709231259741910969321421796630681314549620,1197937505223938101509312914254782700904323,195413286604785092195817547612548510766388614854512715638123386129107554295696,19482031696802539790229,36961831102847579486595213214743910767055985892636029781958550,195413286995717483508635774543802253055279797285457806114072521131809101209511,13114378709591037495997431270953831298842030334433799839873676037628432528646697279403,60430011059561227680220469770614481685297543153642260587787720542858095891828728198720932708509441970,13418157914145227191857610941309930098054452711713119639480341085402089047293962641407]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 69128156571879055550472352408542640688903269775742789348803104212744987369399764170603923825110003634197874721075154530503094574344157625520410482255245778034705709905983535632975749277788880226681308023461055600919094313173869341859406049435006467948066569793039004246987600233782104188027714119565470702752417525426310997544884616172452623120940347972210767109514120197207924261466141149923321242928211690889221675981225224330979588904362823289187681859299139660242401775286114412594694073752651925768374323782395238721437775090395249786839922704305276409612221533080614966913033781599045703629109578419494022967767521552389134407593595735745397609699410747241381522048972669807190018982670357163553033008880495280821453439986638512866377701123538687861564578222264741920608464047390821217582651174409669209471979933365200839822145483120666049534452546881185143355205196765981419688192637219924419301924126324732622509568869362515491156230186989613929763640725410828112236119845331078463173101712831380089949194939300799906321402790858631491711288419390373477698285369637620945366429196633713172042173411559605984334831257554162693414380279044524672216082233858189966941233767577031186621904752184556681325936822237303305326481774642092332133234594655147715571515978121412556272510109446178697043321724206583084336630305942430985109640647120737292799940712630807083517346016557308191412828785942591095672015101028767011348298420098468690228898890395026908414503974418116407123133222928607118945438866826663107924283962721699564835871505807360776770580762624339695992801813422007754100611532077514694204256424695990987568856037414884940076853668245602062819023615245424013314381062884390630547414080481667536776750745759999891471456478170448010879735351088769891279627038338974291213282965732510326099236297492587413139867629475370719035088899686643246620662404974909025388206951208964938594406625715690878279622002460176325008475073144942370515753750277932463541581816614739895418046155870893934324271671215517254737988194665506831359804211189740694135244728936313846770075016045522115138381708654073344746388508285201068950508874172652149180702916677256927294352470176660980455226433536374254762227701531429376380592515148884995889818669855459862440524900298754205642573112542228885337355530667893315864713295996247048711801656207874621942450245295911102637587590146900438662881110885472745553436950545739591967848851371038568599421714363052115113469286374117799430176059252252324924458634625878868181593705953959806985171373931095467278280831129256225542854350058212539759441062446053508162669954813291676853209509133965677833417758241372571438707680259968915085046265944152173207623895029354889119069387866090803093074966327573611628510446150421242005954117102700628095744169644180700942099510121993318113896151906681333406389585790747870779915956972)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1053669611143396757917007701444640738124002889399328802,196317581409067599468118845057106891265864680904166939001785798337770354270301,253901430926938898808397994,1608256243318830087856513584108032368235996414362491160753594139460968060794593460,151402691433995097022611032052337627791080612464820970978027921599,1257898213499503969488221266113,265991427100934502077030594,24106424852436611785284657440149423864056697205765198667997379,3367337155829680722554127016137,19960030355466986186761991059464398,2535528504486714880661361877199,2535598623364970281461831852240,34388009956585592348882,20771623995141681014752196869775571,19797929626853561205993386574242010,3921945176271007095977030377692,1267796893830737765706001866973,2139398573428091102713608954079,19797771156017880778713777266516195,295005647204031174551429348,261158970233154638063100134,309521021180690184077533416,2535598632220019807642335731945,309521022045592426819379434,295012141034357510748791019,309521316328595364503642349,3763491271455481050865130692846,680645826161658229675129880873460645159151,3763488851832612105955277463793,34977260815278487691507,309521021829358086281650420,309519841453951931620286709,18596551996449538072826,5174322840856977451371709639765039052998992125,15254035992299359008612283017781504,19481311094466365251841,658865095573719212306296994030896693797125,20771534832029731627527569276625159,170161468306633891232992272972762734856,20771534851374907582130056791613711,170160413363811540364402269794306056464,2535528504486444453575875584273,17525824338742845138919611322622229,5296675774114599976806243540930883923858115399888161366295,20284588605422479766244762825154841,309521022099644417903714587,20771604159091850724716283287855388,170160981271278016495393566037111693601,34536322565478410051874,170161143213603510025399855116448653605,454574999820965605759803692,85080896155065975563353879781588361520,613532320293169,2367151726802740031521340154165,85080896363042316620249683705732292918,14273685695107717237237790073166099473943781694,28041825482103433355585,1535988791119917531572864420067928483267540072608626481552497793156234231712626550578704703822,3763491271455481086040912355663,85080409565402373894641550811883790711,7710893594112116656223490600373066839435052541787753710015768660366328481063251370366,51428000937452333716737784601516206445732088756622614514917772,3525793483219698919150641635725,236630168396481928782963299904695984529,11419342834629717435670828586998769538481217942,151402691433983120382068514635648678144797710704545645524821369239,1523388389385445131519068420931244781738643457584246890827878800449944,151402691433983120382068514635648678144797710704545645524821369241,2386233388794792762338009642011035096242402012867310737594914602901914,2386243261822136689574262571826130440345431909282504539074094694556059,311018843107564630821906193448928635614386189782744614512068026780,151402691433995097022878646439237866003794456498086470224391070109,151402691433995097022611010268284294341526023862310294330863149470,2386139595035025453593606808767629327263617996922969623542703732187551,2547919021092617146834114758919937799511500656288600661387685576991139,1739122266582655274200511836687864162382442227557313653023690021036453,2972677039846908326,14246889655566953781975121281424944654825346128982989313385810091533558183,31879288692395890237865,37783165745836175876522,28927161102461859160491,27156814112127991046572,31878297830102413664687,34241048387993196061104,170988061497459124159881154167631769911228130626004749604731163561495781073329,36012007788691680158130,223463641323122146890840558989811614296479400191155087431098075495908319060403,37783183533699854131636,24295387436488128436626344003280389303464543461531310782853149122646663605,37783165730425295495606,454573966497074688226550199,261158970233192013135503800,454573966370951908428538297,454574557099107831360840122,454574852319145377717313979,178940503388830470720086460,411052636774753270959333821,273246162682239038474314174,302267466641313578116735423,297431761831604795537121728,411049685295701477432811969,253896560373899528607064514,227304325025471571130573251,1363726870896875210409176397417940611155365457253585935957943610369961509450310084,231603615490972995796691688450928549302719088549897568507677987565563514347973,226171002020208464084668977113088823189906468384887356607376518577737024299463,268403669200385184256385480,413471373767621662277951945,309521315283707463119888842,3050430545678850488934539256267,222465965307826231103480268,3723985993964926137249604329933,3723985993964836027870440350158,2416732202847041974098887893455,212686864563104974005258847624517968336,289492702758394301946495163712380902740319065606022604457323031657382882206161,35338666883557075666601919415728464246897456212761228328643374935240237522,2535598632217677814875058528723,2535598628087192530390775521748,2297844012811094458693144175061,3525783811222792113375952396758,194649011763306897114456535,3367459261470054914375728947672,2139310312397661472357356462553,4278467070700948196155867685338,3451278010906652832101965848836496032394640067390068211407068395102683,3367459261469784698387616653788,2070083603224962338983527735773,30506893262560675132521545144656350,26043812374326155910078478030627295,27748544975167638985794910595899872,20771386279225018552927245278470627,28884458940920835214720812751184356,20771604146999492466574563649806821,252571250047660835529323774009815228902,2386114912466665635502974484229890967006043255884985119844753503052263,85080409565396324542186070927821398504,1203318877138152492454736826637942705250793,691530872677321210459296418401600739631594,236627572248052661368698637317915697643,249922448552422044208484159472370606572,696982701302300468184085237422217180799469,166828499292906827820281540474875929070,696981373615817339213923635121848692040175,2047282288028295518681825068084712668160496,9679046146374939158731400520604048405415125489,101461772545427854529472415049567644276228713324258983654432924414833627117870657025761778,10883967038906039251530185089471015302858564083,14929438210473252244559763436265972,19285512615998686455677186341470224432147424820601840893846005,27659666987518027888676517303792878886022654607965320934735080419134485643562451792191159022128220755752019714559]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 7774899035189925524959926410283302399243628266467228947330914989871908324314405046450121058422612160985585698651939650608278553589110153510009237500415939030403809976679227903231507179854516566233059923877775819398106890509975396556813718157180571935762016384378722419792301427816953457163572288453209692264927474106372719511156134462539310219350562270423865210217686419416737001895432947033435958737173363679494739397217753194945898154073193300145929547649046933578733841200016365903726558928250712516824915470849939286438938925841422116042143664290194887422550666322623415787721747724726436528228851721615269010011983393893359375005516205811276319769816532493554333666128963455445881365036137434665885581552199232222993632322640136960821509626259918892666971665782609970673312605806292525672973918829130884227911841870624756764522000200267472752530330050599467508962685347961467100943481090801089260136007514347357594223301727123400147661490554014839677405608104314383260948598534723216731680945945007698274190794022597763058934257881645352919502230790738928536446849691671336607256167338765963131949765911880535718544528914742921894773374298803495144656911872386067587998103784875706182321669912787698802633151701848620051742012519303483029318543197280347484608743642139584570933753620315613457813501832082976382201716490345160597636519791130386671588103012103273841758083447407683662840587547300052658361132881574324819182621163483943400435407672260570703974446195121666025766516655592299500871300956060055649529661968062008680442749247651407145693061162248259928564540975200006841278634358828341498040355769146287113120761389664658189349817258465289955450491803947829380241873342542644325149901417294058528608919352135647395293673802896533178701697433609810334043224774354130309602239352234738120260456337977308698701690525520642795219279585218392475968226581163408822251591410100002439540073827540645361926717762335470049604321205439844904561765141469653960080100563891885428383934775818268221824027502990164521936742327534566922244057031071033897807693127662532943402399298338751142285988987854247691584637007072496741624831869105784336608090673032886532810913000531887160266164453256808611254308917644666434872425862850030306532228884537808842454082676768380768788654414397735660259868004909224629356047477926524169083827180442452177258642024627275144037651448230270560004034024214447239087363765275602565732052496041967726869005925596579160348243891169100651720736828825205489783893651905289478465132370836247968988277904833602464154884168994890120005839553807694742100052953730566707067772124112462491593961872612189147799723638357279245630253108065899754295799171508112140821388783771738454381593093538939662997980649466596176226055690138380886040034077588884143606008783096529218097754510871903168172064737393842076758714657602792505663415119059596312900182242908306256546923932512580382678095950266190152831670603132509234009309341095311774048938034854587527502406535815620658930349604169859924009982843432058615054294645990172920137935740075654074166096312518785120198430983066907677953644940738639975975406868658186450871637562105540773555865720196064478657867910822602967298267948904920365495774340510184606603140840769262779779878924274908908889186958811518333496887347511505998130776434948138253630635049865322734334378320509480117574864958917327470404479485595073908675395320278498637656032247270824796906356777662258322708132626121)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [166468798434470796453787942857260713229352807544879308933216232107397915763214,13915214863973495670053060863116101098677171193718863562307203147541668368,295005646213179884780282390,34536322565486464950808,855424878404122,148219145062900388755934261218189828642,4278468282136083506145896522275,111947932196,873017064448549,32468593693245193642535,32765308862096431931945,335703219640523354109494585739170342179161183054345823188800397867,2912019821923438599659911515176125503641233031809779093653996414591535,303472260372298475667939889,226180719679064745198481685249342909241743519546320172511646187411844133708339,297410510623926146120344117,222464193483615634893595191,286547592640418585009414713,1238086335987229891461845377595,2535582907033158461037272195645,1267796893830773849479407362623,17606389428134829904078548920492609,107926731748069274511594737703787253348072144471345783425150952165565181789915902621409859,20771366446786321243175550312145477,252565327623699668998584000358343402054,680641836936118580722173575125834830701127,19229903342308632714966078421951048,23964885522699938952497905173288643536186147934595211153858180100378485322,549954797872882535423000510619183611535947,2535598632218290407786259178060,170161468306616958448945092270352196176,309520136601859292814434897,10304424831359697510227923646308946,295005056259649692946293332,2416681417779997295628741403228,309521317301386068491067997,2535528504485291532071268737630,919027348867746663008104843996618211165709354879949657811130652895186657585816162,2535528504485832034396907987555,20771604154251276929176833787716199,223678138060719571755393640,162183340676215143111669282402397381236,1897251586154894423203591437769040240990285841047096629300388972774145379839140472,84416120086069619604328332739973505659,33832327020620519832999479015531134,33945450215193973842559,1897333008762139932379407484799746536100171282367377778448874540983803561883361922,27278087715275379571965397111767325677872850315876177560694477342975877764,4129922732009881355041239884421,84416120086069619604310258960319701638,696982702843496172789981111226475985134217,525619979149963,20771663611648759716404789316117132,34536322565475725697678,100367099473929917360499226163857220239,28640030157249989430477396732699283,302259497341694917129953940,295010369642523277441131158,2753332193642307786440767529624,3921922203876150990060539536025,309521022099574049157309083,1851202544914492833735786263228923781472924,143572526677257799496838896751829082786,20771623995146403237001118296859300,412262447948007033103245990,559522975822507974100159328433941140901595751688101692879669977775,124239058352607228393562359410718467345039623873204,15255103678543313638742456420062008920461075125,262354613766525651996172982,696981372074324498775601407787229225444024,231611125426812606404346489888862520665456190530127012354497893088060539822778,93547256457698592356981539955834224057236826645183,10142403245063246333712832389964480,2198811229291168968606778942145,36012007784290412421829,226183370381072072903221724416910808494893422341740249554321401053483104363208,2436534405707068896059181261514,295012731402225464567685836,2198845085706867772596064838352,2270526135761755632660531070170253995205334,253896265442083553451729623,295010368489570968790262488,65286421910163812320961241,2139382852078620761446905832154,1248264169649083602389382559600372702324977192302437088,22728766788543378645730,85080734133484514815473901388221539045,84416120135587221175743495349910627050,2198811232538048215144958812907,1214254436833060366877486708486755272647405,696982703574168036743981461126198185714414,230931693194456982004687599,85080896392779478654073337339754603248,3387273555357868333020803195633,4288302885413498270775617020658,2139382849865011472601759638262,20284727295819214663316008589943543,170158709265010602108694607722730971900,19285512621986093422249701170029319212284650879580901323465489,3773387534082001043259992630074,26945658036947316721011989596566250527776491607524638857864439461281162095,23854147482525449299700231022852845763005771868085871552085183692045181813,661533010392540416147946263280464379883640715240858490,994178005563071179204554215118179212549145548234274522893390198204215826246913202238580220927]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 226852375012828996912444005835592913125670239154740041891871950856285561180302075675372773660496941085842362320129312561881652133109631182910618692517544812713546244641547659223988184036040587305416580997945879992711338097864525238514880990732380292625805138321819799776971010953627839757761298757596653599685159879803141485182671919290086005670311666163834728164757822135018403079616768777191205034031355809059403029434657536306910173191327764877103659139826025233318941640180886690188367362280569278008177667262580808151493769406481881594404696462153186530784394423996499744207352015027609169862122526849442547609712904292715560222025058477440932363410953628840357983371806447109426708441024418335124128988306506047041532390548810348180319839785963327657432410478003712106274942224159411744956212781876153404609555855219777968176071426633212192858721765304021480506187469493467436884666575990207986151608468755733866228107717958727200826739922288432029859240039928968847370355384447177354913015257391366613784633707267088944356263768943218843885995227939416136948495772145435048874124527128277902665786018938150207061329815219688912875475232172129085867068554353740126472621837757392822215807262839551026860995294714389981819553732306400487443194040613625347795948641700202149415206763505680395263387926697817406848159630731932349578392326406610138571355510812352712755752864426960955728348750170281443967250487333325200329552130776404172990500164793146252695229548019729898148954235106606608875844840876254730137445438531188461845430949096769031932443240663481214952834316964872264070565692644262202411267269490163802982107467759325648146974954582279050338034744599388915322469853381297186197656253717361794369267728838123914010174861800490525979009768717801150469291789171393529745467652376530346662308541135212907663687145967352528175442057175605169806476143593716891411335796263401408823172929452586858604069955522348390098245004812901817114185073501205162107326371606446413156219719579981103426829179366485597276770243592453204562272278731306493102969031814503347932337560911482055765446416406229249957944935925173704801732710215385826148528810255454802029248916201059905223565885981475524711843962297932961274575876863833195040959685820931225010112001933973997544900576816844880419435297724472738212245188985935161469433711997529474162690973558348928844669194966538022228183013090512084901359436977424249391117022909867548860457242348614495703725474447423559719007551575882150753130448107875281329827164879754633373919842941394399572405007994004748269625406118908485018565203132751576000414284042487910410992305700959201339329431188004307661901652151382173120154817175569287424600960524518253908662205767870630024477163384348608110165618190238507326574488013613321935872652052313748762652738325029387744270905403786235905635580209709471072056099524558705629248893343196296312894065706389552331468093615053034097506010608652735570770878530367973725059085294017416481590685682292995996227614396879472326884596521161699912256252988117045916845564905786864740786296008079630080716246241822052343060728666732021941888623735333995209837137671886985142451983834820507211944)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [204720340303358077106284402673322746966,355454296598304289682668775433046815856820854122246373486427792591,7847317132555608342754781127698286363026113341847342867676,10618069070441135398666672552786045367008793674755295601885,2535598631334360073257547162876,151403294109363384280472555353740477901424428073977293305588901241,162180744597126237475716571027415819647,85080733846266708632178633157949318541,294996496465969952686630287,926438947315060002659522561783188880601266179725690444773795972909200848703350162,113088924896437664275641493526528289295981175628535156540751022024545655743993,1228181604385673805811535111677,889371004195743568016305345293114540095143465510492828899292818725850401558652415]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1961115296773665198822020234092121340231292212118268029528975988219336949963110156865677605165435095845476421556371300450557427565447883492078263324154255031268533426113808407453785077446823551867655681583556312703762194131030633257562931472949772851336468259120116619600127519754279926847822533257243963396050199642594859850723468467772367780573553165841083405692568150087399505659051604006265866131540397073172599144154172987296784765845234275080083945515831359359176670051436498000942802072073178670665665238071140794172808247632175824833301980308212248090910389870127365178767409973390013062834620974743473219201246187885645764185447567728906380793924171536144888303563087996316722816134314867758221889201111443689640082637991622980373725478274284074784567078835181384047950649852204012826837556352666056306455791459647609590765366047947642492129375455653765937281797358144317373509205842998333207392973223975133939225849251745019757029356136488393612556234994845392143634624313219439759792486566673014635804265897951024174582578932624671486023985995134837578303899351174922313731103431307806237066602112306760093020751533426064367237977455274992001858347990778482420647175436479801346202695082966506198736802851595421580042477176783427182836093932734307891947220405037890774951082908605446051292153068854069777677356892384938236228858341740581013785530076371927176587318241833195651980079849806093353945811852849463565519649575822763241434169798163139857115348978723857255644899923695824429663963646035957310519903760837597329275745160973534772892907831767372367728353851402432801181598777957071759286750644534451116098905103141337285741178829539656359703548746345418002603642085789817586140983312729480062190059451322113124268291991904077922384257153844643929464121646485040388074514805418433733457896531956983517235025179426881601186696948054070792206652223686801123953911847385284343409724537398262117342769895585776012897140757066849547150175855522072314366384824511613248422626056647235574787315216278478201064269315755051514728208352176826085812312842572841860341230260366562268780156520115681341856035409948046270839440068214389785965555771272357790941807157462261111771240712786448668128690537566368939977571488015858103887796240591580635809646895514860563211966553506923251550878680173624438360253944647857061293125866772932062659689496768455578578629518737869510212796095269171914759834606796882826218124791636150245226239988575017605558499931359995107271877754838448281395986900955584885865085524813859575606207448899698234754316493624992625814822572834304449871650367934188106516996940253115958215789839142948443553945348584582594848907135671582385610324624655574808389771434079540716478789643113764050320361514019690480799117338826107372703162442051854007600867239183592526989069637120877114306223680254952585363792)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3367308141019678125708656043538,2416724943979443842336330507806,696954784917943419850766515666373256734241,24990275915936674039195353844704867,10712750621067182310453478981504283022206228495543220968225141817990080308,294995610878112840958043976,2535552680640932999160428193610,926445279142652175999920287901642409272366967001947221855852234577252413880821610,27155769131878906226540,7710893611302655604366968892018334005389762390783411139419814919249262247251439413110,941271192785645129685988081420132000638619783039963141427954246138151377727285148,365327725823901083857645467324392462721652067441092098597242038209,948681886496833366193096624460688026741229062058564137526479531514657818024241105,60703583956357234142121460366375922482451533355147425028962556123402500292953380986077445586661042152,11419321039269182842349810977221358123110426615,2582552817688457988103080131050572617378540688061613120133355749640313932788395581452333614409407423437880998742276073471]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1734251336166173924929691902330394430743998377890264500906682128624655624080322894058392003658837340025738642923682630312873958934646236202972187815058765015940444871138721753026903726430611409220693460502191210857353977951577284643567443488576473367965111923625152082112368013698560311767324779834408798585933298639254577223410614804582894441654529441908456273983693877556234401508660328232102338960111711556511838333506377149721563432995358098954635532199969443182167933654145536485420853250982545077444160544528766690054896075764932857015887844856001456562839342943647770070066609302931353374431887591618405160468303123269717330896393836944226336880537961802709574091711694097998718074371763185661778153716629209332289732812785920331815069755470134150387575808045110979189401466505633437309554304595345121108587152965988916224003880030746518920014125632048312954159111665668629917665507936194389816388344407611368370701080300170586744603301636628617224109693270747775128359631494356402750992889159706283185333513504098846177900889952338670193811970825594503003616616228889217336532396173792664092981408879156053285789278260543686008149291712779428194539759249205510165266973740765995893451346483840437365774424353985978489739448690153087778271462754092088169526820411676831077866040923352487099936362040848184820461339732624179007659530384093542011973832117878923029125246162606941560135385200583508774036344095871081592274604071433148010044836334992670102959565742220433571789487198205067922198865605975954418457294699454489705343788001604546436685728330209528658762822861610866092641482967696873756519616481563829745322629269056116891335402321022649908191873939676144441066935924819584432442454831045555980795792958570364574777489322367058199091293145477129821439485894829356649007016896501595137943693242232707953433456400440565459993460046008916339955452287956964494593090450891563603492141088757361557448201480061237602640308742362873803442455244073321335844907652887896827799130817347979009667997019491528858994845348517776439018782564372714357563788297258377975435109857422310368563060823315847661655987360838276977098419471894046099863799032199536324276453075468409004678322719134061521282789751479206273847688300034237588906230272503357618852054033610798512698829538412613173585521184548765692021024778911078700228389929419151324115840392024708140863278727671610903303272049348582289323154541658195874951033488981192546175101828224033796235467747499011090125741782527599835862635990072620145243172555703450014579185435604262319061993299496889568975199759768212190079500980877829749877385919790909305396313070280356447104070516296945959063241199570386717124851033164171655441274170084473272883078920200394171352121800247051678613231615204981072985595691459269984345070199940206475237797341964898245903622)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [249912469606897050685832703600873990166,2178967915869959563756218247393,1240290848227312354737883250339520002107370734781034612904222653573395,1685148069388348970285974162147126359887521668103494848626890559875558,1897307679022302572131457478262560990826278024653285365141791777381288449478388206,13252660694653930711887891891522817720236585828213330112745937949711034870,28381288686818846533944876741634057512009416695210817441662191048279091705,170156437417204349043323789590674696703]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 25235361456276972618894846881676192786199024022535198198863186101175767973549018421994818572350131268250590183156799042306190936545364528970973444646865058928476049220275454464961935089233859813244319956441424858756633503934789331014490960920656187402957697136265100292810698067317988479680173686556404887700328866482994829532357702316056314837965650527904140157840506748403977359708269555755842289592058194122817004084186920193732021842417342118480568053475944582421715934986868645303110288821832472035216198110686286026757874947285400173924471356885025709691734142534632979296771083458900495816217727783243715337749988299383335167834881924947813003314174689228050875832893595143890709595880769695619901448096749485209078987189182406485416247245850366637683802678335259050976436592354957899061399836440787888430131655736892140740340321139476726214904148486171349474665008168505389523577321298330116399147690002157288888187487816933334401832068555946384387856424246382082804921438412823894280039453026332967308310625786504203837660981858560672993316845959441393116968052747283304966073745072314354549615630983468467081656613269544785606639324312801558774832239287191831650702973671432168674648406678738456513388462274496510249718905512900073754292942348799577205318212579951125582998863286998290740752054432760372784417963722169796167644887043894204719696125483856589288278378313951275387665443789347522445486663623633589400342206841948250958924932973161200349785840892757342632664817109964911244117775876509930024104794284321577439262381718853093027638526666772690011649007182466225134014578345607880994572248550710878476832898731731532273074693996726863870256040186687940774836202676405539995994101713046315057582382296188064110265394159177549720178425447560498527908153673780952652405489836134454609130903090251165918893098113684263780729254486492492729277419496322876048135623795616261618407229669326085299945363445014353787298814281098121037323250654524001388758643064100851843613325362708147747441502257552430208524795721616228334404427723052736321578842749753247592644257270721158033166564978595695151632126915329415856211035167207074805714291891943025547669180742429127597580511970622864521460494672869663128186038627136227148351037363628441579146773029566291442173344789944113045121867661696280901644458932155396542310408762752334114411480700788282540856646881399359498904821524782680370721168337495097476113610234328347531309094768649113163029072948485546728103382026648849528670705028919929527948267838768575606345088295538740454825780456810468623672767201516259330767421547616881546041314738693235239757158045103258703886469938690133318745791393774863729127655082766072766102790190562882473122686498311621107673812083519480633896300876643762935918655622361025311560761096)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [151402691433983119285719208399442785200141694709068557914919299685,1881862310573575060661037984483,1685156299120749000840169965881955536673910467038390919044390807825282,279811905220483191107787495941193788328,19241591312678540066753221341287345228207862431253802004906094178377264292727271468773972699385035501170214464511]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 636465445690479513805882361613465052860761696451908259648470388244446746642006304490361731104371332662133438245535032080142956209018113464587216505337434604111376715746430470460871830363108463627048771404779891555197742224892743494086358691496258145512759861519235193820695407819287829217204205916820565689235030592886566057440991037753668089479555485440280818838541290641688054342153811540926484805061572625693532031687421560739842917884381294817574844160286272654755550302201335123780080115810382802471316481213456109969919315403253618712897403070498601224247841448727573302193492013047405614535580918196980891077956403565273968210716615334613428964256483354776751030990306168973637695551946395872476142828622176872416922517150639177290167993598365664223465646833678542647677319443415554841376990346102901935916709877097685199435254993187706836777149717389852426516819703229933843465279037704755753418570570659055377854530664556143342527307034635769687651161989164399296127197175950497244131006862256823860524802226609601262726094030689743860718660639796076691605329916441609391884906168077274916509083265999462568152159924760463482413142869666304059360284386210089418087882791702104788820895340923368246970554473354070682897907640495605422890752547074725064818523425806051173598353358421754918312932634731092414088838582888271407062662279385940926574713286914271418590094645911586712553436738317969503248342851242734961930503518318266819140507141300198140740052319721439084594616265759053759060739145987189005565411980969719241772396347142552767301054865971056529462221829658772417693404188666279411758996499524767822974854115959053669673782916280088610433793888982301827457383068548674876688490658859553988927216978590328995097015476695950433322505777570756328525058190144795033324812812822949020623908759640331437330689129950841604921032661808023574262199047596882188715130389955062538562016107904251693454366059459036739583027847270290347236106622665896620138414616609052628426489744186434338808425004045930445842152633216974326527725707202712677440731801813808332322857378573449225208201733500326414221173563458989714520624610460293021965618833160858111616129338247749858400805048300787946160226537790988273759195084059480754208916867969040968773658557394223951583989504802556803616735061618847895211404891722109054944191463908196255785685921086789742955247419752835408151184342553510136019611724764604676500983334787588299130862998004968261776239482578300567533710853324087914974256009071820486368102804959616327780334591680077791905276017939590488681840124029305059629961026297067681390574742290567817749369011741451335256362795197305527730329313697934202450927819964623160922174576499060744388639010294197291896004285093356605707802344755350157122432150476657839443856412083788510860)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [310711646244830856459381769,1631228177661059348623503807533767703946175288568155483514319531043892,15903231575286415233894889966693536,205706551439007442661862080340225385728457233842879211588928302241,7771394491237877633266548773060130789689231904530542162763181026325441071021492956323,461828406732355221535452634,197479028652401412451087234427438633203543554514711312272185257467,116934137531453495770355619212292957158370618830334,63665084946539236326369148844898388416319774516917971879463919679283810376524155127492095]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 3129518730211320991644812834827121550912984013292627355268640439315519271049623143088449968885605109212264164963148084883400377154923060035194589899939530816880831763651636495699327400346240489312164578400203327783722345831707434099739057452267825123585074874192392284636804209473434798021255963777896324093093682207820103005051041154659082393987710001593826782190016978996996892591070958570131973829099073476126353239687827224075610962715911514533683404046793852534669228027178676163947558226247892223323557946161856365956260553728256274594555932631593238881541376856680563045891606156508796595044556476029499566685905151767385527419918530859977734131011163898729980793821875400595275561818723384688174256612893302025130414278649089357734582097685812560992101862817138583313912743707288540804378344095861883181902509204119494279944975920140270557652311127301028671423344952942660591467262489469743190944510342572866389280610948352638994413729586723020253383381351182820032287313314214421681746444035378027245456789948783865707584740054666922190316789861614691571560420170538246975245735026010294526550183310543991900275561594703707146085270262369932521511166536015670108958217824809794526625563537595645432449540825863130575257295257035574072330394046152707155955955565469148980342834935359740056814937228197854355834227407340868687847353375047879747027220553070673327761939975743203387197534534621133115897129849973555182988694652807642522873523303137931700817253861317710617273744316016438617195050971744393146006486272084470124000257897761238447770209642424224827909581505627797149641754448435849518094556832141766536911492866011465617379228899850375298390239457909345823245650313651136180930700944354791298736546244118838567511186362812888099865381897392925911622438629097892688082280326121186901327088548179604273178181591901859074405208444087079006282872885624462989699269756471184562190264497026727203856633569348271598967118982044315323192504192747460814852638036770488248252191260724383712677938013502222068215324780231431549797616014133720922653645033892542304579580238347683104243616434908177289768003394739341661869326309661849898839982467519845597915333623208479825931794553142102401496350579919846256849390530456278677050804720671788821736061311493154954094229748849668053470215524815080365427169248236327978037291373053312171460392588634412360723589837900074104783971151546069219879617692589718202915412199903727844878381233154673327475064056833004690443877643487446956298231339680421391189240659234683783992169691115398676897918112710960068551782472177129182517513587183195216390938316241970862234434036831725434280377659419547281859409930537876616058804673691277008518822571101822935531908756287183290268758018726265496024894032307769479742579209105097623360419286860567087488260477)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [289494359110099563860876483643262940492386869642448254304592518145623602654845,18481773856687392490932520556572605615250638681728670352174839,7650185208418503156918707334498416414195621252211166869424637380240891918181344636690,85080896432358496339493670092348059434,295005056259504555800031019,18599823385236012462758357722711984480485011313,225983688384892633251036504068360302499,166468798744529929180708154966975387911015169089592313218611773205009588711362,310712236973021965912174531,1725587990594352076840090791452845888056345459440191633474819230691306,4697631723421362379701072854530764756159010860300611013170692794498137378533928254981460466224576676162072575]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1621881667611084548156628540774390445150424264268509236404131546150607479038457324477321550631760380071964035020834475471395943698637785825612380750961891000344731577625692822939325381353787427541609353353674403045283117622114371737874808595732149695492572041000366175554109999388713630138899833172479275832029638237067621579444993416431163375737678048369063628242339785922970579739254892347567725028856153161916214011161369747173958398919256877292152361869143098054191136801036261120331858731980605861869110852584452267880300214319817885481424169929767205629451780702025831459352022394886838082304302180326404130491523005088345823495497694367866795463144336344284017909135849217985444478700898239191925689605350481592058174535972356731866286951532517382716455493804022582585414286868942912726199596727091047790938201941395817649498987360822950517445722075663384034231309037624582510062614067879880706437368349487590375024453725402850308818934653903812529109187088649708555704747999769273391048985728280433255758816790008800189068324284349273647360788372034805352126743103680781669704729767943558715977515633099345651463060908366987336672529469901126173751951130269413177665040786239487196908181353260431657397414491067325165980573941012903221713189322994237529587352340365382678945320422972631472581020203804458366936883596059746988856169523655179534697588464191700220650203344580944345257125722522642118817265165608199703041674918790095196236272833367457099929639504591199391452163810146763091589524834337539493993075554784637654829354593785089284563642643248670681411351778957759938887506912544021643850652639917525362921814483299674322200541376910768588325494062392760190057375186699694352473248061610602661387202358568524590489653591170337649913775881989231239171808735601913554037191376614353369843093207050706643138526045531361561160069168675833645385494457545520961891992734538246140447221634483164918245125264577507627457292859645775183073367256037839236886435819948835819293953237554704612167859117707270838160441708619415628774236932696607534318788514591870048754005824791834953439273526421714969993489411156279307543306923233148849074271665468994654619055553691402026059305418018464576018508355694086761485540315056654562116705282242940237427725679380651702404103799411631849224071741327240189315236084340331517109377814421699805307470343774760445806331531855178125135322557394466458252580706890366365291440324125510223997861998165010901929904070968336344432892809425272561958271225710959191015175504009865881615741583075619819380304785885767176847635778493955330475027741409384606994750929633869582546506420596324667391117042022655748607240158368721541298030418627241225899182104284348201038726717671174058169845621564194927524516303170676321966358733071312668762490442266589269215520226286954884060485974960142734259577)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [151403896711129981401825883589524943568216397594994684188174741645,152375997271616650682297675732467190718902040686874,213351479155282403686107757792408138015,1725642293249079954301350827649596588336236516300134412724555256852836,14136070747070592843995440676924523167894064035503000656698181073598837163,222551616185467298278702143140498450685228523223480770468167620943584962965940,696982703249649478249851419846925911847372,15166270839217755228729137382766078517408068049,14136016815657923098831615333248924932404856500460816827402174608510710247,51404664511717726174873666241752311116470192658895305482670543098319869892057198788128490667603292666,2179001771548941640636440670717,2159119771468162565584593777151]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 32883935924872231762564710676147335465876773905080898633231464404912874196434197523798191625707276810652256559611653247341509314695153246544370420817671634972987087517575495704334166998835139851826964461538338106467683069590931239174072146657522239845284996108753166149362565080487069628137470398732747254161534093012766196074742569021571075554565926999544911900385228788968978808261942006348213707296944863750940610489810085632958972932917876623719261271588155929734783674738778279166509661654438529721470789976595868740067792004955463325107243730497309379990537905186188267076456597579329811018815698328006766703277922180824131282081666824715179609966433647511187137780011710136744034734112012873018646983454350868363954288705636100322275637661717049204868870390114484213357862309371303230982530892406251813594928791501464540539289946999948384090800775885229524587701379562492115716561323295112996780322526141763689642778966337069507579576424226512655068807657859413751580899567236123447740010674222159890928917869168699092698169590455075588151019987633202066233487268043657676412009456813687826527798425182806467186309856337971205510733326751525509027526498360932534515087473085461047622964664372711457608791908818177496453117761566139795498956259230920929836524523023410488050343263373978667540495178235966058980055826242940842148608217237845227384026956080774086137228792086998758182881155277044162686435895257829202437607594945512491920503969726861915046227307765604117154166533928868759722598745962238561528779385002266581477183461817942102600464209748358022019688290104562430667209996117280938726558960175786351478248668302017501889985629441320093695392462294801168747845171435221304056835689371353441085719096279943517557093697218739191965435488122962352448037114022002165017104440952678313573721124962210068582802055893505972134679483426482419311808727197334147467186830255415576847342016400982358508576060222307232651142211119600922169344112119996181911678697211626365943453342885921430376626814855055468680807642655266398376781718878372637216185344547331359269267233445102354649631591641595243084410276921525770822157663384075137335297956824715014316868195107365392996795034111525861899536729540703645255198128311794801204368952391182407655298538978852114420779758016634187973889655201111949504414647844391103883314468089550311126094751381855023055116355251840013349885376455831155895558769777794045890421487273759722093102567441495958614901387473997609117069658484960995680346462482465288412492442059915803896923597545367411162346986758326656461282935055138797632612130786395281032097326434099986290294408957283779788818384106190381599809272670146222746862713837060088941608997182023244879375713148869165941913609897628387160658754621407590205614343027471851586392705466618516896641796080740858237333599964)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3783299521305104727055732306433,18481773856687392490932520556410336431274333576451005624775260,17606716251562299090001936396481160,36011359208764097852041,696982703574168036743981425088598631248524,114897624083669702537305006397596885451550379876988428254791840463364424889137,14136394266430598651672978508607062161220857068375116167060278564461114211,1897307679022302572131457478262560991361523137989062235924676727323967016350675812,483834630072118595591333373925589432894911693503416756252774747355434180033159378403704331452079004611479,3451286242650447399474423058915826242341707790318376535109470152979381,115806115203641077373202059029275663030398749412225646102798226724628046443518,8600514238419892049465512038659071]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 482050121097416198800371273207073316199121044492403496126483745474165497153994285150106435842838076271684150399861196421795576862369447967744728389251079844299547813690684806486165987259754742036700793019040879933766583481710139472270823143461500278527985468158940600135324406865442695416123135699192394958795711875107325018405776485724217620780724295486940494696456452992296704285037350916873589024229084813256188694922756743677456843184803286727924868323271973304248226596003537691997970363154111567303349614002923338037701681319442204872070404604451628676774256049474660588556691724532036373018634630586808060876397015446451640106683801932332394562346669004915022369098381784055260046222835884846143136666677244860079647159483414728630667369208829344073494349555402058686118275905446535366976206020793586891281225210529351769517084525905912609864123065318081132842100482124904047037291666987599259968496560791503982357520173273357878078392387423291395201313577931063286962158749818990903875577425552450081909289935518995548208014379905344441235743959512487231611529699962370775393001233926886928955615630247320831077805861613503979057412331782792811251458287022860265642803931294215452991538502548453823795770300026518647412077212114991934780076410507615418322293118260025803994143132550572178216228922033078356373451621425601732345487707164641448785955602129173741289590752460861766614663565700513921972123028690020388834634199805378500998724263861489076831871349423944960475739571192923191998543434094712767147955434064132170226203811273646065409310634446615413080625077049582829572553699268606096374693942839545820721858341038829815769351312047886590746537371957783622915674030958987200435117044862630932512521841361263648462055175168489001301955512197580218265303501484081565944934238007077290226540103433015126645851436921195008096086148527038795305217093035450049131390260359338349137412187182667702920781240289614505744547166964192351765108677794368378158511884982050939169679405572028008261598383114684325192730354532455343127909506009115953276976577347596920193541218928947111127297267220907707646511324687298157632130541931131808637955165392212170333443706706288592633651238425440015735127955258810247711007098632248528808987374417498665395391117235899478055010717036177451125684574016298113210988551972707210393623324165965826190630176966443536376552988916492104694232914427119380643225365709739648464528568975210676007886318066164664245438533121096018186291743521556418913524085796456884692131420735806265946973736657504525737196504300622942025464154403816742390340482258543741257789042663425334108496309185450051862833246614356272241202402712996306779909024000084478730230378077711596061919791402325704485615442611304024840536980921227811045386288354235751345503872707169467180588518)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [113996090490197810467214268340222601614255239852530922535591808647834936439874,9345986353998091078354961584380567431568338054200537901562000234639036349131592962149562269725766,231604940626324243564939450171353005043696082582145203856553956501020983063623,166171350073457306536847184107223807226,210643065209059761447185451973554121700568213080558881512861365730,696982703573979869858010047286813964367338,14442600858517865409245043502249451,1725634069944775442652225364117556085693030615618100286494752884553204,70000234387403705894746494533173285841166086929698567109374067540130412681969529164999704808020669951]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 52609080977784404495191931330452375758242891430801916079406176681277039554734778567085252534791984220778853294192852317015000700987363677464528903845962487577210528635786262010019735999355052294979865154823651107176516565774665166545041973618824765929982868177859277691560883664927396300575888892893550757860032039767391910447850318274612060818430928131219848051598273222371675297863511778574414854575477603484799680421961793667019024697050493802478984314847635536230665624983476207938482569708296565028026876407425278403997454805604055295305099285535456584960651043458799595881398126668887269607194769413193575624327454886681050789465502895828581406543339939820404052390214915160300853646480013262636353392395645559203499219130346735335450455562904352750736132229537097309612948909273412285906428545196312322831554384303231738886888597481360491823565568677365832142928295022193818829297648954633213011759020520374819328074040475657119273757288295287035943512141662969741423897152078669329920612973297994354106448849561649839848105849524298999317923613210544428548191859852449825040384855247853361308559490142908110306394495936998746540652284241401203689789865710111219910865741739084324246844317712042635006900838966888967356383461357623356257129443946440769489240668827979022164886925686772262935174839537855217611074825805445531834581757410136242629788634505686354419080763039031998709074475552205957043559642911111171878898459959318234571076717728482813010966814612421592676130621860103450637198501034334619297956526013984300306447700900088110567562788800203701477061381137672334516401991817342051368318697638226827640036185831201348678347781002592895666054126146503359712131961697315291243395936244404884631176353254347991583381593449318553248459667595389914993598092402060925009730918327627696633034180165712843915331964754182104469776431896180439676597215997706688749121203568097792307833460540791528112003565055375144569386221325490895775209336585789744560853234492975589059604211796079703242898900740191430723343928718923501530811302915865218061547411600355148531882689899824835562583307901613042870913160772322953701131568456446824059635852812811675711047327425766635900936799147350271893165878646208858337572357184303553706224563307664123301334707930458761915796262355837212389274979719864306488735097649471160150142583049075774854210748782607745441106632660951728223421643408712886744858100545864343036490029655211155728376445883158627234864250071770764655771821355077916752514431748184256722143555283517207618319476981831725691566916892954056252976661120581362694234214999848126851699137531396546594417575334986709314832955392130189133850738687401693966759860043228011682618888211837806606887708121886901043273035577588109234378708571660716776267213690596329461558403754740596315368997292)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [210643065110971062615828482645655984361360510158166997761786017633,1725642298873632837409052630062685703244072806504356073954013358487474,1725642294052818704632081803436799426220584998937747092605634852583362,1725642297467562048682436138963468872445555529297428454394069627598789,2925364863079844549551730188556333247985667308091385321216959582468044,896403259177840406961715073019694430374198325230368062414701071586024435245455784868743116799]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1395244914346309980499371459060281236064959581727996990460032371296090220757020079382266429517401379560830959299691944275804920538953653527312006251167031076648521344892460816517828137076902306518493806367963945804481618634253464151314657216632109386676008224548007072946147145037624904579131325621502448431566443069356887056275876353063117760897255508618984613127316388319433357767424591216789554007594102219617254469982335606068719771268844368503873294878861343924383732555437551891436518825080058965939480684946379711302608653041693635833361045409318352036570108567066792499370737472990754905629535750661620470194086663625540535270312603876409673609676806726177615711954500135538756002809202327183724097904624462254753496731028462116601421131902918842861431889400526645417450807581855544752811036930922139194524730197217352960393200241739250335591303423798151181390242009066625710864401021064089758107467827339101550741468141480351160899007347930764629222066013099804661095289196031282354814697931961678831828781860281342220387615791215205334720773136446621334169702431659693593508944324820321832710932244353198414504509766899462347165946716651567434493986865463759667683555428072360688544950909821850566314829443684963000713026189659509556383950523037477065137487160409367601424493271926910737442507637981578849014177015968145555665382331559294272024394470359386948618069578818035649410673250820219641574991591431583958623746119947684986943197555424735725781526540308188332918559531108609060234164258510492526036565942075561183862570204699579728021701480010248261296779523487585448589439720807868875700739611827178718087692354782063677668711774401627566378490984715551641901743637247118796387076086785250056815079405327413769204274806293508414705767175741253189337595139043438874621835241317644156563584267832104415284305232835513942886703639656663480201832254853364490622434370882064836635630178219685690961830867806404605970066398307736335494159777506616710464343433023895702452333671477349200221604959302111902118702438377246852229099144515076342756200441379400571682673328116596069902720576831505641281065216750426334336904785311326174556461919577882034548213687873985554181821241926363548832766722638318620796518301842806933339653344318812564205838490148777621530191075853608508327078416870863996295355203890892297255217468323133430163609775782144108791813873168130602793080334950855581796840929841782990748217919382935942756858702416156595356911243532520921268073560787948243283333036692586834175240003100486212151903055469961573460746707386671611729399164638078164609144077488160675028975680150018855094644743406559187738658276477983219468788327142407691524104127844633944148091490312452424773764836327832375148204383156119926635032159024163057810623405607281)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [25713264784054084568887571763659335324000758231463256561711166,57695081248818348175642025645068658642088983826613619353890846438554945299433761494169753,859723705670351601607408638971977960988625369804943248114067772868489694178080926,205712175991890550363664493429340131295563461759435163382302538214,227301667649531615451675112,38481971512485834832626925244806650603861132448314401659116679923777077325693819885491619504220190329912758008319]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 21535916741396784554769962004194106999883492409398468054705853674703124634290533887821554665401304190588632584410509427013506438412773198116544277801789368333148535043806602260771195768394573847461993099341617616313460444360804121278141008174945005927560165560514990004295735290812217404128677511879116109336587103802554591369526703688148474423146705316795621693261735654171020052323111943983754882898227787015803597908500495036187993034045934129943037408860062644911153075022115426728761484470500750689891404160678668317042826540129605685832300348948960938926959830055858123722539065312578694037888814564804105957324015721666835042812936061612352720991933846295996257224150166183523891384937358039099835455929658966615238557898206238481496286568131570148642539631037392085822775503938268366941208894464910384075078788346725463550420022710868240860953739413380904736693376640620943554961796957545679107994324786841570720645025758077820429129756491462215468043705208788093824726245398237164877302001501428152069913385272802894224143637549858221342886569326075849706975991326290407848441722152006243129260670950222866008453539029582339447238967346651327042011380484333244819956952129748284319130224675206837018918901587084217188103990514879197629197129773465651937769557371385518983476622450875874812252391356921094808848556702417700066250101825618994011018177983891459979070022115186523133998834035110763593372514747909653002815259137052916910566238367524569472196118699890959463799547838858571109225195467087623617596014622669780760482219277039065648388642950530508051200021310644701029715923470964554529492095880540844451125393265005670513433940784625803192492521792460092524764464846117883564759588216571379725508216136364578793481774879737639345526213662743790903800798621320790377586946244411838277791626591046066082024491212459141644013006881833949080960776276766162478084422689279694385279407326368598138709088160806623541022849614209011849910564136710715582003502134112507545115495858048812232790226119898472480495120054060099506933321635210540370002029276983063524755604685782637384637505909290757155172210051093689049202679163288841688075607058742156199615617922738530740840027015892257874928295605965141702912592371599531748090007617776592855201553756962053021817788992157954909734360363026828752001381385125023600559742955963775492553528960522570633063895690011384625637978524179666157837594204394748550702684456604110233108291621702415080959109612674066174002402043747633639199132345704709821053477297496493253601051059887974515827284563165452011809335102256936215996211806626981194936336208462792851263856542383493387761598422619676196492083912035147145463067707324076689962592057416952918266634270949220490421403777649056711693275865336712361359313348)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [2256075910240160216178286200733683645510330938571196890053]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 454 s53 31232 (Replay.Compact.unpack 454 31232 1658742081905381443064351674238124253508649137294147860139866638182431463213938417267554493787450675817230882384239482557170737685197309764766560434287728468456917708467381918665884211256169088650300498376365847138974238526393660296843663340588858804444906067355520079243660596977181633319227789407734297567888478686745792635717129937056871663287284928965413676396661338506080305119646266857110113125684774912545367256463164592605819713712152487732761712686395559071452484234532124588537204351658253726735451316571036530991328243153289623126042759968824757690315015730121541863180814734795901917545807537367398523259768218583157732755138267848128465757986142515735100658577397637179292492608634666705765858845841394087782425009316973466788064794376323299556014549233612477727787331846901953759522016743610964615075019218973008905920738128058592432964155053715541771809379564428936095974863178685858957548032076958656291044149647138743025160864694730455343227825322859195612114351452264063920125272835290231466983679619033841172870405522614851728499595835305215164877232471828138790555025952913822362005642264659671886695694309018444834601482755919761508829205185379479308824120780839554660523607254316739043772308011961150576791956919531858467594866755547363211840725777367031035330911404438300357763962355103183850736328719470441413379496138305329272903299954011950317004003522948458574090239158337678329937727451910552933367772233911009622254760433540091965910046472113152527208927712425511974867041632601952873543055940739532422715998581100125812348050070254147368755556077814224075820625842695472436233054929339518073745406409679896463249574135332259980275890220802136253049682857735123254295321369996198991857486215106317371786497907724007715476933583705779981736734465817206432816103360549697624639108961053792491927608586121407741168845608646747545905495850104793918825280092738268491888314120167726661045428709942795675336961544539313488269240934961994167724337562361055739357262039770363652925182814136589913467405890792437754436419715727362028275615948706867289054493193372976912377018410309677935406518862167769142066106764615194934856011298340571073308748968286688905684468761070273681172590029221369368909505252593042907404455504585273375686958601934552806760032002860552892411583485088058490012711341051319072739542056889587492489867382037227853734833516409129687799250046827328873811944922574322429378131797668493405030000)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 4954480241388648092311916560 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31685
  rw [show get s54 31685 = 4954480241388648092311916560 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 8 = true := by
    have eq : assign z 8 = true ↔ Seen z 7 0 := cell (x:=7) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 40 = true := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (4954480241388648092311916560 : Nat).testBit i → i=4 ∨ i=12 ∨ i=15 ∨ i=17 ∨ i=18 ∨ i=27 ∨ i=28 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=60 ∨ i=78 ∨ i=81 ∨ i=92 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (4954480241388648092311916560 : Nat) < 2^k := lt_of_lt_of_le (show (4954480241388648092311916560 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (4954480241388648092311916560 : Nat).testBit i.val → i.val=4 ∨ i.val=12 ∨ i.val=15 ∨ i.val=17 ∨ i.val=18 ∨ i.val=27 ∨ i.val=28 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=60 ∨ i.val=78 ∨ i.val=81 ∨ i.val=92 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
