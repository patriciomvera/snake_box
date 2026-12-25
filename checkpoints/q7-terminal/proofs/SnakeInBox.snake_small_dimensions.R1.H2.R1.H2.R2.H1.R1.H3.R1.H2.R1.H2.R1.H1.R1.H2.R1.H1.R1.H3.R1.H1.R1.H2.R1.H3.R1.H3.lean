import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,151742536912904,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,464035519238169,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,278079800105610851337310240,406864673280033,406866820894754,512419937161251,406864672362532,512422084644901,512417788629030,107764757401639,138551619981352,107764756484137,244104736247850,244108494344235,244104198328364,389274098044973,420060960624686,389274097127471,525614076891184,420060423622705,384874976874546,525613539889203,420060422705204,525617834987573,525613538971702,406868431835191,420063108370488,406868430917689,543208410681402,420062571368507,402469310664764,420062570451005,3268289863133344099724308058174,55572860991,58794086464,63089053761,58794152002,63089119299,63089512516,282920816622902522117689413,178141555494982,239715280654407,239714206650440,486040249208905,521224621297738,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,521223545458768,178142092431441,208928955142226,208928418009171,459651433074772,490438295785557,525622667874390,459651431239767,490437758652504,525622130741337,455251237245018,525626425970779,490437756817500,525622128906333,490441517404254,486042933760095,552014168559712,486042931925089,244119770468450,512434434576483,525629111111780,543221297156197,512434433658982,525628574109799,508035313406056,525628573192297,543220759236714,525630184984683,521231601340524,521231599505517,525629647851630,525629646016623,516831405510768,31947657329,33021399154,31409672307,31408623732,33021464693,31947067510,31946543223,31945494648,33020809337,33020285050,33019236475,26577834108,26576785533,22281818238,3664450022650534889795930886271,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,279308438048917,266113760596118,279307900129431,560817778692248,547623101763737,547623101239450,547623100190875,560817241297052,560817240772765,560817239724190,543220759761055,543216463745184,279309511921825,274910928015522,274910927491235,279308974526628,279308974002341,560818852565158,556420268658855,556420268134568,556420267085993,560818315169962,560818314645675,560818313597100,552017925607597,552013630640302,398064284766388,398065358508218,19797929666750622442888318721102014,2505885651654878375035205488832,468440545136838,30506893365331175986269552153202890,2416735833167861125340178550988,454574999821002989960433870,468433028944084,3723878398533656513547049144533,3763492480381300689685440237782,36011917996005155180762,28883389355891336869634975299932379,345287726633185,111413072098,102286266595,36750057930947762262247,113023029480,102285611241,468434102685936,111950074097,102285480178,3496097431895766654288593293555,109798592756,111412809973,236619865813851644096680911161841193209,308312981921943310526550266,228510151053491476870238461,295005647095979992025796875,1938453072505124126963317885607733932200207,250568889313218673551303019961871634707,3723878398533872666546276143380,3723878398533872686337485443349,249909873983393047769216939650610630935,2416739461273719718727813075224,101210689828,295011107962811134633742631,16771488995229394045218368164736512012200972588,2828570663971066159,101211738428,3733781915305948501027127824701,91354959443790588062777250682542507287217298018632,28558900489821163078034899139006793,28558900489821163059899554081837386,3763492480381300689685441286475,110875087181,696976719776319439693567222224401157886290,27747505070471363116819264557584726,3477194569871593815,401545901640895055377289032373030078902815901570066703652144255388,295010370093037186571702685,30506011840789485334709264214954399,30506972598331164416485742591906212,3909597323735077285,3723985993964926163634930586023,3050483746679072898637832458664,3909592900726428074,111412285867,3773395996563080669823899799980,696981372966780231897218115857675073884589,162183665868291610893845926274540933570,10705577402895226992347561985749063910454366660,2416716486811801264502432109001,4110115687248704104596461588938,49016833693405166970291935339601763777337782566994903338848746,2228558062140731386156382589420,730412125162184727387428508046316144407629593966514687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 430284767726675130317992413005274455885260159921835108219608477755332150792849916382103815886205835810406379320389000074692739348701491159862217727856078173810329131400240547243761287593959913928607753543465228820582509475970127575174910403531429747737415603640964551259097255184715092904534450147182366044432759075200255866555317152869132444264069976980309953999717134544399586881878498574119996528500023289434507809078989681004822133762645062044847979520471668734226102468875594032326338937076390526347452878823162498199776086487320612604130999776304541395440809926678537161487865838582330929135529883795728245914430091706322961352360740645489474254161618782590331871926917066698743702803898842305112119269933611928794422303631542761181707576456303084457360798210177991103987822680542228893063399922474399613132857534583403141849512077123385605989286787208286832540888473403123081117704430172178812290947488982700236917548063422722246315051050060843207512426153480281063722605207479057264804717888300566587903817508737088834851001324358779320989214822627153955832442852948605617166177161826037599260945660738872573234063502162101811107949145865150956138245730823988997318418834081285611719042700794498042097598343061922709697708918433052472687600898653561694924585483585564788783397929664454415968600564044879817661216886967740865770927466706567842634823548699016306585232904833063428375374894788008268027224743566528073741075531362232927867380231696785207092127747258785502998684098804551744474563056037419970707075958348926189773262637273762915141886259574535823062252063433440885451396329885177522967236544883406807520639252175781289127418989175805304307344838732273812659817445202090239198867074346883408362045075770093837778977584767262428829336115034764637487817876276021752387087959402022950548486300375136576784739182091002019754409759768187512311794422084499024188397406087456914819600699921935845559768255465611869907492385907275314536189549603762136099836791697955756829627117879439593208861156305585366338409974766323160317953093080179332646110658921291471371215636783672348575511095534291501390382532505946363935903607113888156405617894642713994013695990801051644895166605770895742750752533807218379565240774695938003715089425138828772016701042377901334287996946713672027482174706091689754746389466479697746122352610143138192979854534361824971005976013376743652820046957532532925685752286352235103587010375340001819540314902080157299806386293845492201392870037526092458306638488407231477066170439786748157368472005209288293710182615270964848252231645011762656955463132668564416088322121095509271033618073562369688462518801234868542468077006509879393573601223568686687112493215209998179851813378923513863316237205626891336020231069866064116376828660746931978553496279235867827270519672146257530565351754089861419467084612727883387474696335915729651264014219008424435701882754284408189516176708697792541310481099316337285637337909803393768509156252779005360603360180194054667209829881493297121393487038842225783028916351760394091855297904974483703454788758808361622248060411004345966657901857265461666211988931653242287273348357318460423879412862665124837716578475162720406085735360944474099941881933436247865802167817461265234439459818119689989744415793396644823628324267939703194731268441309749973325322999670683016645128017283022077508771967386104099191655951257655929658803440174252443320548508366114852423710347554828847416471631532308286097086208241147372021247211771692492128833303068487496818379999549924002141845524000825938050222746210975591405801880028130526663411542309587148529780262823512693537872740971077395483071814832843981741285387440879445544081639620095133515517186526394192650964732131536700450333834111614978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521907741522755330183680,3763492480381354750475570647553,85080571636512317136627024050283909635,2972668251002507797,2468265072335000179,3855294611787321972,28558900489820572764194748761084533,2466271569364440307728103641719,3098725050708693624,114097164921,2828570663970148986,2416686261009979831326678323844,295012731510465797989470855,2179001770368223919152820294281,49016833681428525044937728969934890941217260437003213256757965,20528215269236653302680787537269457,3603145811899355858,4107722697297138387,92450862637106878052407414097092766466642786456350,567352831906597,39195906857,319167042423459685991584554,24795162540335207420715,29517817253581004346156,29517817271173190390573,29517817271175069602606,30108185121534821667631,30108185147923100734256,3711348765417247538,26861305980577678693171,31584104822205959607092,31584104822205691007797,32173968282603196322614,32174472690159777059639,32174472690159508329272,353014013965727887467352889,353021097515452191935173434,26566410312165588341563,33650104160455031427900,33649960036470056162109,33650104151658132017982,4143711926126646080,4215751927441756994,4215778315720823620,4215778316257694534,369939861064218611104158535,411265941476168,398071264023369,411266478347082,402469310534475,411265403556684,27452034198080779260749,391704363136410020340699982,391706724319651455163306831,33650680691584670012240,31289353326164871091025,33650536567599693697874,33650680691583862575955,48110946184425621394261,48110946202019418051415,4143764709665117017,4143782303461774171,48701314078768254817117,4215848693592888159,191337842971488,200133935993697,472847183614818,481643276637027,468448598135652,481643813507941,472846644646758,481642737668967,32174977212080062010216,226526510551913,52243088967314674127723,508035851195244,516831944217453,516832481088366,4215875087778288496,4486062474086585201,30992789678531565876379095108883314,109264081779,38223563444901229499253,8600633093964356975628342196835191,3763488852275532137509664199544,2069153403604909313644324564816465576989561,295012731618618168333964154,2416739460830457272853517996924,2416732202847744546635873948543,899405343495040,27747505070471363116819277444060034,19797870205724148533510801257304967,101211411336,111411237769,102284432266,104429884299,609134273762189,101557443197612856434627470,19798018802064361204413032713819025,19797781094602356655150384103199637,26947383682535592824704661465517958176412997529740465912771284798968239040,37635699906033354150850,92082574276,1043086765749866488987621852334334912883368553716308708746350887710882402478157673574827856855,20203696715578226576073574854595548,20203696715578226576055978371224543,1137511580746470614783996993217666788812770241674646499,32027385062549857801189,2416692306082340262381890442214,2466271571725911845520245134311,742391689287796144487888040511541158305755002784093172,414717170375155508260464912121853966858469870790716231631839925247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 80815566876206201238500124740137222630684031885743156442315327316537379878448415891599686917152035449241062256847684296944552747628937878382273463402090347801417941921144704278153019432732086269612036075708261782101004486477562990596512648003388813233499515986006813018505860928395062139328975707132077692168732667985439833137424792578080391307068275614968344399142136895651602036611286472104085610955554984312543333770185209005883812850365749335291978653912545586522086332381842162249831718010512920114595045563292324661381899308019131077856135718665913450194442358521348170602078999950726130538320212557814931052547316377244944029319758929823792019746319697786837744277027491809808819640739650104181973173866400271559658878763036653911725276464212984695485519106439604370351586415756928254279591764385915824718290729547586456555192441164005586783286445440416402206568466990909187510607063667534366702242090461830257668029290193743099112751892090445176742490988992574171629269371904743282795485109846871360612400518889525034173602281817856566037385418064526836347069920403619647440607954338469880343215828171060225662524366848429651386564623993743624692032839017003582603634116454379092361306255815989199487765087586990397920868505937539566024490113514989702185130252402612371954112830400435758539651671895504532858695191245059203926495453442628443700462102811973481696363381043336432342421363256122120112687259287429820144382621014932644626078324549423725343445588584845414501024330615110977561515911590066801935479686338134578477035771866965787395350285780227163271783325341924846466591458147805458095714164708705589993317986161751841801169551841048197228542009697292004022658876250105811763190429710685838757115230166785074003810855707914829508322517249871884415515887451852172700954959841730442387367960626952530618209835181628300064989645786521974729115525321688843500943260440142482293884020109166995589377902816426799793085529847595370834295238101584458567795660167792239030812281227805035266823209440305645770665870924618591356409804419708850011345216362556019511459946694905757274216667636377181856217642690063585477929726253217895536901675337905763514111838507865019819701201302139304419713908379977218934963880335028035758735736195714904330599161083624283641015920233906494892469233772448934193929988600355237409722681311025463292788630684312924206278588931653206086399132570577835705161039803662937577179574353976487733619186002169443105235386269785425366109316743232424834890083448628794334586484686592504175024301178059375202090353537108415187746037328353352450756745030225428083449937662845199494786472479597607162519273645416500330285931342058332199987990271650710043470275971351699086449169249431954066842849194719931743400948239441337047634096972974239167161929808990789033084278727896856124138119407723046086720415686757578001363069748054262452767289995036292542226380856691354150680887811723547834747108645714620984013038470185902953817599495283767928989832370000582336294901745881628335087508037100765836315043338008548072510874015320887774433906283728242660866337579289666550871176730442234427060756575605566157058631585093074156650707028314583393262631754671734782)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [301058098604396090381243466,11419370059213399971428561235814539223342290000,20771713129250330392972684065051732,4169522296563682141103287571542,2525698738683375951245570020441,301058098604371898172445786,2535609513438380746304740889691,233964330687431858985564340729951556703,301058541002038669656855765,64283775097551189158428944815660226005085490065765390621873373,3763492480381030438512956445920,459410703171527897864082658,3763492480381300654490598872291,2069121502376488532259658396730630276781284,1125515574950397651098009421534073988658370132133549383,3169357424292756897252252849480,8631972789051608322764595488724853165201670619470664570187,152215024104507052174380854883442562387,11374692338253528000999674354067571808320525661,10385851615283155049269660640613730,393640733709668,249912470448704741061580530212209956198,401545901518262477168129761365563530943477087221750600603726845437,2416744296976998177242364417534,2416750341606096250388237948415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3624629117693649017089801106135375214023990069503036212904338579692203649914911526025665362985773068844415178987289859833324544990619286282337413864463166763095486800636292902685643024506744045237994844351961238616134558460373532515202205100674490033344386129746806476496959486958555304365934545796225266844808378264008898303790455707707111216955897995959434315412914622402032299211355289638469492017435762938060733409587059550095149096296372856685310761317274147294803850066659074396769254545402297042486876209622853180950158000498720292753866044047446465796484658814764907982274156147760565434317181876681169458304391521256566452502383052056538181002188402505213570329838837481085450720793257152543840073509741941289796158768944701301477694921188914091913426192094633260757086888733213033233230899687402100751030053858831878537626369991918585703890371186838166577750853254841943760135523715920131653042440760131143925400413652055555030700554097882162110977398734198308278233567361082243239308798296209832581553943892365086958164114963890962322886205671925038830747817500324453091508147069411372097544150915248979590895035597015669408535926523776690067171521833520517781402554624227870082421468778178119952383862782350286197221421136458178172679750636107165427450448093677703037153376232633056178013821321583616289597185378002407889084234349921903563662056823064080322378321071017056017043793517714679001734722035790607483506261299390099817044896285806071676924112160699690100888673825828409102575467239921721812538977281807355901530221051535215227193331645591006484906864463185826646356965829873620108885398939567018106314330819243792012329515399651887582083396602814977226617791397538095705153753884741140217297410732821272427065663491627305752925350313262522220862128466465592300042147495752064362597208372284293703384421305658111313652789875742565638603465635462065780504683061473408806725893850077904511279030230657489481593242450098009235388334571155370275778086742542014173485093640537164162496650807856652198576326360983385004519473563696384496508728446643505777313937021133176515325375822250872694886056161712526122535697668598548629941909378237695335423243398472554781748918747231189172467868887308465242356077571039361709921363752835996536332267128666722497682668404582232291851075046349880541388836667420734732953624666165110954544006350373053602626133405848382337391740324471728235572747336169042209792091114908655286510071343474099660892261444712031449269570889649606777887130668140143984749283113935299629351244994290568962540579581127749482749034139877189983283541150709071565145215775442448667323370645107181510037506191949799080566426992159870644972729082209052635838949099999215498051270095753292419451289197825104689847909676483344179252486575678633784990484667540827341895084923758328529268876599605480568)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506893365320402961618717065877008,547623098324500,3981650504696469111,275160580959274943604685319674409391737,295005647258146966304593605,251482546378110312668206790,28558900526089675608296515823441607,2535609513437948295185249834696,272039746142385536235869899,113023686348,3496097431305398786334775842509,468448596137678,2416716486811801317281138251473,2416686261453242209024809801426,2386998669362771676685198956244,36750256177291491481301,102821304023,3793203032468739777818262509272,85080165988320243955554520523034367705,696982703574227489305465317472948042208989,2109658994280714175353414522594,1388496958548881500465190639003944322733798,49016833681428525044937715010444766960873667873720265041581849,3763492480381300689674970961690,2069121502376488532262019579972065099388699,9679683183549491135212634941420743557280864034,101553901350693110162790179,13737890662200313272906749523541115590641063716,3723878398533872666537954481957,2047343430893508856516154993875841633621798,4219006047621419924979259283239,4248716608564269051576838264616,3405101791461775145,309522645683396082896181034,297427631472515647007332140,4233764126655846189,4630230433353635630,88066000787961100660617647260485692011685762963254,297428516934245611226208055,295010370129103360006690617,3733781915305984529824146790202,26947383682533985886636455770914705813862923111030564100550688285085210451,20771713134087215127826616226355028,166173703189637101787670385428721014616,309521907705489559727773529,110339331930,20690533973234595540424794495194971,4110115682525797128192438310748,890609250473822,114634299231,309522350427347328759076704,115168024417,101209380706,114632464227,4228957926297193634582754236260,309517775202462680950511461,2535609512109710710468713060199,37783526058004213340009,114095855466,85080409416844732296273599627350251374,3289475547184250853348475615634037942452018607724707764039440600209269,220755286114085995088679372774870874149746717687505937207343340416091013322729,112486946794,3733781919438559667069225146348,1053669614801154580428758130365021326997306188176594938,38874086717949324402372702326717245916510219470967360845283900800596187135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1374749411618037901752551591127031204207896226001571559644611300828621077756302153512680225454309563152030413901509724067572990793913396243538725831609448505251110267404909129140247115338759619698530148325026320968189503673219341999910707124942425087760551178073554107680621265837778914137920503419871747145560917273552926157871252799641814913586456286605725238466696600880776155974677852586634452742602657317363093761290966658603617343727299701548718129301329673142772993285817860252521900133291583338938102763311512311307329331046615261521950665693455815210358806940841983576365361045270338299266358735426665920894612009060676007322592384630376234484747518327802669731790441613692823888204563582849080907660621934843131616981042731413568088075078749675172041000590764077442303020323327932140263049211413390844160353156683956313355308728895790936028688685691305776091163940244973345775157809455733035098755040225802662042936818068320616215916290419087311014385502778409446987671981652790739353541372785358972331905587727936801407430807086940803393467765433256068426152709677103029256081390776147574843985345572490448168632585464183085958786554364403953327086318778242752434462099594180779386775494050985076208699093367053343461221578190593483297839582328188835307121329102070510214332469874000307779655148858496688544862837333256428996472145363059055602252128847840828312573073121501010659935080613000608130946897972686210943617716930756815568449006291789997400945599323025882985501281808189142981856675085201388162070560842960408232629570743977660899973414060438759961912070352762925108610184923546354272650571307383763769089005824694324061013577052711313145867617763910486477970247639992225696478348017565092211744675852435269561278384694900798182312632798792357545150477046837277677167343112020187260819521906885344541363501627980485046905726393742249301604893889343320389991434200002462090230077009532933600245574512788694958894576907451784519930432011026048669175237962456063077625279308416318534514634418477726532579935399186109856469567964591808719451367971020627240430777597933899934657394851230600368513747201443732789596205192661762194062808919263072000894640416631685257898606013263656649738963436641208237292282226009896615397373756613173460548064193309156778669951154352894523385055112719067929437824891772803316759932601924714422664774468798247951131191238057389993982267873321264634093534636468321238565920934055683361900032117202042687427078085920996828295552980699203529181272929555532485514962692083151967068068471255455324231088508068472864649961086211672235375814658678203675364180028999312286947732986920236202960358985278232391816759035631383079457786598492794145962644592882891220314476474685305236294562058477354749995299138804327753500728246873636215265461531865137436038302339064575891931100300441699064104352955270661884825982220864317236810373634039283955350492337917485108199715019751104482242998591466337958354634856762771007192870985837191763454)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3525797111177821447951516571654,3289510102779954598675360869986871646812623245177886069216570920999016,169494257635361510844028435956245076073,170161711675713076072135289223885756546,2069153403604909313643881680776333404280963,33588908374265346747397268000872582,170160981320800461591939052975033718928,28272963871254851835180731763266235541717458504108004142977651321430677721,26612432974071876165585884099516640,101211871463,3535711512562530955135843834088,3289510102780150794022455942805011633005856933588760758888408598255958,20771693319789193640304440762833241,401551526218256170749616063840571694984506384810680479641351297383,3289475547184324449052301417343509260883080271400892954581503589292396,2535592584787088904005767174509,237277583079404843588110059891242178981,113021458854,102284040615,309522350427347328489658798,3783299521305122741461758974383,3356914911586472910606792994261650375984221950619177565589631345957368,2416724951801295813707712207355,111949289980,2505856626365701890250078263807]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 144058063117286487219140486088498959999817102872363290265629676623323166669535636395206782187650443342985815313407365484885199449897350374744610227300872915780664920671709572850450982342261125195618093454993039876332177798556264480995964083747951227244917593821245891952654942073799541770296755565757616509964508805224616125836349291538918807327549171646434131727436030712758012709178012234390511347322839015607008576874472019788519158840356929782457740712858317758943179755864398810075363472642168614091303764678882776097523064260046788284109004173452321400159091959032310053653270233417275523483126124439796800623134007907860986505357504173839622070228261874634132130816790507515397962691221736302873931948035080314865112178524035552502953599674841205142620086402429145911196924309723848041062914730709235761700907800535556268048180887709867645963830849504593093306275427228078732700446958938914653832585740181084713556519976310330095037074447990663026512438969670124596710720816360214454215172117787008007823409704785600250184144287233387479005074841990276006969313477820204240406468982510722167156876233378086507483325246199653761973149841271463496178595409708391868805977993167789665865679215999982971270481923003747556543379428908779707991928645561957039709120109308914738592478357121156228980225457427939131312466169918105891527772836757138878506996334059096967925431374915379547786295468195319044618055041279746645136323420172706317097426772298763926711982362962227882511948594607350092136253923950628221820322423454749061538285457764496757300225016896133335695738282328700046050030875299338560545858080151341101928023752503707389765250413847113117014755212009121777583242415781241386365297359662050192864047858659029770187287632909831465439613545809487746925202423800314594242285070994754500432621801636055720451911728901537614518736086355624139542113660630876691109790566359313587773079974736497506810900243602672043466688814567652845462185661861616094187125792325168980459249992306316424399124583347827802719862716745074793684832581355740435029051741304676419786049643566880625656286997673949821053011779102189749172912449494037060351585376594557910905274310282996364728603205304738026125106913621753181280880257745963615150576706830595763961714778815483297401284312090662905837059310294743683100666586461907779673095110835927126767029545561008158215412478198214179872524674180696816061811054130932598622883577752980639947717142960984827097113924363726552055018218661903609626823021210869850864305015443119838548385076717271073514084792109670930681751216120061629490055783522739060916897057571352585893149619885564269520756019446447112579395163605773194350938325216540218978420858798869743395762536721965357383494489037722639135767303269194513747121088491713107037760174218447692145073298285931917780815370124848367674800785525243640812456)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696978713942792046971073328147257774086740,275167477691614204853775309866681637468,167502200840368185860295686196086315879,2900663432448318313,233964330687431858985564340726730333117,49016833648493585156775398148221117658407487820874122122566652,2466237717227611498727737072639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 35028415737282781356817738315818595803542920420104105614363753672498635360027147501849394354892235823338388821686338457533355715813066690589879687579935495397665767795587064112299435474825024162864808507754061779229555526414655290138706273669930710118889111101320731808664947479726942242588520330920292076153082582416578468769564098399016962371768959544794863753948225886297629454315989082708952863547706943750784718986511702422735529602950293530362002256053560024928513861254765887567102630821869282699510730508869310816235772925112510637416960085155277359194017296323878416261836915131412305150902143243158362547252393609441114496006615801927777027106536156430855075212546653416738195210671661706956398070410266267187315944278445780226394592935475496441313498562521926757376933635998041581959397224200759724939722054739401758296343477062899346130853936512491036977599139851110991270891263608277361284292368623732357946845250648161048978354593839029397921547868055772352550417529066823207283136388561581946728930913110134253140812658327532989209958652929176671864757211223563790678367195504440849167483448357696351701343510392996926007942469927145980526679231231050944944530344155792597519154615217179323735005737490684386008891816413643991202566218665841993996609627089865733016384048857841819662042125921271487454351112767052816438682901263283762362758577147275486900408738220091280537581947212779695542275553811155056228509777973408723974695206031863976199569911040322494133109516112045272428753036283241065444377545659111366054192191560486556328758466343939108881975760169519597766535599303284476185463014095913932408291567423581018299124019883183967018250180589917483464719860896067064421907337847773610600566684549574329617652150835311337013313402562276591559558124028026666884566399087749577991725982584388450422165746397960326366145759395960816609126685114760018666076851955736130417356545800960182309556742061932420047336484432323721574948406410778086426472362734513979679204616031694617049701549111853878931239815694609503454590570030906186267523968487432506879789880532000548309630482529167985818274627241378163673699176621589052348250620194606006265609461600300757976379601733460701348699920917110379902853628208750285010631905452582640880424190299233680006966820315160039974038174392417348846634844043712360375005200114561509484435124530890782244524967469276062983658320081872588566360163827827279450587966184472729592845004807401918220434543104081331198105894633080262787719822492293750098592185629314077739684795328159185232849750281791172858297286268038691146003763771028523620699794008596503684047016051462902129482196032410143580891420882912399668074363612097226268131420781690333745632482797930715747284330776086193586170391442946796759120199163542)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20203716526246518405137327590251528,298635670749404501880970250,20771653708129330552812377542401098,1916613864160979947011366254238125171448922,1916571988692434345138632715137577458310237,302259202013680962824379486,308312096280054001072413906,2139414292858685480646556490969,1911588588438081488895001271515,220753850550859029098865796480372115292479947080315028385090139650294496697568,2139403405146746744934171712887,206901766672406732085883426528577343895910874797025688167183608110550453681306615002045892,3783375683779422487672324595144,36750112053307322605002,2179001774795568617424694123979,308312834257920928134241741,30506001942105612290022095569296846,3763488853161065929439659826641,15543196623104787607999690545778762506385764071586807085127978820515506214420857036248,110876401113,82955902426,92084542940,113022508509,91545837022,309522645737434884141358559,3909566521305734624,4159589762029295949455062080993,9679155041386680342756943057076984121366289893,3909566521306521062,94768897511,3333000191993847273,4558164037853519338,2535607095586705378292838964715,3397047716182198003410454322668,86177914349,115169992174,631622565933907760608991022519300987166193,144237546115305531459219388994568199674,111948766715,101211348476,553799880125746730470049780969932412202603331487145471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21246616897584132877669859223418272299564251173361275211652064157998113092004362910037494479516117585581147767341927066240638761233329562999691702111465479494630740518720851152448483796267084642952768795129268898167301300497732936494169747695249368929784525579270024475862261892318452830292383752456950598598385161464203066131920949543768685070519916108583187002151448496423620145158554286673494352965663901557356668624052383254151794366374876543587111775401329620850426300454950860256363710537172748620950771663434510630690238865505597094991886943972478104525893168611801286236678033510623230916729265177542736093520180670003785145617371069454480187621558784502799789876406842313213781085570063825010985905622206556441517172240995018370063206093001818352817162097664873792748899129594550621434856816706240442460217679215938331348359177729506140815481814228965109257139364015222555352147783563142777048249645703956025961990856808455051537249540473503457631297764475481785680846441518848107785266635558105221027119222278291701059659299595396302640998308143080638357807619528428218876690982436336931090226188824101479433534219369516194840932289248817073916732979093342935529061480500689453334475414729603103241134349855900952585254890787252708506031647025040983276906553451944924076484384675241618094471961184859003452009642386688801452799916248891734639193671969951469892263332963634900082562036561540004382929703827267578319787723506627957448208295567437266812754460262603949361436588701577277656681952048523159270529238176231108910760837242193160563314871893706235027799822808903286261496901835934086286483328371492531207700471829933007855682746138062753304889754778711069357837708286327908717396342565750282516916672455911995429896178239655750297079265447479725850547555379339209813954641141516483254097010090419729157156431963165322007333229527127356954348236912535224030099341211080422126388081682298689794817657336496910181311884806077461669794177358395720666151078679997169894064006415880930697811335854133351904256357374572874441894202756586371549607053199972453675005280746205904992831118858221139876099805503629189539384517779530164238880730634507888113156939363724360175769175087588106410580529695251680246037600392369924078791723174034741235757588274806199018198511502151528028045606012035463221242582339306350592765947215729203053562065889943441691524802422950690467453192105903694539525638646152697074915132127431484874803516587900273111640219551064942193563373046506105498259535348948930402950993172740071360996627732630170500334849035356249806719151906154266181234368985997738838931606216957053856201978524775605947732844497927860758149530243672417147953559586707505713678733100131117330058801462714969170053642164971193909354769569601008800207197076788359867465184919615923131575601443123184183417835250291006674602110459208783306323849299153544325242258902450860712098952806520514532837874815065098845668642813)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [17607122367230811089945901224566284,309521021829358088429116941,2416720114327129981298092449299,111946931732,2149306924869202491183758712354,3060299007143878265344639770147,279293744178296237845061157,2505885650621626557101383458343,2505882025614262411804075499048,70525706110027859044624058141121831176152333819438,111947718191,116243078704,543216461880881,268413411801764561581710898,268413411711560621195206195,2505885650621626557118026489396,413470488450011326327758391,3783299521305050677269577539128,43118491342313097042685969073485379442566333079100,102283255358,696981374102783336583550101968687838142016,3367343204000553657863777164866,10883988814982949991525647032566044846329044552,121359073503398493230532692889226224978770479407621603836639286431052704123209183063055960,4053725690921360985,101210299994,4053699314453061211,220753519374912019639395220309278029173346139048366115812664287913837299637872,3377255187533966189574521364082,10036538682142428356381533619134124454213983866,2139419128709628192471013138045,3733769825604958437173826887294,3367337156567550485514051788416,2505885649293406934004113481345,2416720115655457686389712920197,642530211840993306454961979872010243284616,730408836248021483981237376480732336155533114813849227,4053699299420675724,2828601454055202445,2079929089491877701313812340367,2047364698541441415170121905175157940035217,3060334070716022501935069929109,112544993242351917377126909123236975873576147754646,393664624467607,3367337155829644656380692012696,833110269172743580856920751196601244327587,500952141814851964633178850178332608568996,372358007887384040822152870,61149356139072222536005628371969384106,411048357058066173695499948,2047372673909416101696358834950747172675247,3477168178373074608,3477168178370846385,4630195248981483186,516220180421524912612187828,2525703573944166763373861183157,27585225974511820179247453560250038,8609094984131907308454216425767499300405386941,115170385598,44214617548532536998367958494418294905372731023049,3981650504697388747,220752525415588420495129130620363932778962901349274159474829729848583342300901,3723869932510838033847187840743,1808401971234752419824324292447450057060474398199084124692319692090755295140421374,116241899266,4053699299419365123,994180991202739950946309306759931839316454707499212101480037341923773435224496751092624138012,110873255709,43391863923613286478331758984612476176943240252353064020352815,4536728620549038698821704032629583527853874580308730978097,3733781915305984538622387298098,49016907292107263247181282805166766549988294888754733332275006,18554916981897254793004451798469615983517802303,10036511488801932605963576259385095294663401287,2386991418316611182935186612041,4149686241715012907255869087562,3367337155239348846021986361163,33588541916203553834712629387075407,9655298583894582734454872869576530,30505942512520507894589773817061203,658861771611115520670695318147372310732633,85078462236202976420017857306657693530,30505942512520507606339600282034019,4053730104537194344,18256308063624138000538945099702123,673538885160910845211538819951181937834243034187964281,137392037848919196424077064078554914937879530315645,6106150742760051676470359891590722543124451744311033339775,2525703575124884535462131933056,36601799413621196595074,261159709220025824889741187,295009779743183624014012292,102285090693,309521021829358072054554504,61149356139072222536005628371969384332,116241768333,3377206820907361338047855206287,37340551996459176796049,4269795122701574035,308309292032646041167404949,393664624664470,253896560878414829542285208,259941189976454990066982810,20771713123204816301605542233120667,1393962083753946938481796895512651570552732,162183341597361016073694783592749637534,85075865770822368599975559560033869727,696978714916476474264982386933970236350371,4110115690790947402684741459877,327668424646567,85080409288095339661941498308821917610,10385792148216774822712206363860911,15255065550300759433314986623613685945437200309,111409930168,91545706425,80425352865410923026498103261363052476,101028792468096786228734916771013337027,309522350427347328490184644,1225160094902656701037130306925262658478026,295005647150023187557359563,142234860317601584149933623704369635279,2535602258555117275268959969232,3763492480381246631094869958609,3763488851832684163550658043858,30505982130228542017157719531495381,3783299521305176830838654836694,18256308055154573659469040882065369,2535602259293131199588933607386,2228535087975149991943422386141,455773889440793453876879326,309522350427347330101256159,658851136975565636971691910924628455464940,116242685933,2466271568036058414288235175919,113020542960,1328590645971712828564588081334070058983423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 181505028340440733911377990699184784473558448606422566844668273013302893603386240407201945464129322341405835172387669356435587254278639984933386539951413252544369732721127925478338127123208031125453990816160624558423924039586835576378321890294874609900693200382584219388700826583144628980953799062369432959172454822119307941412713939965588304969490541083549317445441158636373454673648427275433546025336635500106330702266217389285837361405697614519844844493886855025373151365275531670573898975702662885488832981445921262905879739803083787211371987611678992731596562803043314023457921624368632988857026647421433259391884817095100591667589377486564251885767438693234710905232168213942224948474236608330104694616735008867214308259671441098058065896552096979862965389462574840576433114766910984344723861838320608034694545169306726958187711453686952628187977742788016070385896483518763727891417169757398393738874517988797021764262542056274597499179424902014479954263874155548497038727696508012303022387641893931308872788971738451152853912019729493781891611343977787001380044801774523866853990733357206398301892248515747553904945619098092941526494553798211273122662430137095959768756835232217841648493395010794376673043836906664046360181310224632491213024094856637717422451315582262117066813100275899264241781523578299126531991150244021179413892007551716166739951080113947041130857082022280186931623874224994482653103150248971090989369241387438244644554860883022482796431730820629396982960354248868554835146193103829544480940874980073631085656646680029268109890043892222433329045929370282124638698919839613491187426974883753105871192285245832137597706890538295726815388894550056874492199867736807879923176264822583399266285723225348931494989008512439418433690723906428350744741743037529908082861822724630356514760806763233254484480689670048469866283735445832306950768755761492810161182965929407578382777006889361076180173307402531832710934450111382523132596227263545355649847824566021133311811478947129493609694920501725291651460894985584491142170649599988904677832996202696261585660365714238699083673046394030074339239231877085038536621401556245409084033973174838290734808284603430957452478434060507067860637807111997614225273892686427337543811024714385876625463749282076391695244287306803736949902012759864682005024830593777021442115756860178333540915054787709624858865148058456350274242285612046049358239257315200763357542996388470518545428690085966160464889296405971257705488576640408568998001478556411658884011859050854765563276656311708059381403465687621617824028753984768494743135999883365082899092460554054840848964248452620645563414853027440093714943075684775950020686518788999780130586706046686798118696820041115579857428686628177989496790236142891859077954098070918469354698798361084459978135197581321370807707874825807917226583494688570415880429959157509740947856208395061629589957631572995747169274632391460718783240371578183643552281934387260432999426702083307108455366797776493057978535198260402736900208187951698754772260135349974340690898526279456414992592207712197709430392504325434054407768992757410747067461079310654537742322304186174943705587902826467644503787851136)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [162181475338343851142867970945365090304,742384381378294090350869917100147435092179379441770508,20528274693979708235415436524560398,3763492480381246611295070232601,4486009690011607066,4569195799831792525170043501806905856307377981791991033488573871249868462903670634142896495067592708837482539,64474616915991932551652431732943757370,90987086018795620181605857407982350670889958907970,528176061775805911466235863845846427246664,1361294976366693219140592489274208818339924,1225159429233894267728608712877960985714784,2228553230422868340097043964014,696978715159706898119611463301403809292406,61149356139072222536005628371969384567,90989360912665019566482039504726071855168882778258,165506411576917374084186690055894605974,2505891698054791874441326796951,115168157848,123848300383940698036533346740365541544087202339751847729992652252841569162578180805370057,2535602259293131225977212674250,2466273990020489103136084238539,1372170044585303708402339811307051012202701,220753519280542333276116780509248661110044164824024497995730020438222299603178,308313423688925805147922669,11106822023783548927353772214520023309521133808,1399406599839621940894335695917926161719538,90989360907224489785402387625394350658097997455611,3733733552221550857218802983164,696978715159736631650144885105955707691261,500954135007768895220402264462291083075841,49016907292103973217953560206079672590577151345599246720704774,26947329742895600547195112170668024634056773364023013115300056904833310991,696978713618332922894503631139159767916826,93547211888898570501185469750921691437586031190309,295010370147111160102134054,2228535087975149991943422386473,90987086018795620181605857407982422728483996836144,4477393138238046546233576549408320108355498127931470478098742081356212719644041644057380334002091449576202565,2505891698350282099383929151814,100364584167914002897106703180253241676,1026787492360400668346100658200340074162018058727619998563722169521358558359713017324408021332,35569466286038946718038,2188929472002876404135522214232,4569195799831792492563542465563000555985959379391298639926697591356942887815180415915117425960422599154868585,2822658041669001642297349120377,15057351516256981674198412300496996164117828593609001381103811726514457397507916177813,28558900526089675608296515823444374,28558890615315806407566541582213527,18256347678913287934654244387070362,2967258608582856773830092952706027099816752903475484303778,8609094984132312709043770950057287218194948520,5397411963268962988569475304941016887807320492,4159633288820155353187686031789,1808399259124939342505548161402590390944329753654930337387024569092543303991566813,696978715159825771800767841024046118478302,9858089164411217491131970223551321512183079394,14814451194913881042096788852419222261554850597938548807876907218923388993445235925503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 750657852200969138138842087884982766943918562586082024215922335641528854005185676756593152442090730122663629034774396013850502620844996961137317629521616695637796363171901625623641372427983940832216010159119026693114114406034857919710226109571378373690752352971709273119000835766546953411823985498058978529243516092284798794464754773662676940505446825628117264359101215635467715393046164382121803796284936935831662000021327324649232612971069759303741933151774657526270930707885583527121913282334701180037098715705402354718147312110032118147309525210600966582129594387058732783426905056342624934310071789662626636479701709224099563310707569079579757496572250994821011566394624079183797385483117141788408147606770918806671582075359090400888918029353319566897122681100745598199818425825038756337673190569699261803553985706567485095228419157696545972967611948086847026467377297089148327814749452781985754114189071759633396963966440546074247323573620442365415350944533807451301688293563774431132463845478912012769465099973340209359781519047505322881761025107915369370400997069279220009457978405438380686821850263447369619915679846400274445735372536963219979316080584655300072540313953282808719745927029798946346451639913637651730892207828601637772977520427882689175063122409320476952981923171692100551784358075142738044624041453037218864447595946217917235964071272375825879277927926946298713976929546799072997578255892923778784052671979516781998926522067692182242942136242479916680866381741676093011867039430308482014924953607812668042136958993862282183194408893891972081310698979454455647558862555241562714690503057564821658977919825892033425426036851483372492750035469522535866630513710877446869958559176848048125998110387435670624292239900617936754597100797593120031807353458352329229104772220080330304788131887500659830220815444705067889974122398946476223227273039141937686325246625670751243538969114779185071661429027326909750426974245049873555856522910759709002605393733424858617385552847418975733628605637250095511124106263702737302765621892206795128061474317317255492760440208856445433818836065676099448954775291718433649651991675623767821063231760724811146100292248237085150510453963594101437975172570317398705135129027911089098073512984883742745405548873981795707197372903267842547780373889897136599150925315589563709744260453702791758477083545447707313454051803043454347267286312777021904520724904324386435694652171140416946251119338579984072109974954483750609648464846860082599274666992831838781027658056549314641460095979438503968633260875706833347668178128551942638710189964247215212671582017948465361705111006043569797959489672833127090497537181375649743299115825030042948893593987297634285480049117264959240797900488386915772808839928871131151671581676946900639251036624717209046306088006500672659719611383229900421588644302206413900591872623457977486583557203183208314640060441102803892747591542424716116774053)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1148890979368570627246405889747279896257039,393664624665104,80426164181598483535150519161618833961,253897151210256208181928490,49016907283108430640013050091151814135807737442687262833386075,409779651680263423158140519136412469764617534879992517784408564318,649588160722421415963767033763022589027138886781510267,2149306924870697767626322092668,5983416377898944643267294895818673036835784963611705910026,2505862676308218940559023153932,25962752096817538851017276966019869,4630248034129552158,3855518929074496289,18824215531317459691448955432084297,1176158104351267937225403544191090550907724,101209514829,66718657315411004842213743577812847878710905730920971078924280411113228327424014566200082395744838510,5397308517429418825196500614753909703564469109,11106778446367742500895771396593903706864755575,3289468964563615997274281027746222086582255290815756837214204889179004,3289468964563419825873525085635114745249243752075065834480948023534463,50021464258107945132434652188243437518644031345817591366591370,833110269172664347858703208400491001553809,140245480879952466342168472090707633042,658847813905863394908552928707944816976787,4125695326173930388,3367302095947641991225313731477,2416730996874286876257057121174,5983536130425367766835511132771233948543855438259376759708,4268572012277268817378808963998,5517630547238583139031002970725250388807165928548095108015,13660991540153970591773576835776345086075627026172581554659060163690032534479819908071,9220516915199102320636307003103454759391935595938707186676,1125520324340097137647923368559517553601906738110145532,18256308063624432968159386298983422,3723878398533872664338930377727]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4220071508211391933712525528293350928330232118632634089705108004284356098280664866025885134467553727811882374491028389954146352755448049169255309170121283908495824943183094277994827437479606194029706158716198215921667174401658026875131417087580973940226111645594065955224593717177854273536263140270116650583958828819142627239866942142783554012463154291880954721454581877272090390562106648215585505383218758751631341052269637363222394569914472308432977169681191150794492446774870157920196064791383604593202776784402380514161624029721046593127728462527386174752280327224475186511901672332644432271388536979048302282148978810729877494492015370880405224068397208668580406823021790629696795519625754790995252754691253764672474613953213721325141962631465043722377384456619236075913823134440518720966207351835826983301226715687563085627229299387397940321765429984293874961909926099432680012093527839205153495729613376532766933900132269810110383105894448712869976992168162575146253032337355466117648364182825590457587688100609269070749166457655991248115479940684004529610031539806410850449635626090697880116604762953800833208312094629822202869297374399109489924162499586253322647966298981789504553106965141463244349895345046659715900262778231191642243218625240691748190893649326023547915578965127476230158292490285377546686482724681108522364755624735102349959176447256987481183404856283577928002750783232445547313423920151425869873098081897349217058271061858068085199486770648584636692898208928237116211041591762220301358103361540256752939290150276764438832356392386834266197137055354884218769077415938797570088811763968227826827506900083532816160067406184375372086614515554702920680164213862091987840214404301405729701579235852686058999112693336903766112980994005174204623407075368027158263805360248473006205651004402373964479991383813860287294141086460065507475125551063713968327522125586204602032622520645198145315965644791738835373875635613722517045923795775249364547018873569067317866907184353557979957387023470059685170024894992316865284471231966641521171243645526396169477011661101864156139221789547790900481222474111173569675527858614384945338642383114709532364492029696142136399020782951244768179377745559029477946288855633225581237712880233564583152444074847167845257470473796876030369848883800997259940044384020110144165819015775423454063255217066098907580136972176803604567761121246142286903538860646966780905367491729984297242188648002946189964926972328929758269960878182620734631775227388333445652593111146874845401825684702983910663943775058976021567666286934377318863883480787078983064867033574935745501284350342615924159382230078657948941864124659911170926044162021972819682755738608610785882631647370616688120954695908922118175837984307194351080671586374817094789084362724065391071823535474663395697327403183964591048219941713287293221666706212262243246969130368676531760)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [22717170371062338806881139238249472,2139420337929748923379275768841,3260977809439728652,78433863750121253229365445259921335309,658865094681134689895133317838673648690192,455778612383807453159629841,309521760131561166825890902,20528264790463526527589667650872408,115708175449,261158970269176840963728474,170161387157154585189711884206973068384,696959437215928667055878524734971201332326,2060181287704392399250813887595,22717170371062338806881139238249620,220752525253787594641852031516904433149345638097811581586607894654021336868086,3763492480381354750471275685114,2535573240645719407059767665915,11106822023783548927353772214520023309521134847,696982703573930343793219520547930279126273,409780054101377398873062101692498722941035788912999527200149873927,696959437215928667055878524734971201332488,229723652836803212342011145,696981374102783336584288512231770889921829,121360530675540761183503365816717990225756027985557045144812305068245152822496640962798965,2416730996874286759706408625526,555523414717410855222966482492550427564223873370475353573714390374462483294338608611047535609733454276020,259941189976454990066984374,121360530675540762177664951551466620256517311252837794656924070244891227268804900890748371,300474120224347055703637529112290705726256297710987345252310928258298927098504504331913971284308194766053173033838079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 759958398352941700377596709657163666246226934855821553459813277270996916987349834902287751843099702920636578353052273706361663377403917985084371955576779782368338472655252295221433160125998003399600734714187200038975704744802448807527174005813646419990011096959931042863915985046765322625537060230375546853800180692405472924125037347736003685706377433057286964139337861628470302679134245434365117158295583947252109860051608901899428994304739833470888795462506734673414599956335626197601619570335925441102700614439814536769224771863913446617617478760933278847275736717548220311293003995521068339322455428228250376088316368610410480546996281562708115858142517739431238907683688399746225932846755884916967129357715039796714738987272581646972207648886706958516712459980062754671885344300907860062479216299266034233096745807556293990718834789703313069859104396452720059077789031782961421375684376926982659057044120309691780002581651539074968613816590163729912309319096068010845372574458514324800973005525044019008999156404908841394752586543617326272756447327461940296571020962540615845366474403744055445221408666874398918286280434858316804233921022724099383919492719947720188244826322640463626958425741479727638392130279301688140195438871210811096569364316970004139205866538766786726571628201891145246843842154686764862665082768371171999767734675027762439750687434495396650630171694185706721407597381226679811185598385894390267634058226201619051935490403096455536828457721675606879422770195924078222771506691156521910221724920221565009435603548044457421787643971017042646093400529745479729282556661358558501550210788757271169198386768982128063603207646659261135640083630715944071492131517214492976411834345199311894666358841942254937982057282903054496020913438667664793926548436755143226525976696036725590299918423834945157954199341080997090289900904033563936575667886379742000785873158688863381424894078869432032112738898687111825315427417113130706478177400159691922508370515972164282525402566988703998728465285596658174529215692999071761476227346760210849544281266967075217189188824277550325057975421640084888138185096299125210937090318950344219737830382388816583255602783883283453589725847450307121080537425713324750061885962790513252255990712772608591941234925467561783350477742627580161067189271822596064504016162908896073713274042471243753955506263952780366501661079016552243768613040885881459830216321226992288964535198872494873629933298936065875557053901495897554029762361348481604296366149976007700163045711300253423882044435618387753295789515005840253908708740064021994223172947495151512629661507930152172616318041595198674316814087969324025965460837666809195235851991429957123331848742713561814231842434260318511250658701769682718583070926042555801708051498564102936224072749235702161994806476512331588376854010277622784044594007645144526552926377941822926940380568176536238290821756030873034045047056333805276103906)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [121360530675528094656451110709377815697735864836529410608659130202302340821603089708787386,14814510494035385635875542665923573251467713995973406268118737190442971542084544767782,25070296340731645169339422460749613,3397363053485408118209711570272750354966244080514613035801853100173111,401546503163641106386229055592048359126616436576368353044452747070,409779651680272411760548000911523455012023867008618020477848037195,4630261234711537485,3405119383649789774,3289468964563812072891872654970840362867214533853483473727990170003285,121359984188727273288761397568838832231850174035445273230006068494618527313764042305480663,37430851992225598915619148749162657867548233789832101441697657569358407741366822833231096870267851454548722100197,123848300317231787666967334049917847480701658870106697360942073538416459401040273888389110,1355828523800297071007656704197596559190015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3052878565855257400034496284785681567007133364059924120996793829797213420604661369742656971120755993150607464896937782233907443132054003362109994931628823536622916462647084717700007044478111958169710687182742764186614523734461990597727109740455090491498271056859695598400373756079154003813918140767007591555831968766737125815353148657748946844548334922549138750740364859696848809309093592578870649664005067421465865973070494065018913266161432373116238323812583924391690957681018697676967952682041513669343148316965748586612901371072606417447100744343518315504666501730742543825524084122621207239504134944903866442195656329265442462011656749574564860259613144169993377869081577660191614558364721923179568573994976372050597977087697860400172018194775186210044966592415048742513164446850744340837119072721955712538277539264745411105373113431585635385975301562809953841894897242612268682119107709566270664999236147540543170275139013332530856169737499589639462402789746171946389796375006719027550453089959545420438397484794461689467698594064766048098015353879683476684534059529536809759211291548085828650152943810355531735421509948498871173365460582612728888132929359150695443363009573258509973287797631750195884635198809527274676375876442799222062437392876997395678056324755448366472132553293153333951189329455849923984153600097519689259726634871277821706103709049843075781232686719506494445147584220160700054996348511302788180452163852480037131012407578324355798124924330065225588355275870018920795114320581440999611276177669747923605079054087383178958361933994946408376204806175115650279103473019886727202076364961322199290851709034621260710693513257706081313625548613596285518767378211358336732990179206082459934365440299687447923867109989012077839586700091818484171581422799417672744972953552014452851535136610173281802816921449944411700942796902611817907496042527948911367971490280354697132989902302169883242043602569317374360107635397360862183704753608187363935085775760520372306505577227827882870087812067240998480986292824617139676214825249061698293991367795618171446474480775173860789846855347088955645726397436585624704176723038236966343637238650805810701856771454078148567656496373982087121134016688592827798267439992622680693449431829776339251933791751527076631747396626308777818400511889137188528611915414673480588176024579020874384697465939784559094053855201278287398157967939054748867523528985207796634088019549774949849454115658446829536575323025729231409243746113791842179014092634206777096904041295112818443358730002156919706808518270377087460458584804733988943063076407568383510793674056182656584598210568292954645068050559832013539612015218353925266147109894261965237227258786036965392245429775132605450547493662272497520477309342472042270236173605341466962337223954266341101133291973810736293)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [401546503850031460203894224997574186259651858778315063974923774318,22717170371062338806881139238250863,26947127516960091715475580672278248935841890067941090857975592195878726042,696978712888096815043700384670390925535643,1181593977776820612709610556425394759018915,85080409377229438570808282338099341733,649588160722421415963767003956955030652857908810361254,5517633535277922311506012415559409894490414498469842135507,1393966071031929546616231770352971366574551,330785187276498868298474933450482178052238149692127398862709729771,5983440338124660530931857787850466341783570016913683261934,3387150241382492785279350122991,49820597005568727013543124551894252800189311244401983911242239]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8115159881206837368820765967878374630470959619206453550378972160918667712433587977845040423184830127139873688347831999245205686496695092105277090096459562704209007015681553331541129522750828173759187665482759673020100553251377823101098718316463946054508231847767414812454727696140149713738245002059115880813508176543336185490801817046392706871224905892884385124906337045476524245582375198907999128066284855801417972275685379454116422317597928558233419349503393405513215718325543025668149136602094728519164079021389458047017649834604919496941424596207232592621894393307539759829273190853771312591614008937193193173304285852408348700957927981154879277390390003459216059163575491964615708698037524904814127069183780441504397118978702485878306030312517110957609883228889686986196476653587257475533037227691436033560742617869497638362799371871929607278247617897357360752956731217906344611194048702318267897079919687597916122719436687747310701645692790656268433526483122719061972035149281598248856817164461678950630371903673107689631969219458495955248674968546584618579246358891538187054619339812820322608881415711518508005270518588651021813139044068898222203126416917092725276455451299285383551096871393837598816188017308895901298267446709842701193834255072088081824668340282963207785808356732314092218845350909630568600361054453793755447793655294208641684537710004872463841661319717025681940550288495022778453616617469449755244067976745795891672296943538352950859747713396878206957423358210873872339734846142455146991923547993985664028649572159473850799694746310379368333461782330642026747174660405893824271691822994926681493914826612228137531217650153430831899534309840840098812638328737264038153624568975058711724730297248495593071234407188549818253529227302930529854168611274927458892486173127993659678350094798921968377704904564839505372847694203121654247158752808974187382310232095810611616893924326667606555419633557779418901854560895015422566240747606966231249283544099408879859229010254242797160825062265198492341495194092447701825719805054739634051458430858310394866482832413918578669832426233236104860925179561512425374088177270118277470950631934637136693739776306444177983776298951751217869478840812795482500433446612304668736204402139197945673958727261039529570118659151331386723338001052153292231066043493800329391581268110417044636752420395014182084746235391722396093729603844654059348683869033897926806669369023387431764922665153574114446472443558184159384070714788676704878417149680305897471701742163163050317503971073107975926021531127304267882609757139774963855895104222255144317259351245158444392033173955499180467425266945457258063768831376520569110301416560415461743850656712558201528227018037137947798260508209320011356607051986483240708237338587848662319441255868405290215043081040218325164)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4486062470865824260,551988664084998,1393966072005841792354512108599409581009691,3405132584231775077,49016146812092384046141320903857112973135274199817092786727870,34399838300349620723728113476447170,4630248025539619780,3367340786149004507199608335301,2047364698541441415170712255066095569480646,205376111140952779020607747143664020428,35274390528624593087437,4323721752277724113,85080409565408419409273415886410099666,3723878398533872664343494798291,137391190420599654524171460926016194129685206805464,3723869935315049426208776006618,85080409565408419114035370538346458075,3773395996563116707419159276508,19960169131705718057456368527977440,298640689741153570307320801,2416730996873115801805811002341,464033369697254,3405119387944758247,295010370147080373776559080,3367343204000643734258934492138,3783299521305050677263940037611,461828554846755164491033580,3060342538067312797524101573613,464033369762799,261150115777978264850508785,227301668694507496554769394,3773395991840173693419876527091,2505885649293406934004113484788,253902021276796855387794421,25962742186043669650287302724791286,2505885651211994240328923130876,295009779797226819544525821,2828601454055205886,20771713126831150588119526327987199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 69625339594748858142829236297372751361827568688512779065647860284158943331301693742459470976091346250019106942415582988319297887713838950600692449568319852794574413370522552647605054214189578153841205504046802847190055639387595818827961055754800892318793075784592263952046324900009240194956135781183066107226264604481097608152785389180601106501012347803037716113055253503948686206595855925087636600332521007321940326639754516426834546660881075779935705453301161392520527745802773322829344323952494875898768902886713569000877310732141119270686208941270766527687199468671672694464980456534297581690336176230078006541569891083418787312700334227214758062857301577268412906159339048745382688873306716718628378215560924155237682398453558304056744967525811336408673298343219881952249250507684263354472909745390130301560089182849755785506749998183596880349855378298323564258042261619875730630943740020859496983293798562570900546286463471110787589689623447095692670375193485070727261397878582051198221995389637497769228366885110015706183763464437080199274466416691537871650275285008246498799190656620183297217112284550995915949915701099622263486091152863609101574633541158720698258774166911483236425243637915273061630011131828451373677034842799360398002798555888940098116447929741918562401810485325465245756661940056836669052336966976058108456416631962466866475645088044239605152409704033507328662716872364935437073779022155605426008442666050840068441239504540985881925640048693002096920662981776780764293422152534941037989692756983334498743739538133002100775361641938209659714066482691464989196723837979084439346504704119629031034535597946712692814138693929548658781358768290360252652870032014162750097613827034997362537155753535213404073128992580366592162859150868952047314382072309099785321187753878608809441327860092347748895574739694292743934841463179281764482318384176790062181137222550463570930294079505925668329772108069482673895742911155153151065078132932835961970551062610211430020407349483941931671369378417847265677699586271863434365004741731649502675683691780107636411034229159796622707716859696414608833919003055040764492037525911615237219596747704106741697864957735789571248040585443228864050362722346891131716595130949876991658356124550282951054561420761190926987224725341213430414782570780054107638357165213795342350357461258345950076677411439925403814626543616617609276292691509925647831044527708839421722871693226411821793130397329888337624200452665728918755261095029325058837533627014227969297397929812437303441373778661021784218986400264692568039289074545902505519967367124783097787651575133668376758782222691823509917360158453116565567836801138363589413470308076978465488719750293974818016124054244325794176412380377735346330062996290430299413742526770446392592822979183123897167802655046663501547374121321906846646724794104788954940006847130069340472846466331807489938808721739312522771478968199902833069771403684215658770662510858542255044)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416735829182355440764118412292,631625224633317973171051116414000811092998,4630248007016655879,4485992089236024328,20203696685351391538778701510519817,30992789678532008598214867998977035,80427705743796209186721612236208450572,4120019211105230444888230472731,45677323447882897803023700617724614946240108112926,4630230441943575583,3763492480381300654496773188640,1377625204962054981138424988636404317826087,3981527350535793705,1203342803647942690460396748613150670859315,124972127893364705967815209285264568880633238727733,696962762638974782829834699979537490390072,102823144505,168167706273830821572112055185643940927,253897593932113977211169856,85080734143377154207030551772196121667,277818063068330149456789276096889236550,305894244658814945802497096,4238846938763663436497638009929,2416735832577565314980130696267,2069121502376488532259658396730630276262988,189425375231147869802389764286326647890,2900654636356611156,30923113051551943195702913494989549239792416209232556666974230818104454230,3723878398533908695342758243415,2535607095586705494855033203801,2069142770024421090913625362110526580730970,275160580959274943605189786606227827804,27586206572935639493346091229555810,85080734133502650473727616095751122021,27666474501114692461457323891502189,3169357424292756897252252855406,3369037809536085103,680645160006108070821134200514281959730290,9817686608908242480069699531582583,295011108088938316237155449,309518217924320462598319227,1393964742047530683512661645053355975388285,3909592909584804990,37340479921228655144065,4125765703511387266,85080409446555291025315261403993484420,24989127030200700483504968248896646,295010370147117773818080391,3783433712218764044866279124104,4053593749522492553,4053593714894318730,20771693319789194306929554254900366,4486128434318421136,3763492480381300687475947515026,30830500685096632955806388292824211,295011108088938300935810201,4594096082679311514,10151968903661433959081599386980011846801421901807940611249,295011698474836061458312374,16771385549389606205713556529441638531110546617,696981374021683408729886701797839614028997,10884026937243248534600095947478644943449500871,10884026937243248534613395312752691284942171390,19960208737324494452344765805178113,9318321265368873911149021615724841558600435135439221632267,30992789678531565876357098164432140,3783299521305122787643125902606,2387020436816935488611519835408,3289508459686490985666999633358025293895068266063671649963509648272668,401551325645323606648803660736881701144875459730974745224301587755,291385068013400438760287532,137386863580520859698360655193359660743264448589101,10304702164991478401066422056660272,1039985999959138825356941495696395294747959,8519565311665265277163746358476585040310447421,2535609509748473419240485956927,3367337155829698741366789123392,2535609509748473419229479873858,37635573774458804383044,6253339157256569494236967438189539582079782729279526710622,6253339162737869792708722122925442257958923560775618964872,20203587728492718965585551045701002,281708053610262798514531724,1388520224582592408138554211276907682213262,251480184870609704674930063,37635663831053085715856,20771713134087215055784415351221651,27748544965491805048157392490769813,302259497341747723753041302,419654487516129282895457420046982056326425536172037434495268695534,37340551996411657498098,757349057736068762292212601302220699413151487628193275,757356370418627203154758980164363926115697651373190655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 19317152444941389211227349564593389778094533294109698077274360298454625717424152856061064538041356786131077042694708222448229157436710217349692684792128823946876536142614096074118783115750667700205489690957361300983206718838853995820522906336947097054875124853250331456268419015723258573996894393031919634478085258961228529765245438539419779728711383997620977404151136313603640966560659530438040957772044121724941093970053984397633558579325779996248225085900364048396143275102913053674418837086994542199581076603067036090961940620975089656822616107189437191445128953309562482736668209766145733977200126206256973472866263952901218873244709612749275084525548589022328751154873017030417880889983228056339036608470094944522106819580844770279820532845140932591619298754749979770476030782542173286993406612857725277088686905106173074144050452576291972795817554050704475955069793611705529778933592376666834995358802758611171233641334968348679598404200071234586880808965254337244831006417826538889369958780668165445694605785679884586616093478265980874964679576604224447075864030366109988225901754482218091644032855122760391211853255050816882468373684198079091424245977419187404541296187818932541702657256544284864462337926331730448338196548241837862856982516407188902352078175892018699161348897732527420383453100020414318534494541307821849858194333006789649102258915292498570716000849549213820631715694012949368041545948929188611944462864350655948979254428347389667772475300228815643920514055284178263113587434148531321094639992832814874041664272946579613617031104174805553107630364698142983485293344955370863830902937516491712000199793193103814653580347718250824126575206111456670443984768475331529256473151286891270949138214550863863176880896006470782756027663184220215783579066320551099936510059316735312233065999771987533181404991199015674288313592931109437341010878157297727930546101682726382959017322741179869347592693140783672168222705964408016763552534276610718812048001435908845719642563358553372809175127386590643306991945647399223880962115615248963004631232682620005902417528970458465741767413976493623496816332651111303793060593981445087580857781513028934771599287742362372411784640137932424768901158124781637227090666325486342033056006522416794751630993748066325891531171414004671006082780369101052348151295010213285176735968724741069816249386857669149736469493433740059516830543337930056423027491454362282745856083910850597458100418883242397788663365048904215644481227514703616309192816360852202226783633170089959725717370510679152521068951645745141155609795917121304467482736225209293785385157973131172082927446033835405696960959553725183106376163580553702052240962491362992104383145420963507345550695676894874173041405367192356477317043838182890217947002261575751855925724252529754741799314978818011748589676433393746360878029146710824693264709074901138475824105595666231288047876272607620063319100799202042168408430912202571506426428232858590682042563576989344862882763141987831400148178088222482273769390398713539483297469282178618165270766244509270013)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [301058541002001273374518824,35274444571820121534004,37340191303813672119864,58490900147502390790198005455852809787,3367453216250228667713392881212,3367345621852282965716307160740,3723869934872273547238477409968,419654487516129281432349949352815762959255220554403302760912400139,3477198972749950732,102822358812,128159419940173977735016227,1017765271191915199127388173732689169676581523040120615,3367308141019678125708655865640,114096779117,5174360963117194696409208404110017364249685871,2436534410725430145578361466738,2535602259293131199588660948883,28558890615315806407443396011274147,27941558715330571022049489871324906114466280427669293113069647594653102021,1677079670756219645431458629755478557208520,864220971413450,582745994702795,3410834804117501327494034728381898761565365223016096272323835813310422,38032189055269047629116279551257410824231889958536834368984200830521879549651555820914109687376364086018775068671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5104400416512843700648494608489060323600625067409567007751491651525089722479494429271064339757993709492237045183761715057257344675192066937693341874844821355426455019566693910009227605885192809073183514570497351406667539061293995862538654400521125980533504842427978468027893530312126481701861457112956270270743806583615563371129017745978359822462341454141050542534822966078726076586807318286808631535435577776557832069574611815625690755296651112837233534162772708224155305923072181886173477165064938709172409937160761970754563291921293634526128390034012819824978671044503768896008344787797132744200571958262296284295855000802063541925909530718001250578772984134670103086813597046094877438527231425690413409166329014573884482922481753705225619362387977805985612421487913708561189348872471749673005635113381879728912405446456449637769027911197338197372938791417859000495547861517014163372922303405161367865015547452895183135988409885285568476726523060043229970964701044146872671100576797973527629667842635770512696519182287591743357389055956010581906009667544038770112830444400625655950210501614416294821870285643023201547805895834369522968348791640632732862205730219571946252797910023362879144357505545019801104573072327825771008819560319770740320875254419326431093044276565180810182994074561239627279787344663864557292643503518448064851755144660686836733544880434633265811993590352158700968327802553063476047477279338547486425802101756987749091924552660439140436697237963894161828152233481924395946006867443697980680017111077043150616699353569241929509595565699589424219402916149468906432533860781289759180642248907792963546315444384805108163401563956046490928477299771684417314326232313256174811479969713500018920767127368428137597789994292921989468118393574346955487495542697009385189285398445532658759169512384373572824424653362357227844347570759546422232551890249544381139203882675663816920996492141377056668475337650534898918792302907410421439436153499021308404394685302701410509383476965229849546904219480672227976126843188049590268166485337053652453345819070641412454752833866849404954065706251748286909190808605507561487014875522191015575895700587585045467544248787481793712975838412693152050949119025928806620833675820830278954337336730532767584242558419215728080989370315516814343710785002811982559241239649713987542776271970725839378569616164198906899727426975068230211227161174269108626564432224795365305527508190453663625671848117920348342147543937114231119922160163868062363187345732560819071097254676467743049672102052414745532141179608375416266653022936983579713329158495358918247278766148662382605010222340305879566536153068083048034704360763923168527397087620158006572231371532689135604948569375830710951463949096864634485070226839852725036483900842045604353832759081638386468558217289439118935792019550341054821173985970846286017713241971101876)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [302259497341747693687255063,27941558715330571046569418525179127848199832862074240050969473549590736958,472846642589847,225993748123297664182642430146966597789,28558900526089675608296515823448224,4558164054496522401,4486062439458418852,302259497341730127272030401,302259497341730101501210818,170161387176995477807370583273371021647,302259497341730101501997392,1020757329883428998073206974900524770460405942543069525,500954137036049498684588010755248139678044,11419337388782780924555013006094598384135024996,22717170354137377332263135310557549,22717170371062338806881139238252910,1393964741804221002479084519859043618009459,696978715322035523773821349377396588556663,115706868088,3387157494051966750919270117753,3152895787706757499,112546777481662147083346864021991273999884108837247,302259497341747719458075039,127330109599728722703814103824508561193532687956104381967245823397667894843889460200223231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1100374229271090208440000548785679763373491180063752941675473016018776935595766482116800443303017750865312388977472191083474025210056183347789103261894369769459869047630644979011991758848049725005350880044233103700297715022285266966627583903812474314054313491182662208528753183379706061357353255667226885395000375276074304203635880845470975155996762294455518016662127338884441104729200009715905742917022684379239862140554111041935751395201188557609487385147817374705704585890166667995263615911227039447663013358848310650948541371636818184183086087502847186726080521833564761203644150272775431070342442986728454029350071090440961281564218866719968943119609787413013664226761533252537808783938146267408444136878893465112866036210644607682780723831823475684661654161940617479721189768507431828734270247387548369307113139068931651456624670621131858090831794103643644880359046562354785211472284028980826022556628136142226864024559201112469274273783365746576143438795289938221093672222265825692871384833381682895964947902745587453025536087383613986501678827660672830031395970706510651575072610628886229717401623829907204982198488413820003456023965024487594810868147074828830932397495069201331533727294758229779339440373779311427216798460849088860886488322539170956604177666067917718212790019165041322177972458413407358781465988318051749794044025862230685493831023848843256991266935717154840640970242047320067057510936140064647653053650785347403534545594601887796628966369827185462866578927325273588177145351145185240684486418888185125768995713338378007286104510098377622783504975026083252674921268063184613741485693228609390389743782758464621528726151137765990387970851422564427355279505402846611382921169942929835474239531574691850332752349501248541840240947702723556086182451332045979974040105878177574002280556135115744536289577463309042022339553083432069962499046244659576033495326794815115252403393030374480704079083074464982228900140659291977323656389384048775645182492465817801370626016014525698463569376643512992503336106016318727008776168730202138477870627379948431855475522446464994795763941687612977482802643263505713001532892877400543005935875207504651320318848679628169318617722358655507204888909116188420645456616708843793870456137138209552832144797970760084788137973425170897445130204584684918556329684319132856076602129246560431625369006814002656007698593503973736991966439132843262197717897150357813342632346978877135039860355912794585701769504580369007086811280201212980408759394157331038621888977595520820441542022356884440007787409067730601964194775590320103508874455842766387463065860067131137117848440596602092890845850496434055265965782868998063375039450754248767038249114109386264472189769221475379791226807108564807851787369545439001063682385524329412361407455807488966966704055213503418929107426823588320461499054718452415951006053107764268)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3410834804117501327494033434737207488371531020280914697140167894249988,58441194949686898078213,512428528087565,17526121502389274152722544131093027,5709682301696516845443603174216382146270605870,163513948826715592325604758328233833011,2535609513438380744113234326078,35274372424054317789759,228897248995988036605145345893669294459005081391576920565941289573052827710238,1377623212498373719080254356883194757395237,28558900526089675608296530587431718,5397422866262004092265109251983708565042508586,30992789678531565876357098969740075,85080409446566175637804836508893459244,4594223630059451182,4269832506096923439,231612120114239079951443627547581484811112141868815209157437622510298065154864,3387150244924393752633693909810,265991427100954327112659764,308311653612226236653712181,19797890041791246993900453969015608,16771489001211487547457920033072803054536635205,3723995678507222218809292895051,3723877190198438995841274098508,85080409416835059856608916077070037838,2535609513438380717723344646991,3477168185889272656,460609592719251970575709009,696981374102783347463882910898697907352404,2179007819424666690570567660373,18256347675286510475810356862956374,5397411971243194900738650048891019547103507298,5397411969249352907061276239535308956682990435,4110191854149645906175587267428,3050428136091370625695795000165,85080409278156758284847949072724276071,85080409446555289696609179166680167272,2525689064472805861821340201834,696981374102832885625458337764288428258162,696981374021653717518251031100181190554486,11374605215990840502780539647811508465249694584,85080734133502651802055275002784920442,120903798879048162997318526,85080409327713050205361769213288133505,2525703573353618755830309892994,2535609513438380735317409575825,230707494403592574645277239439746930166819975988836044395440797606458799043581,4341964877123040254,2535592586705838553249530262527]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7566288153625757165151430328952452551352254826343397062051255627054371499555088162358353339252275776071592570558046496318023136131600724395301176573415215832835040176194477959297563767334083473817356066821338310902444554385858009112949542624784420895594849585720667143609978985458659179580663954133976302427827039172423835201057933429491876482587091911561450882275518956644081106888912096556629878116429803553825284869323209793025004474913892102525565630049883590347270487951962989938372134561586451679724915374128220426522807902171132848691723470430224931386762029852497067914173452400402308518272400735729850978498438359549526259205007860452665831678305704279678581269669149329801740984823201144242600771252409145917349507356507622557643534421059496238059773873122199493735040487988478644563157225629620809197636090366028497053053028983638824318812294788190090804502223469438941064309740550464545267918997466344182836201400594054600575310904359218227484901116423473062294358385973097561732604260945197843516573651869367555044262904531839303646146191377438597491841755757965856441869015372642734648582643363311541991007594950022189485680466401732413419726935286456350024942371633219456687602082460148869494477384262958029659738501526795794435907588780160541618532478177468052002186479055114668908015154386070563056157435572739759409579905907972937784885210385450412424920779779458425494445771787619129457846259655104987348680649789125620941000592018933572496855192564137162188022669913368331617897744941268550945725942287255252696147477547963740390025741588010148160900133523736588261771417934017981693384016285417215246642487294916204761153022874917206108834151860667945776333378892283280165335093646748241323078314929437745867068318885978904158087927312512219841352181279796183115381844561899800602250014036293998845474693461771088113225030248714644578981260453655338572342434613994039347150508890697101324109912988680498293086655051683961029149713487569444836347304605272394437025313513267313392092650630167197205931686507747364237818105882863367298851437175367507811858364864393324494412565300512656055173638458943395154550343088055787662248942410120329985220700326621176336038544587704070809546263150351005703330065473091547506403032441760128651448411392884046289862120021275317081890881657353926353412318842028816480504140173973776895209500420757892878055360229330591721193080367616232474783717224286387000442099535979878158993573022166443544956362204129799603898867144975918730524753704454608490716658178808301107468200459452932777693684144083674405812800160175278228162345170923009314334245156219811963580561672070357600640563333994053881228912575542867007072667064814791860380182989987918119219736859312434102042047999017000868159479542354964723358307833997418632407177235394863652687600948077944139907772482406887716704335561941514530803501801063446978321276317083241767736367164857823172781797405400641962571255049089978109)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93182014901873615674186560072421797560477623694392,3837508939080611005,2416724952245188805322018010303,20771713134087215073818610707608846,82218076064157724510445194916814339956953588872476,658844488645086475197946986103024988763421,295012731618618159744038186,3377255186353266526451082474836,20771713137714435362580267622249815,2505885650621626486725390546271,560817236555104,302259497341747693687256417,3723878398533872664346716026267,309520579431803472500274589,309522645683349901532935671,419654487516093361741233531726729287133624432273057675637416146427,3260969004756776444,37635663806857926161918,37635807867068273145343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9079001345388895142174530792111755719462423548130668114419644200958689948574665107154743925383834415992697928332292867709896917277598790125205942280577570513305093859442754873544601078778225370857442498963433222031643270875084002864761498950750473783174844541242539908338621257710280124787479060838641514241156240261640131564852413175115894652957923918700997364932375704718344421868660867241999064256106383743383976684361352485997784601012281975535641152864972135547642013204453655485958176069842841975757964956331184960346270159521218318607037732809302348259038236248666922804430474580316058924414486163147552114233983924094128145025383256279374902058422822044094682632642998785996940761880987227046009749131381690317225631710737520151477169450435717224596925497595010666473174064716190315907690550245235038107084265104776439224667292062086334658327378566217477796443462866966307292111089875389778187573359344934341320524593557349806974955587006230586010657238072977554818442171349333392150700986316520090925455932896577968296636340866386908740979356056257697919933469177860970331654158881068648684483681708069290180117158928153213243850789321013559746365556076955509461083582325761905287881820079866799656144826339115307164122843172608208097965735739971287112100343038196911792724122947130457845532020056666820479792971308258187933069962586938873898335887972267269081880603823849390880689078203716277723428482533957320448230413662204131586090028614796425688619206996976263173068023524356725372721184910700456226898643093942123869358170240013523409707273111108276276732923412014888535362630464475700491149125159275726608173498922161292129434154022991997023231384650383143811743434385564895332738531547244333102086103664077609577100519530248444936073284714510787564991490636182445222405495094358064946423082411020120715042660997809629602491447591133264070920212239366192712628467031534375780313332342201887819004861850329887895683662634937435940928282277012375372957282376674166854755375001502635060136117399771206112377154775960515195452306876760507817915272242422747281155019221369767954211943172774579056341570986870487988378301577028067277081212979369942111276761594215453343914389911186943896084285607156713834009064107056842786506933498229034427315775007488770335735643205005326307012054110380982564692814388854075177615567869354384172360591473361475595877171011240147073206690039034930691608748915810390235205751877411550170065812336339260545022116825830295852124872699982962575100152727194809956404973498036584437572817700661785323651951584217758899568466272073513917692673670530891765922617616389424684656635390732380264719787585167123732830042868697610589687892919828503060861685758680310741863198584292985457544179058818206770146811775128666873909401813119322252195097092507465848227988871164593647545094574)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771713134083672740419935598294532,1393966071762383533127007692584784856626696,152007589652457156501589629229416323765476266915346,3763492480381300654496773191187,1388501613280131897320932553352704697349658,3405119383647630875,2535592584787088904004961875484,93180765929396965399372434329674339281044310210079,83086567334034467470276515978724128299,1529994602086104729265390968916284338386486,3289483775310325819895979990263981965196893850842367831391687110374969,1128513115656149547521669260328633063972963357056579176,8544987153392101607847138509925000884753325968521976151778456863382601883924729420303547251439234,275160580959274943604685319674408875652,340167535125447526580257975185216454660237767035838645610698246619138668181137,8544987153392101630079216329842528951033532291266824351572365602062855624388389754909752488769186,6277865072216803399586527663723397938958254553212182476463,169494825839859850747184156176257070773,6277865072216803399586527663723397938958254553212182771387,51428270671613208391576198471474717608586119962916121027294909,1203318877138132679369183726364640592934590,20771713103860527412232169717479107,20771713129248412454085742837118661,2525686645587860659281306335039,2525686645587860679074663118656,127330230972053134337437795814466074332616136964407596552763318279882508060945555787233104,15543241085455704942577025764457137371667299010818588162518473175597998045568757544864,1393966071437825365387176421834016080836523,308311358410295443220346797,27585225991437814779633172836825006,27585225991437814761618774327343023,170161873994446093104884662605880506292,70000534793192609450552167339026588619876967399217486852777694043747719389168029726427699942149994495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 190393085257207150451140692444152450386330780395219484981251765478790851891933560319422174821101706037494649452902297202421029211960261815124805017903884498745895568781628480003513344691634031370187703012550072083763057380014795454178989072651183845855182497661561874397814613801829436704077044912186655511349777128509374131304086828948299131047520105670454720584312441444608819525927569379041353921898334809963978255196019338391736835312199110863061709606708178693658454322662978392190670451488286805226028150643966384073654599068768764959357109640450425253357841730987497610437994109681735957562040998350559092101503369322824760510413284673893938940864496205385582884610692161559264648641029822396458002751976945491046821184461421076473724913166339642025121422123155023093342362413558598167078362196143543897917572758040233203500381740658656975559901051740521033887515898596210975691223149315010580591367781324220055270478616806053592443569130458683079406716749584285468333115012621917095795202953259106844165221808394502440444296900852238012502766265174878839085882716869252635896731104869499711821283252304240132503512768360919103988985444638013303310979765971097963698001871962704827294378602981865702946583489202129642975439506726925515130371579073491065925255119560365610524975202434568629281161683028099569065222402350960873702036926580255859631529958250705243052960447213486260395523418059501025181091673562198199112724101104973016598210846702348647002643321507686351356050409803055496905314709690414922485111421523299009097033280376011659962669991694837178381065974971837714160940254395305808948968343008278253856224683579085544487313117564062382382872448804631250655053931868175713008591270886154150134780438805309152809359913119960659824617640458927152873755109180437122137408820279586744079866793468939929276173524928272599554423498992127565005244721527531881408597940594421193483504534446786709330730376418605957629910758305001415515415923555602733503568585062334808481355656893797022818433400157471890098248450650505499958947530879960048924972930995003694082881054891340259389361154071770681663410650185737448592336454143609634479189231480703470930906166022651871308682947995299951008679465993857624691218317742297398690859847562046776218286563900622549072302717550671677551450364085718050630957685217967346698147757154370088873634023167708014639636496754958914785971845082550313964100412590659512831659952937740823010027243380722446409668395256898394135708297636290814037381344018418814185168757946479729891564463440508003743644522317609816770421832388344034132386013184520595281086238063798210429221982529377376737473029734286029939321252111169944437470361770459880272960141017752514008669594504803252592646304967898651286910289181238683063237854865858673778749863569695074643824149714643741213563756350041696605753270972192043754905654530478)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [10151792288128241692079687796299741449536945937026879633427,1897368296564417107248172090387823555615638640179821537336700857341137388761921633,35569538438201992591458,560818309380195,3333000207026239590,2535609513290770745133011089546,295011697790203145453451405,20771713126829232270789476226218130,11374605215989866659952534544913617236760770726,20771713134085296324112199046674618,1897368296564417099017636294948807738074151548469929332543292398559895335452686533,4594197233455872203,20771713134087657903736380098132204,1897368296564417108893676647709029597770607822737172042319436722974717252110530863,231612340889211073063104682594160773697628663403320386179982349671823481747835,15543241085456588420029308290923208609751700644115763251741199830158203810876624353734,70000534760591578059149326733616962580246875239190963406474294889501525713035133508943084168109505000,309522645683371894986717674,2525680601992122587179212388848,419653683777250237346382472215852037049815002841125820990235097595,19091724746965423963540366528043106180310645247]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2647998456450198231349037810928344897207167048756189077402733526644028159904687342550090641307782203073353895696453888408399460554412717502325789721181453171589252887182769057752102151272848402160929918881047617485468979915720890606927815601717025707910662067559229441673281846444441465267058269582898844861564939860050411773882260777430570356984616444877988326980656910591353518855244356387242644653425159236388336486675426791566965790048068954247295568216415569336202184094119902891273438054829710996315773020963062878865568311716150381911734208636713963963690854582157937163885976365468449138659062526259610995939494348369601239800897603312391224426295776625456487365714371401056622930012136827884792912504853651885658907606412768702464574736554544868721926295067317804754199834218891549265154187813907648882501822413717466241540484006675183925379312759930314821054188634818683962236745900397916850510177660474343206644275948148715574983633265922483346469530592618237498496519509269001205765331811291783808951651980961368894574054236525151425986118164214962849979759930312112120749103357819724239803106621102040201617843710168166638115387366803306635717723453393754796897744395021984495780614094619820364501124800625812881876623340578520080869762136111244505203973696778221121728753982506441529091372695787280081400672357267956549862320728810547485145546502283869210531611629943278998473121636412173023149346280473992191412025274089927078055351508479262068854671086246831451367633323863774864637105009344645326328301624762380335377411260143841282525674698581483625311470914415832808577016047264543739667235751067930793710969177687994983659132706167708014567357370377989227597713962502321060503043165159807009529821604304829250798302423798233568967111440744896327200393962795903141143573325680694418268855664717099893400644082218056732507205252804642148303809340036344789099368812977591777733223363168413897979121840454068863407740919353273747281658042188879099231700949746934723074882522141212417784749267449239637477853546585911910586994344581894207216227868289591135917123090883220476974078666666727466724464168507337761587535318769823795579551962574514195801915449643205014852079907223168626270789567254112145406236215705191101934996204636399353679124446949639489505897177062383747094484168896740248613497397032628184609283210162233821889302592245471412211694814543856783024278641711616675576095998388801152553217152016650778273907122349399296936756970645309736405465323146845518963016398491743483543114882388577912555305593234750343793684154082517018580486084006841010594074714699482461001098563200967974023507889934459608742080224474061381142106521677951421663240566554385633245371681955478027493793517231051866511950419048164674430955178007113071107895085799139432475634040859842540)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696981371668616879535610481117577068821032,231612340889211071657205605191790745903211441918488336079990899357935643015956,11419370059213399892184681947863272733923818271,6253336172870716588360138270242547704919833111692288473908,295011108016880720856890172,10680978268856673471255219434865224936736687620335313474079092809678818911592828363668834086173549,127330230972053134337437841901449183620592305476546085915330116988217011442778659289971582,15543241089980931613219007313883215324850059720624873742017406515368253495401093938061,8544987153392101593004036757533261188420339306262987152815053423294204524984083557916287042993145,70000534793192609450552160101027051954145595437854181522593376596100519377157365062356634169414073343]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 42161794396418096015490025163065918652346706420149347793503181853285596466311986609172794907488404343784982590438945774760401304556931721932215505753807450176186691292295427799145999983433187093030521816268661643953992774512264695290736101556097857713097435669101627873861905602187577583868629847999694725844388932895907704506830271233926648774179598997692875261334232222487065768080724648389203410928594128170665896582186977038683339640798912683906248047403148229875224175577168332909675770203185864997562364075590404793646786905130212105362617434029383163271488370205137071407477731375876435242304970095353693834900554941767954403825309193368457810658457721294099667318558798758183485892544577302224929383827494100390914585725494885097687379043617758016146635396066809223529376454095795360152521493590698228653573895500391677974797708280867142392105208355738185689292968444583907521729976710324673420413309727490201658675980153736554575166536951167517676213592252391187170021083368776450588683109804541835598939856699481562818563449680450426812818011668869055615050682315028070454056212970864704814266854003809068842849933969695934665859793207799790720820833006610510925779742454950224585611677615399741789998813214454035841410628433595009274878227875707822926144490201610472715777365285811831528410712973048297682585679824247176176741744609271592273391284766977275208879520115553358754469927445504966053208737489084429817178978333617291815377987160049987629207391900112464065670452521094471584481197112001881086682532720460255453514252987781823280126561696354998629395563162121302809357047790670340305806897402651036444209512271162133259583094132800216599524741142089248912878379389214065611981080945750520075775008759648227811974709082946555925385894504477925846020106562663305047192148451663838350697523209464117554691396482067679535714487460298983394833152460090772337690097605963734415601310450169553176741180108294806635867080532813920238901587137608682368868150535723480156353517123151805973540596074279754177095081897761182766319488767432637496718263549887820619359126356045304982132819122128858252859763238679558477804195144993841704483848656691539221420644048946783738713153428242576261209392316924076505228711807168973980161524229696420981284960099084724926973636384629157027439841987961068230207660048194162990447121102134881258279535347176761592007836840633391747163073717663693018226756642259492348878299022923456159035379529680560377896335358326492010701917639314199524304295092887762935268301752639145088681673121842056121677747734636401526371938931105173129275814416211653939051981822474094469256392165360611054201928528786933203983092724684025764549029058641143995280203357761325586083007852712158107746450733328557272542401835492423609811304000964055873108940651139157204460)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [295010370147117771401083921,2535609512847940792173610351636,250569863037253999955964889059222502518,1897368296564417099015828317994550019153298108806704200916873646172910981902384388,11419370059878013721671350785151107366928825612,1361274370817997264504687130654354963316011,309520136169443359844515121,1897368296564417110539181205030235638810528855002453997125234618009376837652069878,170161873717110042143558576968635268603,2525696320093722830657700511231]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 20677690037939594440611313921558654822882443224152407616924396658188635340433422581240065377192656682615268611729290247514359696675723742306070211228728536874401301767125584693008159304353525749815459979647095839458585231478778201878471525403200284074995065569693078947080782063103808916635190405340490881066306337160873908075643929086798111748072371686194918023828226252598888885404517043718403578153433344950513107353201574899237618273192537118426117187932018503839973022225637335207129179762849853300100798698962564067604374870878262528748048539781029547747737455441148184178605637483187675273860184977868496287809924371825632650181023560125545778436960088863594826510295357397426185433314085829112478917118417913014864495093374628924874581596941680941206651589391429705464391849618562835127037747274028852515333539970770258270999654228223969677665097020671347710978083627967086085847399067602652027736033934344620373197788633195479022173037021094938921461760167677452806107665459694880670707554001588790152195271610916413726145214488954554750939123550830321492937343050527260330294055685749810766645768982768212706790025248499597230581545645055888154315325395209926161971569878944233225546451535344551273642530996426722833444930148692770927380873491711405712294217751458501532972577492413515146126647402919348046133796374361295219574387606999134122215141915806101783658067454825752778202801211824656420592854927776868446234131201524835400220277972852935695120904386048560609060486613401639917533208479633683380024661421138819452377038306509232278455009258570329986249204689977871246534045884195856555178779535137074552796575019413587661628083842825022152467028913376781110804601368209565108507681983257153398659220301244924594598461904753298439830333188071745037656203645211212228715174937688827087735567131663688202120604162299879102445664782865130807834990092680721321445891437652725819265488618549910902832822809455021043039711202826174146446322595471031699010217498642880214216095836802466822683204725930598984154059361991123613292007724718145305007263327252107170177169354987283019371218092936464191475297219532261065505691045995423868394457374092067512376007737965517230556944858916353609554828847046453747303578247032499681599255703817340593360932542610359046249245651215999189022814182849512855269594119949374514073497032412093375371214207655022177190215828459019909882251266367250874324713341764710096836682504061430829278104261127696505861880392174217704774969837783167566994960460449821131597076582315071225136790635543637351842271013408851758287919879863074216368347338583795623052120253518395234350395296098475068264771447026361903405126893528331944010397981558262660315378303367956447483341287175675731636029368257365258657817853145335592621703754128441952)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [170161873717110042143486514976281902597,3405132584229158406,3333061792829816403,231612340889211071657205605191789630855061149849938159142020300437657835945556,37635699906023689305686,120899075936034172304506457,22717160465124173262914251029003867,28883300214535773545686455465164380,166173703189609294426126588039360659037,2254115479218380338013271559651699272367710,3367337157157936372267916508767,8386198769180460794587025942584157922546575940571693137523,3525801946881099906468215406196,3525939764424463910002218909301,1328611916459529434739633238344366310604411,28162414578680810063635174413815148521180518657031063105132421831576665727,294999742732520198994542215,401548312415811257311520689991002664613434706633462155851416026760,1125515574459775812208570705239742712630967186751241868,295012141214655439283830413,26713858069393739005584,294999742732520198994542233,3621195402294607514,327668424523421,14273865442630990773737380889439089728961920673,261151591571659518334746274,20690543876752105810274801710055078,36602664210315654479528,265987294813891301225676458,16949894933550875004150487821561024488243281583,85080734133488141592878647091749600945,162181069650508682632818692891719679672,3405101791461588665,332092512812730,2525692691250264705708864487103,10385792154261403776670171677900481,19797969280835569518417393873239748,295011698258590702987820741,2416724952245188607386301284068,295011108070930515603668818,126832239920979564629930750832176144509927288424810953200922924713203448448285181596811091,35569466310229545762644,4594096082679316339,1889947649872307816525920851998353846744887114787901067628513379923261925034966981,126832239802405751152971584022809703354809918929534226466464042932236256226100187985493991,1043083781385333563811899104231683538243221188740931061559392234475146576186930054752348585975,673541441807325556983824600458901110484969160052752383]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7840081048652333794192524610380238830479464452184169671178499112845673400359475828048155646120793640840724435602188140849181488148864039267167563092949897562824363732937976583266693090078468720448719006333302599537967965681269754508527383478517681189679840010139832836836240238103927219941509396330234362605732900619523242772383440231822222176434321978082754324289475978565436802645834482005822666093298972309285244477289543703085651756545723481955726347429591496328297491878519042445001518061740819604909200819885994623298784546967780001935456319629292782279441582558527192168233006380634741035148651680784513870256057844822795133117649408714652396749463313055313562378567199285488369986904822170238829171156300362763091566106726265629610143299844243852321711177946405612710988997297120012143987789458211723149587658483169600507565811309179110866671236613908195595399910025178337610658394321177158739788722894052809862426068907507504315948612658313724153147897627227479671023117987764774349846857969460766985067697178824460062045157325227480212402473757337554647632118481079703684160902881612069567463195831099208748382366079432846501005107107389366928043558475969846928056433560784261506577567529080632427768594912236067932844578398216460078355029334535040314196237503228577241894768747571765701649327699323522640538436274100433802672197214113685266796164605225172523552768036293370351591711469571662900121764540312379416013898685483663237303866492139351724909830612254967989301486663356031842825204722295567922188157084433573062626990949178803117347178687921379401751260056873902668201020505711373225455187624769381574329738011749011689604720683342397287718506852950646510778667971168391081147754425675844972481094601158387407092473857888539817345838188135745487055796854021052344734237960276067569659988223543358995663810860148204930699659247370347105241752868894075768157333666518984280114846921680230032356483130262653617990551261281761672905888864651106132899235618807992925224768073188946305577540298521309291872862051762504397958502658114152547880917045202529040680908650554180441453112661721161426455598881632275198089794642499629577231012843421711058203985144032906140706148941266384791021246275051696427049814220428291957124413347302110541796242228783539906264805274776794912612691643673444714184992005851608906192479555082573211984145731616316218369654754213673882804709017715979961360687546772632047701902280364945164832161434390605471879240596366648215955101963774907200145120332837726902127823755923720915445307070487287230731085111476361402868387529027023343380295635069404263036314523118654620871513505289478168004699001425029685254388710683262618561469994527050946007465111333728588347009314364338378908344325869466810323273562351584431508359348001037200486113845579315452145847966674520307334866665949824319544566907401241399795987954604833307369108582422577520560319930703153005940392692983341197069739098423947635379018157)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [230706500228553200259511801791020516652669124857105819247462814876456041463946,4594096082679316619,2416695927988399339584482492556,30506893262560675186602127021326477,30506893262560675186564740404756623,9679220397536312097135554548405518147987619984,464029343236241,464016995139730,36011575443127452582037,295006827147071980487458967,3909313615108522138,3909335605877948573,3909313611885723808,295010368921859365391843491,3909388382436475046,3909388382434508969,3909388385120895148,481642735681709,3909335605878341808,4017487970317320370,2720464469087764661,543190959210679,3909313615106949305,3909335605876375740,4017688096197525693,3549128999011893439,3693384937729835200,3549129003306860738,3549129003307253956,206901280834716006186641679951660865702794760778493978810952321331167639649670076182184135,3693384928871465161,327677014589643,49016146934823446702301758740261410063878645442964759085924558,464029343170767,4197618765568032978,2416732202847744535641564790997,4197618765567115480,3332927621004280025,3333035391398330587,3909388381899210972,3909388382436081886,3909388378676412640,295010370038993982719672545,295010370147111172987044066,261158675986180504375541987,309521317409705596817260772,3549056431244460263,4269685152475922666,4269929250501574892,4269685155698983151,4197601170159845618,19797929617176841428231210399318261,4197618762345890040,253900693057180352771145977,3404994012745974012,3404994012746498303,551988125057281,309521021829217316309451012,309521021829358071515529477,393660598141190,2792522055609630984,3404848873453011210,3404862071351165197,3404848875600494864,3404994012746760466,26861179837974454255893,340889142706454,393665700839703,3296967015183106329,2416739456401941603479660675357,166173459523378544448469696753676828958,297428516934245598341316895,3188794843964260641,3404994014356586788,4629973125887443239,3404994014357373226,4629964329794421037,4629973128034926895,227298716170479831587111219,2900529283439935798,2900529283439542585,4630107279459369274,1584749446703605406305039696190,2900458905031950657,3332927624225505603,3332804475701969220,3404862067592544582,3188689285478367560,19960307789452598288942206801690954,3404862069740028237,3333066162691522895,2416674169685748197033971171666,3333066177724301652,3333066162690605398,3332927624226423129,220749101677421965413536755154965302318459699017591161696551742669273822740831,4629977526081438050,3404862071350640997,3404994014357569896,3404862071351427435,4629977527156752750,4629977527157014896,4629977526083010931,4629977526082486646,4629977527155179897,4629977527156228476,4629977523933954430,4629977523935003008,543192569823617,543192570937730,551988661928324,543220756857221,3441027209423045000,309517479982482315373724041,309521907705524752689807754,309521907705524744099873163,309517775202445088764477836,309517775130387494726549901,37783219778036588036494,309521317301597208548688271,309521907741557939702284688,309521907741557948292219281,309513052259431098070614418,170160981271195801422678012467718963604,3404994008987877783,3404994011135361433,3404994011135885723,3405128185109561756,3405128180814594461,3404835679313478048,3404848875601019298,265991427100947726281359779,212794558642941571084337572,265991427100947728428843429,251482546378114711788470694,262354761052225871796814251,295012731618552189046374828,30108635455098540704174,267204780931709796950393265,267204780931648221076177332,30108635455098540310966,552017923555767,552013628588472,552013628654009,552017921393082,285334240503034159461450171,4269929250501968316,4269929247278514622,4269929250499740096,4269929247280349634,516831403196867,4305958048057803205,4233759698275680710,295012584026615990945006023,4269658764196856266,4630221644776751563,4269863279804301773,4269685155697148367,4269924872050852304,4269863276582683090,4269863279802073556,4269863276580848086,4269788524017238487,286549955228785302863790554,4269775323435254235,2540322667446682076,2540322671741649374,3693261792425296351,3188794843963343329,2468265085219914211,3765255598414250470,3765220414042161640,2900529273775866346,3765255604856701421,2139341748600321390945778549233,3693261764239573491,2900458905031688694,24794892297952102760952,24794892297939217596922,24794892297952102498812,24795396701117885366782,25385746627248209969663]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 406193205530331809862645367069078480539828508569775674703128435444155889326587616176013300750837335771067275028453776018359442649604600676481122064400457905226089330798622139443111092524306443924598337881237542812340312351139435274652270244886250165273383258968868104604645401008016443035075280857362417516716553274830705877114068033096452124599732485678350391417540832354915743412518743699285187279009820848415677274799436165610363783465249398561404763391562485248169368387188676486036180724907812909177996986459625996604649658593847999196000392873499740407125469489327356926441032000962970670947801192010802385252148162236972582111896505793114656577408946180501634590457249594294891773337524785434246331564168653223855765124995976804592145705352307232497390627303593771525609473307939489023479566955535866692299033196278389625352189357661295191141559930755510348154057011663935704953117825454749283125470732974096508029533944782303798337642540522011796910994489241867363392748542831178948770245215663140363109059431637934098874307661493981713508721094240334036993970412103844656721190337869075328804762142119869179645487429918056322038669384745264717180689941582973796606703605496176882766323904925193991078142421547317767922830241486859841259973197196040152664223541119839078118293021522944605555723171346022357593595360017521801624822820763308085196447446549712039004848166040977471976351187776650959952451259271119683687233719039338510682701516856055700424593726683548749464851411642940379746719183668395079819260945705447162908479415841782791969654344309873086428592868342524292372189251581821075658682795173690143705252072708862523030721123535781813644535396029282130736142215452226137829943028653589946282588453240930732778019428356710796212781581046056940950825444058617001537358621578131819646465497995516195396505470561204421671948401083072865153647947436687204317570167438748925449843006651205157013979044811858563388070348528196540576047949654440109377778485114554387163971422230502768272813689412596330762250285055354435685779232812243330540576379375006585475756996567138827345599990060381143950508386539399248630863710512625728328908534452115267627771652886702614626085239547761595445941158195435993738433088271909111912245646685097009428606930032769901592945647239818978983835638939953871153261334384361965514959672916691870716274567602840887325341767975496885562142267632555748526852869170565729233906764927069454153540118563152593719336904831539120516708993614143029572412911136193289290258018198355983549967645899092460421323393449077852092553484498676729578804460813894737285735407661502038426381692985020887576983804950645888076601888524426873563622619808314247247802732390461319960294936727657208056178976097660070748606572239159318508047159774573083320078372924326396905930421023233030519515314872598588368399750869584427286314344604690394482223820067817701730520427349870964586589872670641033843899700430888931036688864629610507567219495730470373478061964131603903099475765160361785826367722031116507252042454133772228966741723229817757618211464575439124926938803258506011265898906208791540107341220164998332648708444984154282614567965944347226306227854283146540873758297693812020435580998162868487607267955596623015356277122452424397541257312129497182594711014414549634563348508907139592747827982752437617144231721276977607120849631353995448889201291455471839001322835989678424672265480924258468950463323541367640207338250272372740997720)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [24795396701117885104640,24795396701105000202754,24795396632935279280645,223678138114639618760294920,223678138114762767283831307,223678138114762767284748814,281713661005989285024940561,281713661005989281802797588,280502669871779273676964373,309520136601859309996360214,251482546053851139497542167,251482546378114710714728984,280502669871783671723475481,2540322671742042650,3693261792425689627,3693261768534934045,3981522957050462750,3981509762910929439,2540126954376938018,135596509685301224903184765609305326118,223678138114762764062605865,26861179736819384500780,280502669871783687829602861,280502669691635288582144558,280501489100014571170841135,297427631382417280946881072,297428516826132819005358641,481642737189426,3981663682461057588,3981663689977643574,3981663682459222584,3981663689977250362,3981663679237997116,3981663689975415358,481642735616575,3945494137751355969,3945494157616562755,4017692479480087109,4017692487533478471,4017692487533150793,302259497161586142177215050,285332469507516692287603275,227304030166014491901706828,281713661005971689616753231,281713661005989285024023122,4143764709392564819,4215875087505736276,34386910944130993799768,4143764709393023577,288967807336567047101923931,214005550966207418919862878,33945342142012089975392,230931693140550127528690275,3711348761387057764,288967807336567059718849125,269622632606906276981490280,269622632606972250363511403,309520136673969689182356076,309520136673916904034288237,302267762383909433500451438,2416686261009979831313793172080,3188924607005868657,86238320838236439354591455693865199818165680751221,2416695927988831702742238642806,32173914188796843180665,267204780931709796948558460,19797870205722967851824703669191294,262354761052225875018039939,262351219097215336421573256,3981454772028719754,3981632903649837708,4629973128036500111,3981454775249945232,3981454775251780243,262354761052225875019612824,262354761052221473750303389,262354760872077488655483554,327677015376548,327677014459046,327661982073512,340888605835945,464033908146858,3981632903651672748,3981393199377564334,267204779508510738827100850,3981632892912419508,3981659301863244469,4630186457182519990,3981641709677200055,4630186459330003640,3981632903652065978,3981632896133644988,4017696910007616189,4017696894975230654,3981632896135480000,4630186444297618113,3909309213839213252,30506893262559937262784987995095750,3909584115639272135,3909335605341078218,3909388385120830157,3909388385120436944,3909388381897638611,464035518759636,233961733657485314798940380381366469334,3981659314748146391,4629946733313409754,4629973121592476380,4629977519638987487,4629964329795470050,4629964325499454181,4629973125888492264,4629973128035975913,3909335605339505387,3909335602118279917,3909388385118864112,3765255604858536691,3765464512067814133,4017688098882208502,3765460118317056760,4197726519855432442,4197862859297276668,4197862857149399806,4197862853927256832,4197726517707555586,4197854075283456771,4197832090420265732,4197832096861143813,4197792495115191046,4197862857148482312,4197862859295965962,4630212839019922187,4305953663701500684,4450068853925102349,543207871759118,543207871955727,4450033669553013520,543220755546897,543220756661010,310712384565024142766686999,194651372802360576362464028,194651372802360576362201889,3981536154948092706,310712679785004512639501095,310712679712929322119512876,310712679785004508343485233,310712679784986916157440822,3909531332636328759,4630177654647833400,3909531339078779705,3332995813542216506,249909873458461736281574923807824298812,3333017807532868413,3441165780369031998,3333035391397413696,3333066177723908930,3333035376365028164,3333035391398724422,3333035376365945672,3405128181887943497,4630116081994842954,3909531336394425163,4630107283754337100,4630190850398176077,265991427100934532141826894,265991426992848141084934991,285334240503047353600983888,3333017803774772049,2900529273776128850,2900529283439805267,3333052994590622548,2900379739120747351,2900529272702124890,2900458903957947229,194651372802360575288460130,3441156977833558883,3296967002833044325,2468265085220176742,2468130931916424041,3333066177722991467,3693384924576105325,393660597945198,3333057393710482287,309520136673969680592421744,287759176700890805498823537,309519841453954130643534706,508035310175091,3765460118316270453,3765460118314435447,302267467199971058545214328,309521022117658833593451385,3188911412866335610,2972668238117618555,3080825021809443708,3044796200899724157,2972668251002782591,3044796213784888193,2972595670350185347,4215751927169205124,288967807336567059718390661,3333066159469380487,3333035373143802760,3188920201175384970,3044734620731458444,3188920182920201102,3765464516362781584,3765464505623528338,4305900887143367571,3765464516360946581,4305953672291435414,4017688111767110551,4305962468384457624,4017666091201020826,4017688109082428315,4017666099254084509,4017666099254412191,4522139652303307680,3585298547746292641,144901349133823219849134191889670357925,3188933395314918311,3441156982128526248,3188933382428443562,3188924613448319915,3188933382429361069,3441152570391610287,3441152570391806897,3729418120178451379,4161763684406018997,35274102256442300449718,3441134978205762488,3441126189897171897,3441134978205565883,3441134961562567613,4305949251964781503,4305949273708512192,4305958076243985345,4305958076243526594,4305958061211141059,4305826106662470596,4305896488559985605,4305896475406648263,215211524550189711525495755,253896560878381844193461196,2436561007091750084027724612560,33945288105411482239954,288960574339203587943449558,261158970269240612908385241,309521021829217316309976028,309521021829217317921047519,2139411874859382312565744092129,2535586537648440792181857600484,2188929472002606168336065119206,295005646843743224226005992,279293744088092273029694442,34388009956585591948268,162180825934747042491677398462119953390,20284826289905448847676945359848432,3332927624226423795,253896560878381844193494005,253896560878381844193494008,295012731402221048802198523,309521022027578026697704445,2466273990020326953733590631423]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 7650904363015606899793769651827928221507991333743192141870181078611902982532520503623248397579324255302818843573608911054083846867630920682562258986554323140811959611653081916220715997462045791573128370393312169581575525611827766242174062548517284105865570226789702057229308630142004631665835324589367365436229694089409868763001087905333021636446083478973006748603439176496743866129297737711024137884078923158870795563558909745053822271771706691728638868030852876537124889574565342461579086490353640784666943283146446403466764318079652344638950111795341195215858039438933401897522549105415807226603431345091175957893483929143176578799365124210994414157703827718382951120390668163187879317191235386419919699168476679370833251374909261077779101974097089656966290669139858758848112261799040422608177499912175062773601102767317092386307630354270882447536834597998510113230776894721025737386489180647913605562335005944468518724670712151772415781027576529988009646388267185795366998648719594375061594325450551275003351450114661290954221604549878646179536841079258268136791656346018889385412101573124326467523966732438523954041827479185521471010194609366832733215158785216146732616263464956416155142602255854387588432342812075256344172945176076508579484470224628997716514569160513568504274090709863601540567521129802463232235608087695926514535890835336747069333793586352922338289628380234903394126414146060745354393048687538751534365835092161978139734528049114007411471445141194484908304447639878947853427971683996827663069216280396295422901195627652871153523685106836302155989494460623377452940646550509659365431009250592641583789545251172922526013337700958666196374853742112817570949559643413693334487975035875759605995148793522845043974357757078891416331258349418723564678231643711046288316346147617563608200512288154424553956814981916313442214436617791749114347012226788566803262175329525769467550766944409183520203414671020018324606170368971670532492134586347081030526056886111336311046633317393770767819583369793836316796848879719037253230697208198538421988800683313990178373292638822846913718115831215970366530934073484348514138454694823197221525328692010948296226816569718124756216231694797175328660412511083784815855244764429687490720956321726308524930894385957548529655127417915086458801616332721820722406736363337187806037664056646906418281920372109653521870255836566368904850208403377131361152074233640837282741724118172294226045083490529062942025149890702873235403892729779783659339000288103701129842493552374309918898156147490154872564749810963647615947298309003784225723850753790080873895885052230647322603853217086206688132516316782539021840640312479787066227167978666654209009260409705101542227548759595280799346604130250136303636846033937497169728598816129861268900509903688534228654779386154417588508641604030607615051208437511031707586158496372834022165029542175313376784494663808028289697158604371275742732385380707506313357769158949537823390952978773892418069720935623078982644009914350354078543949164383843227040132257481009558226123228423913729872660203234652732191748050691764136684773865054272636856505562437929436652317083872493046457435647176882833298569117456456224544548681752927848747000327361184251050227852916271450692254072563492067371720392680623116440372384180738200990603865498972482334905330110658347450435252538169451369817970921220950541276327929951114670513339065985185866737254792031044500697520306597492544906827986586919488028956418629989315023184607096402180531567943009824801561606527794999654764578820250293787467159373956538554522272232221354537556198532743731960267880254938577900444480612499912373179205493836803925952586214539045798303643652269732781926514222713168007030402018648310163099219604220409936907666485066900870052974393943283697504263988586481392)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2436561009454662734114180318208,19960169120815644304629995424498692,1393958755003714060537512396598761583068168,3332927624226423818,3332804475701969933,3332927624225506320,166828499292906827820227497280958907409,261150115507762287208285202,2792522055609631764,170160981231656687144048347234068349975,2060181287704068120257170523161,2416614925974042500290858337309,2416720115655295504017710269472,1328608592659095868902732495505557891367971,2416724939404651450613618492453,2416720106505422160305064264745,295009779490876487470040107,20771604161509406837566469771641902,1393962747637560196879402538445858148467761,295009779653006064391701555,401546503850133250871626100369064556960738401084310180312931255350,3289503522368663211421816978701416276020895748245890195207539397116984,90258610072162339000617069796946516682148348085307,2416720102963449177155841967166,9946829340583293374601628581288711298145207360,295010370147111142921225282,295010370038774063212282949,19797810808792143845019493331158088,1393958758574121378102185306403631326184523,287757109908769475543450702,20771623968550035493797628031812688,2535598631334360073257549317202,2535603468218824695829374125139,401528625193180180577661620926860556473647560186124085716880802904,3332927624225506395,3332804475701970014,295010368057190227169264738,170161468177813165923924059079623656550,288967954964510066754929767,1393954106114065040293544507804626042176619,2367204931050850553443844572268,35273904049691459273837,3441027209423045743,6277478918638514198335653627367434469711625962084142859377,295010370146974803480036467,20771544684763355480449786313720955,3723985993964836054261940634749,231611788749496740769418348597632536392251501272690098693088526688426830218367,20771663609228546569633141534508161,2535603468218752640433017275522,34536322565486465270916,34536232504485276042374,2436561009454662738513300833417,709457110850014017378176800633736704932205871294465177,34977260795473318560923,220754844510159577317110049067934800317031296961927807220337533677078569174172,1290433157317732867077861960576318361453726,2178967919116730649118830904482,4522067079435601059,34684058707055683257511,3441134961562567848,2535552680641041085551484880044,2179035627816958242905461048496,2535552680641041085551486452916,309520136169463166354867381,265991427100947724402312374,2535567196014765604528758211770,4449939106989622459,2416724946783781379477882946752,16771488997880953274722662273822327665559749826,170161143768239336941799522656399148229,20771663582629964478425108410549447,2535603467923100116571523138762,2198842661361722366229431207118,163513948826649093879038051512514004177,152007588950047889452217253181082140835156815824083,81484425958058340947725492758567557959920558687445,309521021829358072322966744,295012729672812405223933151,309521907543375366842172640,309517479982480116350469345,11419310151569971976482688010827401681598792932,35273453658931121898726,3333035391397414120,231611125804348944915170021870009866334415427687354721428007204425103139292395,401546503850043444518479998935880788134858693087460763696846423278,1125515574057992114925753635762238080371704463663842544,24351954225629182444785,14273816436651943170311017570728062706644960498,20365975776477002337445484609946869,16949894911616990451206012632790385927225230582,162181069323673166053659118329983288568,19797969277208054009418049148830971,26947329716554068028051852634050627875458356073593349092036409276880012542,2416724952243531265129094726911,295010222572907864593679618,33945288105411483813124,3441027209423045894,26947329716554068028051859576183405197247217541096304494380752642559591727,49016784608612525281258672989644324537452307299717779561202992,8144424393534889733357058488085312772265846981075954730178827282244950978822639926594090339550653,83085188219319142924822189584050439623,287123064924724094276169424281807766986,13738544065495779731172526133031236386482177485,297428516934113639766050254,661562240603796441632314197667851838660991847234323931,14814451180432359857183470924152328369018223790748519806623547975846053879574272820704,15543174383785433488981656930480042971015158875244293163299549490985506476771244819967]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 47194971650991504343526828768884626253319456356272666680370272499815702906457976191708673325084122387738138323529663568832619577539422935111760032723329239835659365226672831748706634445833369920602763099488194895543857864900232682904714817211760458243499019104373273934870436813357544642330901636367362331688831818487752118728344503822230197649782297340834560580451902691739186949840047702795866213101635669637939281180113018626473872542841282699311597666418405283434588123072514703859624913997097929115235068998232189940094329680975289503242174397398792421888252806400302019490785682129687755009479773607774243467294459542720713452325337668239791214304228378637715930429806660403479859097129596854925821416580116743639492213448828802753684792819665178118858270600453628403847499412497315633083309501038184178549078080667114367838993385870152640681765019717502316511897020412382767479058279656266935901678634813237748909635799338590051165533613694521499328799569009513446566732486550434934921894189255074700624019286087215280783992514668278085443903385401024840426654199323634016783979827454831661467017896425960113928752062562619627359993325992483785142990670110693230276495015386686776825706234055693465705315916075991835639263694468150823546059116579932007475239771070623856006603957319880788433204182389944577654337170103881596165445235540556897094088133938718839304580448055759907127614322170103362342229413023372307586944622035732445634270212636316684749990339609132189863206256892692577353990807932759446590149274536210566450087405986254253436601705780012293488503762303706169157767909975043267993591017956419194958954059863871140254726022265267044548254379147323653195432373494511473087383307616525183131100721095063022248995965742725528887804274263536658439354360997356284336076691551160520454365989737486371560385491084320933224786167212367681366996419288533170014630333256080345391907796174681986318749379942847061751702937729739589134044276455886118720287000863619145795615871683297133427534392545780082014827895305316123104523700506665184186560622097455460604012041247987692370443182581473534112808584625742614457531598802065324015945786198853123868260677962244297610021829632412224087244070453905980514461680059305363155674117157504868680170749566214214887632569438031136251697315998336846912043983739338222299559610159358382178303056297272091099236294033844797760170694555484195486237110671673742937236316611144511393058235394258439981696395222728746021866744481693418435876730650578391252092800749356261962042709955516449257442963486607011935432780651573636326971109240812812802880453514141535807458811119750380846096665482255452459215468492233275784426937493653681463303216047330842321759366460397336106437549804885147830159727071508255035041108655701596227289684276274738215796844634091769197671817278802582816029522401259756276495077681024548107497972713323177744729170919476583736626184483458098340416456502632005719290178264676457595454588178763639983692808766344882708075566349287415182183266748009182634326281394712310275178263044898640137886888561441227527253971736722380229008555914252726982014048224959388209898708545397259073899728893)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [13738544073474069125600190647202798552849466898,1808420067724708291099736731280280286081885885291932786761554630283208135612450484,2535598631332954802822607357663,28558900509164714169729300489094880,1808420067724708291099736731292253638334938624455669492546946607348722241949288291,85080734133488141592428278340436248427,14814577194800810320690695437320627294588693586175950438315219397324550298660514449305,170160332115287353573304142090535880620,103902954377679811603184550005486919243779222812575883030227146230776387163986548886387995496434911161,1690929355325272775114281442707023249022250622460957877369913598687599786998177023825470179327]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 162537841856848716388632442902116918779775072540056615386255533529616256539369047647018959777937975080200747691259852508542551936656021957911951111040669581270031308939613804348072256049133654818749747242286766040452935940457223917529592214743622883351295477321943811434447830938567005441081333284040438658964086972314189939245287503467276364932460900522668133465897897528893866212103929671700483098733160566637084861183263543336459828635359874570964365387596068701669260823929838237483492109263170968208110974098084892350448337565803499620126255839440088248112922174698230876988577861895904825317981773589471175172513874356507839746910244279854252805523722075703219802112377174264557200954939299144643517080258367400725147093200488717593361055399732908651544333323363506774572592539835823029944278630018931696294800025855889424760605597298695122275756729298532639008696793373372746528171033912874657224679049097082611252928520021878533011671296391592775415705316223582851324090485301045693715715369477785045347800334229576956828259296716943824597201213443766578972236630495426398387704938803454369711988941771193288893334513167851471425052395823185532635354350066255126047829537998634932030403135526869892520588320681123763266424374397211595986652311408480631885568010257576113742209769658869055434373717019188417197441000375384139890454473149915782906425746348218053977969347327395959440443540010137358714347200655702615570453586253042550331510605049106141519620124540067971021176807224129112092232806642527701778294136406791906578368947170608216563872916650986263083079238580318397042341341371514415400536241857362203290439983772750274605622361289130608777070625614139865839251693847239743936777619790361807175476299163808789089505018081156499796490960762471058742480086808170428564823372637190102954663780036368513567773320032247079090147531960799597651425966164327452010627749532387331538936339181844311591818764221760403532554317876703551554921779398740730300811925293649385575276546149798668185786738689948782467797438959896222090334413375117176753916424350838655506268547315155448918481438189300359718409003216171035581644708492929559975081450488779678678645774144578569801892090932340575062858873167083706274326862813460323106424361548101217602311395479200812560477987327875012652853037270596584408109133391122653717780489241400124963533469336867047186635934431394580605184319080726562510657711447954353471034529534094827218788670407544672888079740982929763757208061096419979332156348149178127141969608841459416760813729350055316642950220809317088761975003351691882073088976657491424047331283293698204389286543777401696634140939753933539708004907307137598367016883009461481939024914229724042581237718486310373063886700494362896951981318949257402096862323866775888281161450980220673124736495420873555118986295656784958772651124922241)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3723878399419406515654096603163,2297877871589615669211180845093,1862244444553102835293899584075640397416516,28558900509164714133691718383454277,121360287760384455311335310975367549847439177336175145077484694485699886775803528840890552,3367337155829680722555200915642,766334739058591863637252520679912258530940036696656074,1897325774849421204535796574860129896252196417069988022757443207533756385902086363,2060145021258005555851467180252,36454964027177931065567,696981374021505145368362236227499430136033,766323777662349509022188151624091960906973532580759800,8544942326663832436102294802489346775622235283986428171927964291545093917313324562913196400593158,36011737594704270477576,28558900489821163078004112812984585,19796830226070043692989594957924625,85080409416855611595542364773040048402,28558900489821163078004112812984595,1203363411144443282389293368076417704151321,294997528366613420162566429,8631781203356565153937626084782490309680453157890682308901,3723878398829110705291095984422,2535530924107241687664913041704,1257898213499792208667982186798,3289417931020995034195080124805658079728657067536363430551834138855864,26946911763333222882772770979853357833371035069521920110986668318898342346,121360227089035037837284360465001213320993712055449192763379287224576609710128497848371683,231611125453874586608326900606023587782970152192166091962858285786289219881471]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 15984532974010440495322030865107826852624208376238314309399081983981474433432848244312022094481198573608135692385986913325811871732928879079452035393025068774408347151751009620461666568696487788495859525255790393650715100204944523379322039163996226687482852744875191807191588671668722292684361694081763396659026013252556856681285544461771966130841897048759631491637215233170237327405107006104205018655783359893398802221111630220876731458591648622352049744172464704043872698356032686894939350578989310569819640366158572554938204106913623795382390428018741576308443771529941199399082348336416953175589993980587133947107226849509184949806981841634055292368952368796057161269892344862266674662162990134786280395590017767388175835640379405960702805641007583724278435725811442021557542825723004686612298307970640299888854567344552423643642413268905222368548278348476957932289184922380715371840293518520780530281946837343683013958886793202088375713440548214028055544290191847456419418321432934883066985062980283549623462776611814205946572151500774534720720705629267667592965602808565515100022276606230663698463705440844117649892721749629175789806337828920087376676420253270748479430581442726717728714234667801166729776654003445458055987877339332961439102241157262820260601639319879617256988599838751161493205169834407678546549435011884796808202907016768934815875463491522581394302396483226057382171820069017788268254780874247417297797753732471913143406913047734171280094555852241579572474397593208356735791687773303912796558315730827646386082843277924054783490478005252324171176597661860142513368076049878303865734749080283926470773528638794413288922983723218563553634583093778416490219946897885796771812708008564922191912126744624524948149592247398732215811589465107740415539287393924494485769295611988961984661043877045110696561390364767977676497261325203378658137390448742099932022629122380396932995123472293913546980723461121164303217416154018201620622854174370306536808355065136316857061512593291073914620246911036987184461861938131725561431591952802147582370380530421647459066943167445629208080607736303613976983199566907066481706055207383484492709191732021794997952332151979282527274875889404898848558327086832782522321461363856960831984607034602652878251151005292305975618518335879645807376346993817182353861858074993459599181866626486522984444289272219633241222715922303578013397263251602294958274182440873650542780199332642424404587704520295253934074911109251438407686494504772818358036270620234979095864329128302998863269609674761429417223168406589040645049742879294657843277814441937126302465751143182860939661686937333647810870362396069823103061345639356846065474235713976993328510472496685205764838109468166078538220594102340447854091313180860674077020371944756254034256880969471288166101569254588509837740421802963039820450825766405362621493361713941109893537228414137769511371149181)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [83086648750906405624236197271744301578,309521022117588448206277131,295012730825764712262683148,20771663611646397596335467165927990,229723652836768020453739067,227304325025605711818476092,309520136601788924071299651,3289417930216839442089924815767949477096509128657100002931090169154196,267203747914057069894879894,2265004514635143648297930482963120938240683,2436553755900015486608018262760,220749101003462791848678894351049147332763467728080702632866151063050483289080,1531972412305220739881160644857726479107524881216864230140635432997153843181208685472672795646,170159196399411351395590548708766206975]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1192754684828593595597707802269935210737473982852003690730232514129319501625263617988201338976893814632320874761410724657447383291340803172485581727832782490142056569086547253231109465727675167879728995290884947210953721598239083177190645198279456224759593738969219979204454349739455063165585211011099851051343007168746135977485427472137599902347019673832776609584125231628318879954720685279616982598935903194592856112782826187334067508550655698407393383214005329242268365452153931693372206806641778749077955118342477520146745627338411344687837264750824425215876609975664125878962782175103786927594609664869896793589546326563035505743015526198361454834549482604669426356604280335421592241399503385630692294966460709255349297683684362367688561143264717439428362106231711161315622455770137276418510878288548758767456383861884787928639872229087813989624685880931508821392186010742487869323398733490463992156140530443639366745217669764732989727461131985389800746829410878518282788654809391515624603624747846000179729399335287221580864209461929703359150929024599001335729079714651334360486709386992112046485532325435710978088961000444757022406790156522432587719203065000998013569853526733307408486168076255060118396187021737497678202682328280366013016462192818275840154858730675445013285921848844139498401083766362904595672646191033770465453718678113327743912818080379355674656841514307087623319356114212824013272274726532584602091150461409398007399141771528900386680255790045409870247037971670048354796363874450929965655622550474477232464069582910076189074840120860228482665027991954770784096942791556027887138585519446769164767658410352457175477828217917606856142486603443138176215783777189391478532554460365713934566214743115645173554362216902760127451316116338022681188586373922739197739350315965693119492306446961601997035469598672523672202343793271525358652666523599279692954191131208701849824871309314733728968989557576590521822300031742367944467138167313329973496902424363687203547566359628528753275600767444230818216258547862356826649546632365929079217741079183390628918877010071998475219880469783646566817584522778754317133776528588887135074206767678031150782179503601163408683266077568481765748342699549954172754699672003872524692623259066446559350501091120359869974705533658277443884559235319185874618518654195812414329495031537078744658147800420506579352574051580864088567642412852823056918090752772553170271097284533867663275072084442738289620539697701485618258258301549599103737324755816133125679480009581889603853640164595467295935152956515794889841715978600682087976475440103745192544043694804982158710615562530122162590581677806174932657518180703371706501580945600615030551432974601465850991333678293973204586253744792486195001087301076054541131454025541025172758597740912863338150851255388629647052482962828901163274189)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11419184925000570179506708031067646754269449219,285334240286808576361909268,215211524946524076824611945,2416686261009979758746025741445,4305947072536497286,309521022045592425207647371,295000774993570393043651914,20771663611646398244932978344480075,696978714916476474264982386881187235286453,26946911786363255546670345170343528302253528239226786486595526151169789435,93547078084425386124579238983620977641053162786303]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1247983694447048027889713120707512329591406971093751897654373059650088432851010717368953542115343486909298859772313625663202431105275608831626002565626544531123119213846854334907611440877790338682327845417116038868816607172771596971504975088827317985144552208177195118816823708134821337799542741626392726035980712367777065684192678181665119052006434380074364011980072481369482938677995271634842342679957686707320532235634326834929391378409934970814600110519771398210521679444267334554263077421142760640182989331537397599253433465495398362953906064973484913668570576443103214545735006564146772006620501372311046984480660088319111346622899969343174984207277605541677322248449869082474346531991458341705127649705673985063219276993810837744467386424621655766758298636068357758382194529969077999843315749463540383736489775167821675306130662988418080433436721273891705875802367722230620831980523518493559517535975019906038612889943826476059244359420741389886668786564633579267164998364662218626078228853319503807906045046851642839879946061544256444505688548313431967218647646212953143820313906142132292309193403891379678573154328305095989546802405282400396783108433810120211036593143450810726200339223958705966542587232609172792819071705151560575386244464727565227326175555458755859744163686883295496038538176383708164627238055321981835049987319608933248014103081862903740003050112788423566592192381190514040863836525365626131291338712071147952123159890369093655069354783001722916009839445195290567532873817088391418432148750992979537803157095141252649610732898100356647479390227539833862642820676556417412386424207577213978286201234851118475294136006725102497198777641138221349046406003737282650537829311388602819094697070814772976492398664877640981121570190858954388563642248106545390377133031309155975011086422608104574546441254389697133862616490219798633568548331154822662741588329942170413363203973856688891295702243673238536398961425222536432549247346929996435388041857419911070115467922853253846139364327064825218293718919935728289824658676807048892115046794881306434991465913331687689954292536678810661676869714546683620206186860218530226995913584216703698239749884614356250993115064170561751709344046800017278686791620894800103820742935391704307889605003055596058325472204692255472218649234864445493368934897518229915234742154980234217750095388054607671592486332757536058333139849458865774572213668123205720268003342085162744130174730594856582613793910828946969255095680756755272963440208919454738551865251896396962196138417396815453018469986235943470026271653646424133847258338178401232172339568477805507198056709730078254982804102158993408089131068382241155666494614477125521231221921754785653449099446377383262801864139293351819058272263836302734416165344205266363221910969837866006062994082462583407116679577421623198727412221)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [85080896402660028639841881043818794498,3525789856442185996880531574276,114633657861,2436519902286258062873483038215,297427631382437072156184073,30505962323187913631267886192152076,3289417930216741356388267763132674267136762098874156770199901766569485,85080409446566175342656931329540640270,2476175091301586310109243395599,2535598632218290407782499503635,170160981231626453225118959927917792853,696982703249649489134168797501668012838513,250273620558495683493514943,2535603467922793871793639018275,26946911776496657450752538977565351710734088725835474871279469200333688614,26946911736998118827034163905560637463311921289404261261058477531324632905,227297536119247087384547162,1624356273226471383263620124618,1465890275757773586184419430353,220749100801208883565253419819355428927316243682131245029697642454616413458386,160796579534406533843275735,121358284234823003246738540183978522723905264739537708230459532176340488993562759480627199]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 96590834750619516096595483581229756943111823304561540176324476804190480490022825919781012639149771641184465251624168838725192296255476774792937993779829713096563795396349510102850747531931934654821052585822042177489108001951057800342461843654082782227090590537753397641016999954929129484811693868532898719560393344651766948395388258415326463334203573428313247809846065207171532858412195462874387004549797103979091505841292986520193557073515553888580012484582366386157448224909821263164495182624070472206007462160329123937928641305303286272077249771850096014766455203482925995897950663833836402692387236880415746703328240299239042653045830194009961975185871333908607790324339595823558467734708688065670090380422784210190773363961559180713964510306772174294794410972917340747313921332273599409112967777149403543801690965173247692976218377286582422372680801222162974331370987747912718756726876539123040220590360358844018153458058618123954476210892002348226446376669959032931696308087289646826703469894200325191167859046046364863442517800844979665154706969088209181984750162252807367921370426630612475777082109829364847865157287519003346110707779047699152201160446323516535704254177652957184909939604488739422634868304406708620381459815015441290829993558876902440864664062307687584568765707622955425467801077205704535679511238222322718910906223534909577190059231133333502038193530715813504354789665753198846321973042547742673509717268497765486917102578994507004302883528426936869828690744415799145333404550315617147945177783550731093044688526450603373345839992107356951349331235924032540430202503359339350976294194556061312961926239637005461552523695201475578562783996021086132421361584849188595343392045793782014474002994318926360285471255359867426528169116079061624465690483762374550892018173336619858795208944369579267754023534737945599295505263037655139925306914597911988638365084225631787163622298067150844482988576023032762204110546581003503445701173606492155134716678637072998586077073980225686845214097334616103174626848771754041912030117293234987519841959744069554051830493475050049610998990113606256888069582888262234272224480197615721945547861258699633631968172987826850021603193469531571846115578258431175538830662311762346004792755841725471095723108104719228019772894804614293254482483937162319575224846011387176436881554001604523978522335065676470678110642474699499831600082869397838393964230224809462799042589293906516424644423084734784264565702312127353342077140017660449752230684025307871705804236065295384306434958250478091817507896285480249640519518457939082019880099049114130745270433058391887017441254249674494873898037599591698838151079951906961883671185622079616072085115260306220943933885435168081645639672840965278526205769113395515127524585412356695331015816864641604644619930523578518715806694050124192159375174871548511741993856860126141407998461362473865906757383432136038294973830488859363522083731394988893920575364070)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [26946911684336348709600664090637226754153511060847885850305682129245589510,58656377540509838751708906903139019266515485117403731002019860,76734724026360939554573427816699901511534134448157,137392037848875990591483040489621365951628989714466,401540276106912462500777777073691862628177961413064347667309088809,401540274782836315192649803452080031170310826766473746100676808828,220749100976494617457874407960305179268955988229500862370090214525645070160066,28558900489821163023960917284540615,1862077030608663110708699844830,696982703574168036743981425088598631240034,220749101016942769802201106459487303371284498015969300249838222494995734483327,3783299521305122719465619837312,3289417930216741356388267629317312046044961758424900240547182379684228,33913100087572523981766689873875334,85080733846266708632088552369308717455,1808376635420367190824378115527998002941273676359914435370992839399210035173544339,27748544975168081707646068865159580,27748544975168081707646068865159582,8251972706159904779941908111781124901233643936,2367161405736433252528250474914,30506011840789780536712614140760484,18012364437589522808855196717830566,1290506929471498934744806764433229389156776,309521907597321788165476778,1677034467512700373543152785162905922916780,27586226269962689858565979925828016,1393958759547865181777098548338891479765432,49017299527127046188229529404787871258092620010222834154459599,10393154581407842615727195367982233233156133335,8251972704830270848738650541472343243308716505,3451274714274848866063779267397218330608957758528105715799184053260763,28272923431328422670279439790108832412678330396335163813944055093904429532,83086567383558113670699728135531581919,85080896432399607344208680686349734369,20771663609223527397759881367966178,20771663597138697861373962836726246,309521907597427358463644135,3763492480676610742041685414376,20771663611641675229852597520716265,28558900526089675536221329599484394,2535598632220308038011507200491,696978715322273232442685178436080498790893,3387157494051966757516339892718,17039163253214016248940709105919130666702754288,1181544793663738137769156596524914416603639,309512756606876443808944633,144231542195280534396027303168565629435,24989077542822864854470064651555325,4305962458181718527]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 30080836620045834714823292616026122463015559558866482118228594039015377565246713159151734456338156753314799558310941192236933016270307115044864898308535131492612749850251673626717534334548988300404473658229864501755174035121842883734028112366873625660173004153767724930282701121743993990286170738421034555668990436030516936549435109787076945821560642344121336353891276513761188175127852943730427680430317611347872293659012799593414107804218557443392188536873750101547252307994109566206438626446962824735787679586829016139248413409075740106561960802507488119948008444441630668321552879991778291790176200365101149911302700484636028372886870320158665221730931376923141812937515564815151719730929598650022669210943760148085236097236292643772682491198897421254275107166671134139436536693034322670995812722069579319021924910841482218739598018822655067063566437804580020481113759019475555259158993106219001114890538494467139324967264908436109417893055186016865441427540349460027224140246905217230999051074244699681559812097659376550407326043494157773085049393959162948295757968305666451120882725915691277304098353864917277680908592318569049726882969597093083948769924251766112897213213279704467450527358325445421618645402052841843693457669774970684291316426567065935064787458002479552821289027169493644947087486606404906985083693865730429040379558193962523093148748082372599036238639620310195877515257070534772982237601338186034849064307659481540660654139781502013007418633341638654134871826403349798453813948009883913268521911656237946371758965126448126133651943744090614339123128303406526818996841327974341263462769573343608861484661508130419279175722242338235980323000579145215131846091331942781975857389092044674909140055601273276981402182629566230527150448656897386722533874436958900746489853655758715349149148900719630695405195987869465392975939856576437629772308832127980614615075396649480726425020035709923608621766078369112966280769485858957961516404145628431072877637571958083227375790867082871639250598064458609543255101761431859911059637708091416429761021193523974346080922707643644400030854193839517448777138547610193954679866377154029021630636660913238842907145006971279887812725520477479462692163312623325645344813310126142932819918021556566847055567322981355630217107134988595248699470402621020017457517192297529929028556838671790080631049655706791849262354542647621904808957977215184081706170135871504390810801407268490196748481022987277324210233060384951459740371963580731503573534395056075599667331322468071755033247757095527538873554430813505812234070330613950777675990817027223620196333170920729178985883170071377714986353603110605836080830114262415474450573132119525283151938653961610045594586135244527466634444029977221172976782095091110293569893357233281757038770875949333013906250710984138498677395775024195992794200194956453438673140538313156154072472446464567416828650765592491617455983658699620869404149301737003559828348309252826195835356053884714824)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1393962748367875472442148667154574142263810,866419994677763,309521317301526822622417412,79291638120817755065834043360287882895715547533837,10142403245063541571758180453601809,28558900518836120690575755425927707,20771544740387521481586836091720221,28558900489821162807697973338231326,19482031696802539786783,1053679845579794683667122497654532707061088830813426211,2416724948111604731999782228517,5709671412660775642841675329738924394325791270,2535586541190810320817108832809,1257898213499503969488221262379,2535569614457565370476894114348,455783925712684010339979821,26946911732062409408823182937013411694476820291037369723659417841597698621,1584742191379025358923307438708,26946911738649449319421486104822163624106135620722657336509151433357611728,2060145019929353439854069306107,26946911732061605866229294858899960755524067820371656017966027180975084369,3289417936846145444633919873645270664465371502888275102629087341531993,401540275371326578430637861140092057893452368587371168303663371117,1897360154933021229441354390080881777422143239850515085165044370244164230486512535,189494967315809721647751215983496774482450808000992532309176339609711684139587533837587417,17039163276476479889332722964336480395108307956,1552342772251113240643776694537395531261405018392048380453448218895562351297932313716272288767]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3010704504690205915537798581392265857104116689725459640848498574747214961916845052897101805403533014689160299421381325706237687281439849339904128403658570404010073919858833346825374484642827702555617685807938332067020467210032183907843122629126700262014634308599138603672178452530141069824752686914247173410704526816232023705817364181771793993955749136949217176721860871252007348159707405006560800385548187539809672639073567682318432368658073547877794500248952283695751478612155481977858899678136910894650754248042762201062493083784151564207239289091158055883104393796818793215400189043410029077037956313396854924373788317782198460894725425942772601333147515658067171887585925260105363312349843369761702769967033104769135040756769240870425463370408061123444040586206750353724681513351829647939697354805250949923448724098518099234976525313560552693478455252814517294999322004006359929635421968571605875698188002193080160795033538778184162781486147102177645452521610503897746090202658748492938854515432298436195044863671462724925662814521549304070180582381971526427651779766836361482179403084539605969019404536697469601326875932589201251396137834817865527308587561137305891925439377557218035286449863833143292079531267721880041930836313065000850679676620580927449416650446917420380242343175688373052579959230864055765187329068538514531134965614511119551159310294521820697253877087153845738038161083577233146056644731882898956104830542740921754724271182583202437537601829293910349332146714163172346123551945999370763216832475893182637513071987993914328587519983066449054677026037790156859698972595657195746813986081238047608597596591498741519098373148106842097019472856250185375849906170247057051882351798467123868161709212954580686741645954362980208159390852626556852173108952576735864952550393753021323533203353275233506767026233455013470179710868502735984002563894567496417343864608066410928574349356527341767681246015408627054680134997449845064990387898930364385935131560673710555293666591080693076804918291550255215927411552027307332898855605496881056330718032091379229871473486535062316397675392476979830231860215005454399915085886757524029627862804762216700341926417246414273005225214493370168009976118778829237726306817558880515539449163656764158790915935729145974743699417398025698393992097465542552915876473968674026159854030746997872846638600838493193249020494595901504199192149311118170854343581132045424115601175147711253147761610159344728436811460086889669368520026298145507331649726382430989112215660584984485289669269405856588829130186791029017916930611296008497522368545766630277240880097786218477432092678324789612477854411695439740285164253238900273925455842644099031775746540674124758502768726811647004034786937708300519002432201498856250996041125285653059788707200392240448091232707365488708340403333891022701347452735358599611292801061611064270237306365678814266056236089894249709570606981293147301849282593793142532781657)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2535598632220019807639113585666,163514841252623290139991638827531555845,2535528504486714880661361873926,34388009956585592345694,30830520495764186554687263879353439,3289417936846145444633919873645268670461098725928440534454354609329258,10660888785588778901054776067967741510870914157,231611125817837157624661720287661300110064574293940819084378911498893879956704,3451240164504418286475506887108549209683077802115693005942394385093879,19960169128078940508553665413698912,1339510256959229231974047556741453926684001,220749101016942770003068358998705734560340583077517615435291590607305137608144,121358101664967304450548238846563629344607394555809976803018911654892541561855661356504536,26947410604633445004030898491354573333944564413157667579460541303659222492,25985004810154215353028643696294334002928783367288558101341154755191690091553293227487,7871833807130367711254305836082349952713258357896236320085879725328530494805989284525966412847023118493308415]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 68618532077064573914376075634614515721877155129903804206693591092275970538710302095431456469702023989840875994240361950030551507930313465857143810529002815647081995802186027409652785972811561954466179717390920803757805622264729784329432218917521230833979059472618115204286022708727117315390188837689122481582242788340240726735341583276099456356106112314180600002183378623669186925864607589575382532290107108555272377748653323350441558730966947485196618268659230601891885722673413751741347119657864424330366174726420394279606484982821649138641172140300896107863139790227354750980516739037057982106925484628214858126865424801509395744848419872740574335827772022710456460474371105493629305046765201929035799742879707423650054359541492772149436038135551912839526621512134339077301966089937909590053567577900638250318509598970201769320074839986729730554596360519224489776222686630699426574977306000810344693289461104044608602410255041344924675854614310813507235175294263048601236915681465221083096311688640692963870281377218767389177858175484933630918153593673745648114074455192214578983642810160137490857317235342057957483140112704555946838247666993842968221811946051579753599844610254889086454928018324267025755818018482810089259809274684587948649056790490786975476221916109924307366398734781285395146010269164909636846739513319179668103173106024998661991078562860291026744387760501351071781980749180029973254106315900903993754592089162002536976711807616266701123515356719802275686148883212034435869931433499848602073236168268509304573765478177769994729894565501795665587459412521449779600939270052291572875905169344099058223649284070470016671941186009621000283499538702247910359928454011337770334158386985831485429588900084036896148404967190247265271682108999205030315773822883201186649910876349818158878833727827861896302816361831755042062225941958221771023222586693562825539043923514346382970124578328596095447069175354118209518008096431027630053382514369410724182653297845532882567258642052579359945850066980801656213074762020937892756119139537664969344541328164620915913326040804717221689350981996637944956467424039134883576866264113278118307522809717529198269617102505695633695062661004319854542405232842714016048252800086573824028086414159256862035571875762871327429231469454659988703131362185456271562585885916532424127480315762951498449489614137991766197523929635906512757612027037448880098796432272460699310753889859446567069895843940095922399451343837711002464519046386025870231710673058848766611310353874873388294163767603647487419049005421836639595489782107889569549800006368651229117063319824743103905597845941674884447256976305756453109392575462302462807513688123687797814341663767049427121614366105648225764895216800579196701726006358739561069807793500289254982459225696543006758144084922216780882683750996428818047935260274674857619726086459186829676389)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [696981374021416008849682349984063517513254,28558900489821163078034899139024423,5709671416650406979207696902906889940396299957,220752635465950833451945439844383642833921896907151410504343863290608809826005,18824235340775347997534425465771740,1328605926900614766144972475396895982245606,265995558306801545015482104,220749100963016289628856406275858473440939553762090262764863555754416912357220,696981374021416008845697781199944704382824,11151712112845340789462122867077162191831750507,553780513980172233989037405746609256470256469055788977,220749100963016288824921505501940105457017570095255267511941962169876679645110,2416720115655295451241153583031,1808376635089029438055966512882749455532758132097300250036296583212096494391154645,1808376635089029438056770472315425380008038303720511149691593574276005270397540343,49016907283105141369451697441730410057929022946759555240318975]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 55277370106012384772552477200201477563012361497814114935988721248238596689899308738265832498659006045012204461378817354291790053773064648539003916550779664632874920397514791421583432195917859552801187005533924944429300492541005735646614285953340660665675315050666560058222504829086791193617399662979372947656396070371392071359579594434974095748045232503515671844649412896773541702661591135953904037255614000977263642752863638678838929177183251019344136446423409944295933532586377941152914672377279706920738448470035531173108849260391975228807868368400786504311987793243948048759057826037425666924615810895872263532653403058926265412964719167486703867719379118085136389815958467882501133138093640192862497953558701495934955726491682092792681072180070730251492912991713562803175254825248141916930012463699829004315216111517312366788852154898685132115044427544178445308605190447913618864509376919900546245878757973770395560512796130091977975062335333036231553990019444056437223509591161919517814225517212985032624736155727045248280087960409647635945405135844755774816708437447997634103661152068227711180979538399087280211593853338728990520835789327778903143977763328268122067624541189407588183065068019255518135522395263577047495223339818956348627272366124049895103895606048951997226818360362849856572957774856428113354292730840211569353369646839325342050696215490617911110682972340805331674556266552029182887812970678158659506872542763924987902858346287061241813826130777845136106384136311944209210423088858260155761371194101722868240269926092878899158212261540030782108499204622360954962828074947712329716021324405875165152738115038767709568939192060299304441523830442934131421664845993444906935959015480953744235045472615514924871625136852575857406988426159331377307806609159810045593219816626258835435740749437480126343228270954394450647929077433040115388301950299405160203526984846532799296594121552951788533379671092580000984663141004667574850597055524069138893511942984634450805551341051141332028806669706465243305861181073734325832549318230555975894123379602389818927576737414313233972847414492202067591644606424497875823048336529818383386268083445499132743360105269012259249520191951424043948407579454444739070323758977301364129511795324879057449924488592957791567414610961774775048553900430566512056179181180757961363208283298299663206977286766224028813962919745038963626499043597947918764682171567657167692068116544102323518134692916059191609627625582793440156721479804883736831991437197853961797772099168760930188100890912579954187989083063596730676598246809556625043782141701175852661322554419502403059160091546141668759851835785777676782265184190771095896693219622417631569123551104829299507219360063253516925505764239991989634782254377709478144724747960102350411446242778102947202666786632593218157067339083363441487757006717)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535598632220019807642335729801,3763491271455481050865130690760,3289417936846145444633919873645268670461098735599994719367173211838687,34977260815278487689441,295010368525626155699362018,3289475541557687078652391020056362785152854017257210385067286867826918,295012729708867590521968871,309519841453951931620284648,294996496537965968166377708,2535603466890064579184571406576,85080409585220295445897991634620668148,93547256452272025230042140412008119280048630716662,3451274713670751288027570990963854831458408090095729746438598880024823,35126762262324090001658,3733749273570877078898041575699,10571228424747354662625285058721382733783390487,14814458591125629064047729122471529793053498664151260902437745950381886246924153411950,170160981271255051037323932540065175925,730409567712768916040561104438254665990005277121862033,85080409535697858171204295729114798483,295010368525626155699165622,20771663601974991489778396503759287,231611788614692074133795846450181986408028635549208656285484414183549015218622,121360044778525580947201064983379111035342294360658279903328990862076787987129934987811327]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 74913057225452978220201363845413817233004965323611210181187546450768549928997859209695066911109500810488152776411341121089918678718909730344808304853413607227437415088073735032987849245854069305878480885106002862081588411355108978262791672996377865382935525805774142983161173812367652409205013133833607542124209974618752347253801711201354786520249019751835739351194508466832301746975701573260931377046357166578610442426280505740299406181464767237435031922824077037529427514744573005130480275957246747529853257816208099076557445235543949247349541628445234886617420669036650557082255403106584938551448157764746285206778045927693230371499189028940507814545047599961629654007895243064288144955250752926621188282473320402645640355897076649491244470320647308951615931669591915670270747143412431672380991186033697510593435452926181788949994963746812381601790759337326642479509404134885148121972995898542484444043767660569760169315170491011013321918461632224580451415356673189751609656527737725953267294562093697225743427419591055669706814555118984898363353438724794564737371041387138659996116102436480668437531913228328865736337529655322369479149339227258763939953556470892114266865570749789947346193891852280779416031477992981048532578616831226845110375107504812182448491352752875545885265141593655094931254510316314084335770615842431984058887632394374067864512483249811047734054124746574830551682804006004876966368202417023323018252405706916152243008125506682623474812043276885253363779215256488690353351546184834585912241486894674065557331238326476682200346966584837333422504225871635000790232511024505158169636561257979311768603948590678440068234775675256039053776635598456649937459361997325121896185746741265580024089440023904039601244674098395765560056452940022647135478760233162457078979396434449369455874633746869660192008074015743645191854172558040272066691011721001814866210475411276590762307556779858747142487739122602383914839684455334903534947375180262194968520344623613938938488674444346256379536734629236136006070430493520875475555368408454548603060009985565973154008264477049213930417393187129684937914992087519619649444745591084239079982711828386878031723482762884342889538055101186010833859364167400651591377885404820566757891158421103835796459916540787318001003573311559661813239996049878884906455874458172825510542562378303287552874134445539549262374828394242248690818738018450838618079162746738544332013243026595418134322551074976661876927450831995851742109596302658899540948003324481618076135579658575980515185300185412350598888223033799089403249612474674767629312528580539571102194463655822970644840596895351906750948655811625484252720270748893271104925958564823450101406248264600172736729469106285389355090077376177026954095566877054876485296260020160425115532807382805552631670551961930687427492115179493817038830230636122351878349300025094119836019655240)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [85080409535697858466352200908467624480,19797493838104496564069657558309456,121361258946601313547962226618709935455989203323012905084468027797597988485433177749740121,691534195747578101651667040046919189453576,220752635465944245607879174605715102834518637308623451806502746916707363085075,28884498559839123862979032716598063,231611125817828917244310900580682177413428948657124465902622016491274027555784,1808405589737015294580966283355953130825560679743233040700852921881100447232973823]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1640284020600308579479188914903231172692558886128420255291944863751714569318454213450438656622467778966475345508539041099732281844167353396719207833135656596000882749183782947044508246235080402396450606728052941762580097531743955374410601807850302246552265555731790687123869328056517002162042840153406380151525074426434584236416113493332576131040907832667700253720220542498578359679701551506373260662168994832413104982935732575972574369978338592596221395054219849393645553449319128391634021676161627607888046971807458580357997806268306055812635134152970061377233575917258056748401047423847021557007937746365118423723160431408934733099674070392990197152924347709641806345885773275225512054042512085165394690917293571424038466345689714108615625916290005068249213005825412049978515913230655087223794612173821762138072745486104942699242647745200566770422485987812713044970836565780333317137813912076442761203159096530370115833512804627762652851413174018740065069707107418247925006128852064496204240205331707348436611243093557619753038674369153899751349452652997221081672282187163466336098334149011737739794509583755387764828134714556770081339282276054823577808397193306553461585742968698456876787987374710423644920237141644273664917605316697344945532607887306875434212919153153342751129137963249049013393471085828348920301378306890623291680861434519110397309322778024116392501070846543079774313613166476132760287933494986136326175578663835977639682524667413690319769145194850669187745470610614069879345898351136907919785464401626525578105920978282636162610216915893948525356242394241004391183334733546348774372179001869175890817592536764943493756696272923411946360883496194421207422904121338135698905802925269538469118098056061092175867917815899029588094366051206568312573278847406143777251201565512292517889170110599676449980667363086661693164553762222390054621109699820707134218912555789301555589109851151410220551196553489210515399579746913408903402188025862274477628282384501671608823538995182325404280558516190344239550710646446852715890019584758005660858609737259823271290392558833846248094098850887592464271792623858442677383167946470674032965863986526873109042877312201356690480834380651752401251617919074018437961583594543041976248556499551088969187663359793882327974593632286923720010808333836722712028199877079964938569436544959776019527882902700300639231163816336200232101466155573923848047108350313873150932433436380900217381016107500143934608669261536470833119837488803172693831716623085482996601423191464714919768954374839392317626485040113417248608421260667952705921073869527915991689816342871118789757424221354121724406670425158338317493421454410870087977296208455554388701400497050749847209871167121042785192538212642541492286095801984450131821882062517815136283795295374507549835618561866090928061768510802576)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [26947343196526397168930563306361706888979325843337823706848475447768275971,1198462580962195445604309556229,766339125169239204992751858704702354905232522202602719,658865095573719212306296994030896693796065,20771534832029731627527569276624099,170161468306633891232992272972762733875,26946911740294953876742692146977132804004867855045646985307565852436356462,2030448966096610019133438319984,6277850113384979840490344642184207058169728918094546492791,309521021829408666232446331,20771534851374907582130056791612835,11419310148911515955226479741719239709822770603,1808376634646980672524013604293142609783151550642720855250103048703241534394752462,1808376634646926739466642844443904938513224050922569541099371042489640420385381880,1808376634646994152502168606761993654495486172929108964144565285775656431689031167]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 63220610176166406903726576311721450013928963656336876993336590767378208881386670717429290609652892259459432184390806446453778135745228853318745376421990771511988654765186703801627681387947433393897707843245129957592995341309431534982839331687436609962160786964447379136213620721242028139224293558697120619636762853716346682093848290305725205331946792701651165660912260616951621213004532783719058034626563704047522853938994296983269454399754841919479200127587648960681259962657668732775830647580777842282233838806144471387351603682020388956448047829814721366566480711121082335295719590546712138736052325532293592896925579333584903308561031345791418464238826760997208018015699727725583820391999480457615617580498194411601247787011384626149364689560402987956972266328610425659370781423971967119023513497071012617649454851476778636900468192512014765036789663448485939338587135682944369096135759590471043331155778055782716149949283250060760301508373279576583140286968880573679926931133162196729181126447586726027668577016062866867721810626969357430321867757034761220511131719610032164467330128906766513319337766045844754199065317312708759525624620985852295879250846292951758277455000764850315145845846521279291406801414570522285460720120539406603603284262784219762715475144814603051200295141590868365087330387821388728797703370931048111836136929534429511896273289849808585172960223430127788618350410841077143015960288648011035868916285523658927190709678112726230190721111559605563416014923327861773148323018120252705169881661896192741637159974664341959186055424339052149742202181753467019009896979445037919782931748146186794095914258794073021789106818740810266394232801406452036437282249112702410915942495469369964263638653819256166991061575804114393163485501881973123977981166221176668800318531273046176398037415516025394420093947679624137458574109290603204134127644150505888064020966157952423318490471099870175774068842718613337604787792969462823606343306915305259970821733097155824837996833421500361500181880055419113117620724127183395278743197879266874711513477504571408795153208706751831298822783199177834878079288958692868492869112227473615359082574833245958802048032411367582749297961384578519440749138412027055964759341977746546243159115899913776974548316919684735409477179906972146349370227044649586695220728018606351256153991377111613120859867831425257576834308783140024965091111572441885307376417867052303046903267207593970633257262427762118150990906229876977977366016506006163314876545088778796015098919250335664543130858533391803374981002486602289012199406183137793571019472429603210572470923375784371099908464582211431368103885979472545400452932459067296058742497865502965769176437679264588283387771709414367836650525580494663587752468647071633033613938043366675121012164342552805896492217516571183715538677103775818797788708696877657164)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [84415795379343029543531424819310288393,401546503850127252868371102232822260237905975620939913492590845574,20771604159091850724716283287854743,303476393019532904718556824,113022131866,401540274684672783458242775360304515880616382639711255416594128544,284130480582260752565329570,79292039670351588735838439290981634215997428522674,454574999820965605759803059,49016146812092384046141320903857241729780430359880461638327988,9244779440161534910760419624682398889352559214151657873089,309521022117447692461956803,680645159194544252935937494902690819137232,3451274720902021622852134961286028842548629918999824774029514841808594,233961733647573330970902385238375161559,28041825482103433354970,16815458861066192632015828911533701126926524128,2416724952245152637959419879139,2416720102963070828604433260262,309521021829217316310245095,164169799872778653235274473033784155896,10973295243604291867513019125582894642930573060,19797929651026763782930492106104582,2139341745502133229442694799116,11749069559071736835518102949501599390697024910165471154804636862580891800120957486974733086252844,17000161183610328490925563563482561231107907994469691683125603773926549391816083791665,236630168396481928782963299904695983929,401540274684660810105989700844398524250361285508140741742326865722,401540275199675093539072535065650589106167550869086750266028875579,3289417947293277970205438047026424482245244922754507797510988126117692,3289424530916410061400515560086714592421788658186854106933758303559485,3289417930216839442089924815767949477096469514575842870762293397184318,3289417930216839442089924815751614593688281985139598390096997879537471,3289424530916410061400515560086716586426110946703630992244139687829315,3289417947291733214700245231057199268441877411097420108475827055124292,3289424530917194782927250377136696392814272803926340434489532536479560,3289417947291242732317356664668022270678606124721188560797321818169161,401541080434132087573305122080897777395237873313824962023872945994,26946911745232271017731432923933065021899571048305245505711307378601123659,29156265986773558473725927917907680995615592055672427762859107188650336077,37783165745836175875918,26947599316020740221007801246744297283578831057454880579885592137253150543,295009779490841290212007760,295012141034357511824367441,294992658894565518375018326,36012007788691680157527,3723869933544035845960016650072,295006827147074182463676249,295010368921936332549578587,3723874771755891354516119674716,454574852319145377717313373,1808381164843933274074483497452876233090734846720590103088233703573500320010362722,411052636774753270959333219,1897358343031383293717919443268955424622931861967043035220376975340341930727202663,2416724938666709575084342140780,302267466641313578116734829,297431761831604795537121134,411049685295701477432811375,261150114426746624975331184,253904972629681872006569841,413471373767621662277951346,3723985993964926137249604329331,3723985993964836027870440349556,401540275199675093539072535065650589106167550869086750266028875637,3723985993964836091648558129014,3387146615047755792576671965047,401540274684660810105989700844398524250361285508140741742326865784,3763488853161210035830299451257,162183665838555650406405568459526922111,3367459261470054914375728947072,231611347037722318046353748865561529478171069022025744481857749423539054272385,3367459261469784698387616653186,25256504008144043723955280786694512845196278369633172456849528118819267294474405306243,28559781940611000341638938524409732,23123214749892437849155330336513925,28558890586300848794992708804435846,227316080436573298571631907603017949063,1524572014448781904819577396587118719557512,19960198763676741543545741379395465,20771386279225018552927245278470028,20771604146999492466574563649806221,26043852017422370708912691553787790,10385792185695836846416494389256079,85080409565396324542186070927821397904,16770857370669050137290785313487732704216407953,691530872677321210459296418401600739630994,85080734133484514815455886989712056211,80427462394501091991190860925938229140,249922448552422044208484159472370605973,696981373615817339213923635121848692039574,16771488995224119875918707318928756670702837655,9679046146374939158731400520604048405415124888,11419310151569972006240404144317350303599648665,401540274782836315193185032227210303518817507616168723997759463322,1897358339165623369403613797656904842051866286521743440721903430243194649365077937,26946952277301331133859540763548281179752363949671052797639991247090638776,3763488851832684163550658060217,34536322565486464950203,9946818448222453634569121529086078627112345538,658853794295781886709487523000013692657604,873017064447941,36011935808072316903366,295010368579662763821948871,2416727370096323444484454768584,220749101353979944121432763756513067316611754957361074442663486565983692677066,309521019667412536605335500,294999742732605970833006542,2416744295796136129417184698319,3050387024349236269296121995216,286547592640418585009414098,696941492394576843570999783915799811252179,1238086335987229891461845376981,1808409210449225529730082159984133660082677675029506121189923463736918659003998167,2535582907033158461037272195033,1267796893830773849479407362011,1198462580962231474401328521181,17606389428134829904078548920491999,14814458591126071112828072223824453086345869176430339340540642501756744334840393261025,186766919199930102154062224684907028450,658855788137775564083296878710604113174499,2069078968703216179617081740057383867670500,121360227051981573036445963294407583059984646636950477194608534951205957871916483520913382,10385792185696870026214208710008808,85080409377235487480055438725952233450,11419097784793466888600653375239019559299604460,2535598632218290407786259177453,27666464563740175296339029747851246,10973219020360998240373470658198802275475709938,186099627597115102067025209761282547699,28558900509164714133658722028543988,37130238590905752275373805271109290486754429283283856433037375312642177981648991163168499435994080230478998560767]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 105738597249395145982463254863151461844941453010484048532903716859841425632251965893704576011360090139498128515984764824936355380833881844902429897467203764356861524773508520772034359424889364856765933132078204584677719496458429922531905139973945054245869065160119004821101915921593003771722015358945281431498470188796024380906443774635547779551926112556799978880945974044672117371531788776120737620415615810956929873131783625287264003831526239896732212512570838704838255949163554749031299844361146187153911134183481642502940441677810084920415219137552109242986587274327332041663429939642400901231344422462169499820826815488969953027219003822680965157140677795983924398698794800128275716908969100460829281396325041861668093201028077635437047558864685613894358210817146125169325258964383537693447017411798560737623241946992152808843653662401220406905108451119823478246869217946765463251312280308058571428152252392369376749732044493457612473829897427175309627264603733362690317057534347418923076938845105800832655205022331471745955897498974067472568761648226900391483997546325522882841829853890276667012589918781620985578047442629081476464993914856098624292219777455234890616856842820449924723554501122272938686238916701929110266834517934812790150558326735634728781726248294373776876595911697503502465559376405098283783405616622128522234392788064600206026028139825404513223607403315329126684004949248725077643776390341911958891149454293507537073312367624592331894212890960780018803209914595873606776763076079648545303330061885132406932391696723666819404097189147469376963917716969770535563107164546203889021495032328912842654719623329546988052318335753236215246395858695938213247218014490862253515166350187668748055566371168337898134160452430562661142915483286444723082739279662217112148751908394559846341539761720681059305227597796671934932893012594309049463998749419914763369131669552296904305598766001768599484520286799277273548298871900787892766421394968039441905625859468469068882838901643413114724897372536833814178100027003726821466424359703348234730669303844597014407093197120447960156604275076635359678994509979860321489353913556603036003401221067887608888736491158214891552677827142178847487141966434445212646728049727126290924383345140791246513801773625794604794408557947842086105955226928745175202686412603783261373125540817195214880270616482897689264070603341860739353519527065922964656321637623513275367101495303183295977906628531263401742754858718706441324672780763954040754214279249465723348659485227529950277880753664866304485105070168104189538921020352498035063999707525311447422611696466349704821177859573329231069645485091280742661987031937387972980634825128676673038706101752460133261781367422663773196799309783613995538905973098357971304653312342372783423336659316223446481894858687495017611106731033492313810553278621167336785301366723976518415762104887839943481143058238483935274994361005321226437345586067768840943813503626051096891647330593941160371034405391291374369840567159375700407459104776005810305335953312384341454797466522663620668371972379894675776350969979199719041413999282205182502819628365433103108851442001861041529537578461571108531100528219143788346274273445008978817013797347285037673634127945441702357521055397528199899545276050112631162043420270182042567909718483635624900588724107509192130965545840413124)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [309521317301386068491067394,220749100976501202689979778309298996975921225832739084707822447257945240920067,155538499742175933069696183466681720853,231611125453869648287143756591509187122049527688589105094594991419413452185652,3387157493904302706545837006901,1808376634978480183330940972144346948401362019418834630315650206565408567189725244,20771604154251276929176833787715682,1344958095141238919487567035523473047609514,1808404685111412507612400850667664014135875052176178733784593923557382344665358566,1181545458845901028143657275266481913848051,84416120135581172561644279333299151092,282920816586862700989276405,19797771180192264253652718877040895,294999743326995349807456513,220749100787735497874779023927390776526381199633410038243204088796995878543690,83086567383558109981278849196071117217,2535524870329567509818879336867,84416120086069619604328332739973505446,33832327020620519832999479015530921,220749100963001479284175321889400854098929716620131200763567947201982922908149,3451274713670751288026109400112652104509709766589670277965647989596665,231611125386349642911869633983509787582789811738519065163392343558700352823804,5709682305021291062436871193845254757395980799]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2171262822879712367831168819565366982382252228095414536672740763316959441570157409073073884071781311369167448206908506757559119731446358082302959809332793155547494484506221332882543750241790127058876064206261412982685533667032826381956888664476062113640622308863290466956079814502628081385697560514615313916163004573308715649991407202304595087792808024631826111158999634298824264408166402839257516305246077347374787964528489517479377581953161023847195241972935278430294864974151378122004149435117484127511879445423656952492158225047946345496371401778102493420978042455147991380697234707381955087713756119895373550139064794873162189941907754947858421458170723793687242497419736577162854076341710739640642550896183336615488673585230290418533725669576385547165461229056095530604126957307430835662032427791143585716274289938755201923391202418672398741508685632260702721673465117998986456491282400935103265598177411921891901524421685891142495393424030734403991199555599275078348352010177197466349004681201816211823990644022862833124891792514765446807838136676851643469441412450422227332053004300436178128833838150599627118467796159368759504075322383316867836366428023944329436514212888927343918978189210855712868871822880840274742038508479719179555307604775252631416462761461453409111073585557774771003528384398728486247943882557423236195379894174236547576608192093555279440044871481114517879603956632302762324068053977916763753428250313794728693639963912664361944054257443500487011949280576593389219620104135799889677100629867497746238775734657298842915730275973450675204529098035808041429490892423759271852528791356137771216798648569958410879056310388016725713995339266377574719817855691051899035585891102391418874307378837630746022625528241285245302753834847352095997535614783865452848932854547187124905556329292051732103272219376769299020323598103241795652188521688238918452366598474343312075728969464322871973305571049018201581456282176242987309442984784341893461234304804354931537340304243347554048649645258262527306850475394939909969633023783485779307626553626698647066553591855611550653063787150486490380619386235416467321470244647160371108927225950930183918370656699322405795577400104176554433062383273672362448979652278207050232254950162117258554615301468288954886392654848148717541217151876605567104233526475088862848199316019933299143868063008031654792497348742356504803313892599766660268137948119001783218840001409392481014342853114651027758585367182165122389488394757171461624981432535611134239828379081956781805974584092133734044767057770526020493063226710056508939135050419812717707797006577823187359053607805579513810255559490206659678247323867126837605444517216461790917206049490473194686336734847331202400776016651816398079642752801124650333406111621179380791223817871717487500476763946575968311518062819165334706550591978635408383133020825857707218165332131426237449111183345870969209816438413737986878569811379566482328)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [26946911717252064727663966133971876249842407237937084477175542874093543969,26946911697506009451325218893841377081935509219337411425809231009376690815,2794052278218591132414970314683552831519602617551730955598372910943893901155918476,4129922732009881355041239884430,84416120086069619604310258960319701661,66718390190692011609739175365139985903837223985009203152473770781595296117197709116089059328523657898,295009041476857592047624974,2416686253040121592590672225045,26946911684340366152797013223512515961932007287580906203513643715533366063,220749100962968567585502369234833342119701479344063175289543114791584902046644,220749100572049340911818092212161623357916834576324581162704813815582553433037,220749100909048674251201089645499311945662217996788886444461969829377681548270,121360044778505676531592804094915057652880048796560970644625656480574575730322579921462271]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1887211615746126808330384289529092556341358240786930163333342222323778414361258498697837033252502671369210840520802184951736357766368527690538545907110540219345085623205020083751411194178687951292490600456155753177321493615167006830406810896612550192684280537540285783491410117208268945793933700620302850496588752916141902855387778040541834366286738396948877919905093777102045812181845581059996957354694799842165348572402051621988350911555677767625253844089311761209988316378418978524521548547815094166706878267765146923561821459481721091260176490891930658522620467222429253271514199016799245962828620916473048805686406917290895927223101646194827057739719389537078553736997340018923989027305221626061614854797847320520438111615406861549547383865427413544432813117160570447663765616379328496091057200768530755234364678966547152160039096501245230884601034892873152217843349709862078725065086056389782630104873996831571421572425561496165035482632089366424035570360934104463492601532367994293861923739202555312269578407941655963094493768892937038358500023212314778399100819223602765190848632456238646626240948061625300981965020743645855765224519374403656342876554512257423168126339127099504756622026152512842925280467540862806425628072098654612209506433546646543017426900200819608136568252820012168294116139566307493277937047020455662728454190576119565558489679793559420531488364906116530697468903865147415102043498572374273201332899369160265802969443611384764350513633275100616095654181861193864292339120977464867993600298448018400813630331948570057977004484311243439597685615156760309018819000338135540026980990685528425372271886661792203654347261938152645116142484406005756824135668729707070294367377832476530857589880329969995838111673047077455822766033413842985840516324840698443747934352263217972304352122440129880948209734068397993696067353677572906634359922648810072672300565956117723972627369170360469473218427501876082913082613084960290950906475534526194667318759346885145804237053009714527956850872737720038197914376650089589646734514486575741483827736272839394283989564941130023249953109577852887209822711887905518448339045827511572123269835836935655122519893291770217051369907511544191424806414875904863383198551646667050288529515072583762742430010156555313954474192228099405779377618763775334478474685791767524966969675430011650091556756935065860588360371712009576207381467887361970809461935007290472086098211518461486230115763715222193903597684909635156509369379246100602865400238612524987337827101014464001330848854670965000806623593781591812658457405224403813977003864245905017724123185171358232392613649815343614994531260470195982171427107528181698612061709746602524668948283206145790599180329556533363176860471180856515464319767589388779319531470297284197348821304024428210356082380274092375219690060093590095302640176)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1339496299578436233903888876517266375566373,85080896402647935396644543494769075302,525619979150479,43291042505000633110392307923851029122235463230677379427831956798991295632,2075214988233224344853540931817097482156776964533721952901746607842016749328688406,3289417930217329840663001900186289264736970084078503960570885331903790,220749100989982823335917707230686466398805046006522794470850807291573594121588,10571250204810975675878742802990241647868667258,220749101003408483568883218279358175895325694501612385617846489056258229167491,28640030157249989430477396732700039,14814584590113675302943448844838578749359837406915081429315992706088780600371929572746,1339510257932844314071214300037444623132045,220749101003462790843557972985215254275217410262345924729122875431523656820147,295010369642523277441131957,14814221397363206301987138195349410515507707827199652241904915589269187641147178509794,38482999006587492200249029604302565445051347705316015211871339648722057942110080005978388492890121528727067583999]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1441324891484426276549786287978922229672483200249931569614361072679200049380329274157558745832955838870686720794291473016186208467369000725426678372192176357112648455252792841506214555148378590536541254089633251616543342754204093015320099653529644090541598883324176366124924222015641353740267685747967738032373154938389635676628445984832688469441398152711987831087760300658665332064740583152480194947450656028521185752792676787068118174424085141624339459009180975885319587463245624377246304610805280268532219806978370055818596310982820839454689805757696556130573113936950559840071671067515965513667416115253157232415730046768969903655513950525701423573039547437179158397610712400239138235377145310277459873609413326605757291593337010726301315611690188699743274840237859444070167065673941427345645019616609934020753244275946639965520911659524091349348900845830316105216646922381551248298019609350170620960559600591060365994875174150176925757422896883994212036232848619158113031487895299951403660486133790079344322400710423017754484483367096344213544918760233245896512772976499723685645390609794019008956120804974774608393193439715712226951717798981995898085810002150107515014834697840068700325129975955261164008324483001246335691085116155221626701628397548105830557716934398887434067928648515644570023428813824211315612539173546982368651526562829594855865463614738340980297874286040629148761413778488995208263406320343908197249953614060977066584998802570752661495874528299441920968624663138594334504044750601093518981047574774102170944324251440058050141027336777835916174696265574745311454593511986683028304566496754896515853947761373302658191493361387674470450331095666352457528859982890952003019233034896299263217813162821552308630274205297026871689883562325784493385167368040716213759709149523754344653845716424579352978103351407079693202069403542734406688191528730414515851922455953431941679795237326306110025924308526332011814667766796129163905066163267520899032867149679323989695035669379597503395709381317737684333777543306618025562616609821091511725211629987703469473554350836544842815509874435835865085869653096638625003077043279627894941645843406196747568494930308605044150108327733778933125155971294313315739143753354449677674024039600228845655096530062035815347034680536690379708872321297137766169484416424902532316041232250061054326727611770224856774568308863316885616226352485203407750379706379393589305786339402469621146034766843402250404309008797216204352200497666517788491824135416160511924629357107675160860302156245712027462344845239937933085210441301005464257723821568597652183971295858019632776229840123105940854043986481045711163524721767009736963884845948592118083524541095912270031367499513820083789050215596815910699923038532337831689563606900871226400028445115307575732189222619543004510667640389132472825211545437284357344445)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [309521022099574049157309967,1385305822009137738049010658520673070091132289733586655560287237075296181473928187912361764409,20771604154251276929176823050299152,412262447948007033103247157,1808376635530781691892807444445137573104263333508860497390364895322515595493533533,1017766367095005093505966152298068630227190537221990350,401540274684660810105989700844398118522939840739500420788660889579,124969809334626825328578202993147977076418531878892,426769706041932910147037165,28272842459339561959930129729632886604510459640000872554533739546917890030,3289417930216839442089924815767949477096469514575842888776691906668527,26946911740289932195414245909431137955995924603133550927818956811639613424,14814221395554396956426183399117899787780643872797652750584252314475469472271878744063]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 423514031472657327190338513272625871839080182593084623069806922014140099726349630104629108358056728323593453869408260051081760767628403802689035305101970223015191726628316319357537193827869767863418342237565301869865758670613566699940071070480422002868969605926186409837460887172089034275249183616248005902719698916357982474190593848795590596103680754298411252268088607075540121446450258439346609098790469733549594138018108376728913647562996821281221189291738093023783284772715770347518460054505516137146582890343978353013582231707952650379913198176675832462297306645248259721039343516358305930291834252102733592940924456124145562457733025722707036664793391845200480981726194314369233716163448301515807178291735067759448491789418084120587366682750978222512465572584250076429839681727944947446928542769107691135108947742911395382313729007436102230281275838974758728193537137245922616742217951711767971978832850927318187035506311478496863477700563315936984692506178157060690238922570937324146868322069050451937635628255680001821699964642653257189809846789729806409608540414030713093322952521797250431316495498993943005317171865163657627250764611711877331036176636528308389767358444725098089581634966119140247917753431939149266034386821915465224592567914154605730194449549561305125856870021350259951403571686683791479655858603322778015910451696100124161924087269926449294502223276781637671080892722648084704581534008550150240894531377388083602128149413426627104448470856876426336665465318186477887379011559510283945624066401440824092990515209634460009616104749914308391627403584864497788461511603782382571674914135247326391046047026855630013986490651338979713946096682435586802318348211789182882788593998130773721342456035488781587139472612883549138634318410529151411461277574216759826075342612950482074887416223051848313479666675025553815801514746720555491844277214722103696590501030418443740586783051074485909433226926435260687168356745388834530940808942662860634467987054315642620509283526870807595535831615375395215823302636555032872851898244639310109283662253544620875939207514831615432195840368149230228376740864885208236843752361220248760336211204788433799693793702337815248590136226771164591086560683379813817921562322241572189417107860708246835142952311404315597586578094349983731734838865636432284051277358338819216755042801328539248309061564870800380578064520213732800491839150362743351501581664272997361028597956072919586681711241718569752152374925020529741431637885489940071143162693695302442460213904898789104989793065809890202221648896091534216071968410431457139801449074432475098132797083971170967656474073602689025447872274290950067222870095178651432390916109353963794910266199394172848404482336649963724402309119558463328557759037060983402226984086743220579389582809848103972420525925522138675539043094572065795708140761754796100349578835670858894282528)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [28558900518836120690606541751969995,93547256457698592356981539955834224057236826646748,10142403245063246333712832389966045,36012007784290412423566,27610274805098900918410507883763693510211117563850934045924761719718439323,401540274684672783458242775360304515831089109514129146000536136114,295010368435477202705607092,14814221394649329223967513199346829512395792270994052174154065007698471708530164787655,2436534405707068896059181263305,295012731402225464567687627,401547506739729134756361097937571050706109766013348402866093582797,2198847497065253061516075755982,121360044778505679181917334324482871758511956214346513254239821145019310718758632041114085,1248264169649083602389382559600372702324977192302438891,22728766788543378647533,294996200885657632695413230,137392037680082643750594525000140093831878730869237,14814221397363648283359382285274050338766253900023739329981075724085657691999139424761,9710915451734497311689302177461286321385815249651720120831]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 106449192814795414955784435926734402691139904949678893027995999677340133992247471081104250096400622079946388861322225208994105418103931291107191596216804565202145999457934537575599966223456931522834564898735614144727858051178588056861976825535556038824783384005519926169349281398985282447955811993118541786836728647188621382161885620587723140928423885664525152087400067464853192426978216083409395996833217568452412553484145644172075411926826440695080974315617455250122559755706916595295097011178925719725148873124201633003860007287234088835762378634059935628298225981098630454737583480615621660126214361468621901781994222388589604844409147811638714876204476351427462322179877115242998623143042095267099033266096101953047414041289585176701391575633171659512323708431180269359804176892782664938892481682917580861275996785653139854231123790079913038836236654199329143926284425551814067875296319988359242412401860169957929283252544332986940969404359949926605545169615774796430569284872567392846493274338738006319816757555259001143909313286880883147735224163160573143996437986438644802221239535273304175384852997786059925059134229719096560668816287185545268517204618996770121967504946549260953199990438411383581310808830379423294460846813418702867150067465607661582337009595828871130831192748505998299702875262460290136822894884053726572296930771909682109034874919849782839413128977139495939636840075146854438723979775934530734273877386066524554067931403405548419628040288171483536641043156345813259785380372313114228483567186238243783829671461735197157961365081978831754929051923205691005045454674080049598243112052065245052725140571884819398899722906761562939524616725143417619227944279670134799946175853765564021369531675700575902049156246823658883092384298837344200779788947097542274344085503198764373745948796893292329255752413427400553934362927078186315106543529437564746121547105229009094612582666961469693322793868589670549457078353093081477334741735152934091140892814561588749561932583526143329134797997047260738124619982327835908933058206347218701435021971135906563550738681398703166678960844625958829470472764680304388758401832635694427277813466256629657571953492167951462203875352724664358522627858499767611990160745889097944067933407656950405383966216293915835233582211826139596171736478643992984087451134823435256803111720209507548742519964220233642949374946747010614716331980829233643721876382663239586775549335665626721380266244044753056029756673345012815632293807955160929938095222538170889616232101508708877831866424057454897905738392718567917071161115592578902521148210461552220747443129035550148379978970229536168463482636047068992989836351384994969984576849312793433158815413068679877038805976797466335269865395665649619834288136401217613388008709497273930673464242573400649980970860904938361017891875333895907209021475708356815855549)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1214254436833060366877486708486755272649313,4463129911874487832894739084621588969969063030464640477799,696982703574168036743981461126198185716349,14814221395554396632900240170367838725037299812284874025292638988476520885776328059706,20771544752475597644929734483831645,401540275395834522769906308935519008531879853246703248489471962007,2476095290095274576570725329848,26946911690923991884123367171487392248620184088414046743984766285836086247,401540274684660810105989717179281526710469276836425145693988350953,220749100989982817510031698932231090928959855975698756771238878494115055954926,294996200885662033963150320,20771604043019327310904456864001011,6277832150430876276745770123600961868708724483912465279999]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 367583194890436460329567050972375765548007511245551158847921649283852512689878183283962068362470220977268291841438213024896466846537332493858982377246415622851498765946869175822034465864900678970352176838582981824909368944938394081792128804631845735932498183710531007224953023668462059457523621121720647900703972860361455746667163831437893344112127902691224687072465447000381898816801195531287881377205250345579542773082310699873345375653023701999332768907883157688836799452446928668641153480483747643103155857432121039716388993793230423620074712743224989578124242562579974582002804243150161982687106633798746046556534324248848950227350151283116288865622777083902879072436839451017813097424680373899553928001528695772773513272621504463397051690787379906093399391593171272818507582302516182958028404393944639375540741640351316624957083978797059246601111166098816537451846399862191483219239502588070611053409583215465231238813530153726824533398665161882960827253108098021018923035631494252521408214375801593274774075276271115795899222294116662068066608413110745505567284209847506939876817488987285782121227461354654564370432959729783249818243018196476850763563525684349132621337089986388487461024727511086812447146144693785793284228007816682225558695433207683713811220502866112648369987141966677227961569734233490205429276478009730600406035147030993704967086298054544117142007780029105997899425494568023396619774486579702693977071024868558355987900058925181546510262112818799225576603362961268322819340094376239411848145996056138105437062526597723345915455834437332561289946541960847933762045102155886578806937391108851978057437464539954313766099317490028322750387277278095632971003848088041202745743438590242891259614781553048382433592983344876009535021026072423599514663492907573070426855169561217984396358401892426969272452559676731985919197874822367241202900769750373644775662231729459185949223163754368354403883380921316976965123998615599272496960144085328251986227168132293811569677229287051551651656225701462743672396040058051948203587953031782832318004964421938778577492171785123958326083111293325090414278068662439518218761714749702064634710852377943770230180558927608629774586068981052173429274137583334804701159379591946885607822961948103280599087412949116306926506912995618431966040528626720806171527822145892481296830498221354967900922312912570263992346300220192697746913757383618237401453169849996898983849029037601339097144989126904792142358927293310907013770659240526328697749718330717033496026647912739439991398823713008557094581362925668246365632017559027933111055194995052794792745119347007392718111289927261512842378739943869223049605859912730112307940957416268615666835482749452496735654597209663199232441865004143369738536757044000935545948546393335228763596252324564182433157835337431877308765654165808628865793349496384647075929)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [401540274782836306423550765592180197671756179799207599616031091754,26947397170734238175405477880790620159520671471760388336443132380803656751,13738620298053406123488049383899975463304064051,401540274782836315924471068777426497576056781212853794501869268020,121360287701098905621829407401775771684251977838875211332736075083919127145226294941609015,26947329716554068616590013299823521912082942608826621923081347626122701881,5709671416650001142848735684060898821847706682,85080733846266708632088552369308888123,3367308141019678125708656045118,294995610878112840958045249,3289417934435738366272082207274144508960184684710886924568862843628610,249912469606897050685832703600873991237,3921930668718287733072125717574,1808376638954074844783907038426506318260800941848378238553303525180640540752243784,85080896432358496339493670092348058777,3289417930217403400448963462851490465394273298919170086093961445141845,152375997271616650682297675732467190718902040685940,213351479155282403686107757792408137081,26946911743586766460395260374171767634259342088635837770286827558918319494,26946911743580941309984821534422928021674605374201694784434364934890352017,220749101003454563321384371158392470704653354987061184231094200433711365123536,696982703249649478249851419846925911846356,19428497298896244810946691286265444391213627095915626880081674149157528952373047094761,2371642736681239090762520868562387560350346897259343674603615016645728120508673520,686239881930881893442386676782455884957425224500946929382842789375]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 5638063520900537560838487700252511145847824158998323219620306581440639764058458707496124170645135804470442404836293292939098709465661928924804191325144382187345170459845221416125540355946871049213442476220309479561859059280640503052955841846797616381990323721668740655811403288938330607198810991248470604851995278512083011892881997130156541283037163236773506445167588695577415574934343100366707441570099547623016888311082430374250726572343890070239244342113596017066176739811313290224110399600247496348665994633316919724056302743316102411697600622166108275984047680468957146463875470085307010123208735501780122110693325840323153774768197953459294399839296170051493690373707546692695158678385561065868298040388118449860846179581698101308580726775995934121782743508103666019039184834736308266716578069103245730942055511896837158826456816606374405551994467714413621472563556658731254531268342429194790591491321152854178540881543332889438104653123993606331866075861967072485045927493923622999009449267748850849779521801858103737480428324548462685095097265345394552094253813997615639091972783469576594940345414177980363260205826751422755425631777586880155776540000592206316340092296857159538964969850809352984963475365794920744738909443060922229541939061795626223807146915253903078918759487348683327679586947296434574805866330966264899825456295094826779550989752031208159543890053607112158777307647717589448833659597924470038155377634056469552373036180443771144676984989625575516359800947262668199822670718886663443819161492960650802175030303916064682329962454430521421516480556771930933580602731049598363341923641853753734555923309691657656312822887470300730663349317176469995617449731544297216629541129706850950798294160706484601796915297919673221147466861674474896754037080755124176650948500319961227763410792653124873570853636828175566593602603427170610637258951984090045639087771370678390164749420087184895199150174455612147264169222766579459551350451373849768387899265883658881964229731057176456404157427097261319303654713534380521114353132079036880093722083005593622208336093072443371877894960822453852381993360644128687255853740239784301377469971526146095033958770905278531205292819172122015532185805781304818099999557090262885217514457005733732415193263448753143958085960845426753677039460690098966094635457565437164835605237520045848780562420157908688485924114077997367939610764441885959434248458517246916048376328392657449359209040537021836138554795062508797804182417016355120484750839810137450523131348781629306640018515590572291481119951846954542678447541826458541759265646836643275664031767427354259508154562448730606916821739479531928533976164132707288576042589407499940748659822231897555856048303431644479224558125020965256034033395178560715198652594832651931032982218121194239726992978253288876771754383387067333967425177164446992459086529506678783441843337295144365233328521278870006501283199363528004242)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [19797790892935498496338101848927789,401540274684660810105989700844398118522939840591926465999961222739,1328606596707454247028109806216351746780794,696982703574168036743981425088598631247483,220749100989928514855867779830009701832085027401799013690867777226944085913254,461828554846790351815929512,14814480828641585278525336908518384508689006782513433528946507976852800032054111006448,231611125426909701419125861264468387592284635472306635356779044715460737527570,19797771157228872129283490658152211,220749100976494617457874404967149826015266811748354324967142608291290801401691,26946911743585762124192428119920955896564130247443992215709741262270000998,26946911743580137669338157969911933109576446206752476987447612805822705636,258607080620090052303454836322220715377908310554071761038945317775347721837843575030092840661422612506473265317388681180197842943]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 87348300076783838239265144844622872484334468855419037839902415990404971118360988684302957746732775118067127795545536991065815184705784497798334354321886070738066991810719971162846621228425063179803524578317320908004322501967839141812139524721282358043867009152190402843387012555057811160912387062661601055128298765506214097357105877360487680208590379180324324518270175471606234255156396617646721471342349816274857185967182336754528420060936713104406767171783363258518955906211614170844608613641710446344679407280147663343750770582605436708766140598857394697691299135910331939158186950826515972412278072989305856582033946684529083247634943973000478169976030037060444241850293843824658645291977472819368372163317663114160943054457321052060887556646515094297966268472473831418696916816933107332268821721972510232173340232727575143021241251248347286250734336746639991306482566653086578445263265070562247883999904017935655058078413811776657312176512772976388440415804516116617717947682514524703172239173182342870917164291975822735997330098956682157331157580040900980839008482390867035203259058497148407066968408792287829201718965187537455927045270753060414279934059589282620456233657424236753018834827636239360194633883150674793530405695567429633013256284468519702515901718614853283204997728184757623338333024161244753585892956409938493714964145781776951354045212379627537726700466863275531913229480566086040910181342159007919460935559436529843205701088300864625244867682048682119126364887328936293685045648035514309569200167275103860198395129329285816393485261188896383778867618414570689421930823882758751361620463892075069990347924229767792997934737605188555602349271292695496346361261648850454673094076426825386318770155922061583534900806330678724404815290419654652042262955973387008146342604637148294700651403449078441010618992922187721615377063640553208322115003099699426074441255875173075713349299037318301821532129189668845160813324588401109817972880459967301239284440691838503930951607608084206107091154702727362902300986494823197720536992773131354890847805707636519790783475431380548547964533897638355188850466541390558353217298594711057607801392013622320094227302389889039776632204386755827304328711227929655047280117669674742249769457563067317683952118302231562299991513336965360645011648304233822776264225702342308921158238869912704027481291660631460766277472121597107041595931554121584208957712405680075480371668315454971777592780034466584121410631620909033372939622119368739924714645214890734670600577165359348570671964393255099601526140775824396616933017399316397101328049014950892160968080383897848738186640426567108577765479675747651699372206195951680902531718202290366700853434330162672712525395823623017268343236818700263277415888566901975113087309046593343843047770281554462125797247828178920870155228856774481459512785597634368650828794760184464093)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [4288379048182891887777912221821,401540275567474023346885861071653875572714481811984015775525925357,1808408303614160686099053963193046850371044258495793849370867315599697052952850942,14814221398268274034473782777412577459460202677964418395081581525222125499716882297343]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2333218722892407104346078920409538579163765392067706496148457913684329094514625217334139054642049441166139113050681524572521142792453419524362806291369875979197752796446942182219848004222844359867416053487208360218380298884491544426568156573742732217778832054923361196369535394362376975397477616211005025125340618524348777742046026202740976378464002036507539366896516497664765367411340223008865959641971599192536008786464983267768153170368185901390745547914227165491093463560728252164568994750397408711523373270392485810496473837632998016321366159291337558632795191794718775070922693677087717180913936959411219075122333629604030055990237983011337105267437438850667887301833197345335263992223616558948163308108503129137706848996690889974430296979155688171552769628420432289056452067326951678916145584176716337836465183472257175142906012950319163925432722284039754629680816098339476558993890728800564345043064777632612283156701631619219897166865966239924969205383872621341957221175592879280405324183565120762086514775089576997680958562016490647681197477824810467542009083590414509341874657076137790288937386933863137608867120892727885714074807992520491754610454073766109591875504847403420277002381301132990224481020435090967494731318235473732199169573158408670601128678028105696710189302430455965025490038257085985488008710107437638263952062555758433301241532060802905819685769136936927766394588235672825123381391750131739599449680984829483375022365343884201579246678051175695525261933135342325299176874915257442617962523860280604280488022468576816488224621498142531059421304536886750530831207383608060696579685616292862118246739066741831060389129393700936712890808405380048388078584244912414998328348071560309145797081572108386239696812390461190156818091300234113060384567235180789128939087726600314040712678081805049628852067961822531954769868043342662181001116198017193446180421732693751114138207782978152496059469225939015752721020732152285173224751048387304540358900503304556995110927785981277798858575695843425952715208735177702558255795850997298975688228485325841354692789346937513551606788436315044939432078604397052999387690790224066061351867260569794242713356081308970120338998529550981114084673705552864064024241841561367488592545721006898760784993490290767077560834525230747554360509906509848669694068093099443620477274702728969318063774197623636056729604878367366620780461450663848453044852150502314265930261876580037143524266626179345248062495196008490727891961131928104988907495558877047328383536764123235260897785135772914589247776255908134839095320378835393426021954705903249055767785786012080651416670367087637168658770300292768240088520554799038160192225728247167747674869919682756542903965247241222927280363043526326181391788903678982902410806053930674206676258578769442249053404616)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [49016146812092384046141320903857192202507304759756647070856020,49016146812092384046141320903857192202507304741737850514862933,49016146812093845636992526289099672342662244813732067555046230,49016146898905581392810828727480347721176739898274804675277655,49016146824076697561468599315451684286103049291891058474906456,49016146910878202805825585433404933870788530395296204067337160,26946911741934633161056809235465407397144818890760609710950898763873809407]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 54684923899157706949061179546070121648447534869338774963236057254945971047314705426080877630147824135466528584502462527750559707297287774342632980876972591431955192549324708014347648775185406518860248823743651625108881991907065420356859173510006761269467336322822100292476155394138640719892080829540224571216483271377559920757787612681600530497165483670244672155510301976987150854322024242550923613002424039875552810141220414340570187364538990634120494029729408090749154190945357613661066346743643850219239138023800018397487522847738719569543664777561066280286806028912739524219437160071455740721234970723849899180639857726875234101809450339277658141745635439314565286479209815122016002939451530495848126436403966835320320241471593008605145680402602144951220389046449423090710036074747460324742641207194131757695979736752078179200869218249497934122859600751554233169569833049125587298125571382440662889320043819845061499266912832615173876611585646084772876115012675445044825084264831226239263287575071172634161674480135119183249942883524183967839001496839770245924048862557095550263820812762047220105580094160358802351743902639377055221813489062030521279518426357052766188646623355789181300044931547870923965708170160181994431280755915617568744530617307805650349798300579627635296707107449752674588326452322298142509388379741053896125054872870670125340451942578373505000488232714939175679008833281397686628353787210183641164883360428614440241261028898869092962032689039269400307522226740731949844077865337091725023250135918175308802900954168791366656776183276373776554646727884901927030059827140649396958326830386305675863917009251767743631712930567443887962589302750391870509685875577598545071497998317881646138045762693911897491643100482384593607127085772585594968807408907819786564956364238123901456808601288262211378256412589374182614896789469621373612219673936805035711846094059881558073571032146355784811312983266124929455698989873565248974766986855222919803315786349536717259267966310579817561870459996009631527894069068039285991880161704580199111606670891427395922010726352963354904577666143202528916461465515419133823655924964565126756197607028069931926744647947790581562778015620808395913987158625186784302476828184499882109482578048911311408614289094510738793834339328751461190522592408318386157903079689027055686055276142156268321542971784999119491587551637041360743613158057441976500650545410278797495805164014744744282110602525487260204921218081534709010547787050298027594756165447873314977669034071873523336218894570498158942692357725194380277617768136570845619485998534480353977278530123600093736887732680561124298579583756523590691755982556871103764671268941712410160716226190418992283615291960588885598506528911820212435574319151566103585341489721613550858096057173621539558381982828)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [5983416358897996099382485461896629907532629973354791990493]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 222 s50 29696 (Replay.Compact.unpack 222 29696 5603774040567065608866654029291718725049465530892746635280258846766353041661471978733071158700445209136863558212629035990706921515823071084762456300706303344064814655884235081581298531278946311071412921309864864414246037345894440270480872816119039204175396431993529438443301065258050874283843647236930694542242824996681657466829619257362196421719730561515861250282087718965522992385012811254580541977176692464467732528772211034309519951376003790906897197284062611148935307028764144748627318352831682765689636430468530918961295036647620786726861287473029367545085060359333746980703060690486729333265696898343538487462537563466481483752827088801118685486540373957115147423919407095127398473473253649443226467151401596033834844503010449892080054491785290069469469781986631627280026142514014006529276742147000917315057449656786433542655324096025070214815389403931575142770561697924366171818096604617328668840347885613756095091207704350092180181621474581816661215494257695077073555337308737694298780577855682242435746225288230266191058538679358652945828703684561473637125729532782923937216867957589074133029241697936714070063070108953620769136358670563095530447638405452742898394975715703966510468441)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149322372617319595139720706847223771557364400786498480508928 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29917
  rw [show get s51 29917 = 28269553036454149322372617319595139720706847223771557364400786498480508928 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 24 = true := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 92 = true := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553036454149322372617319595139720706847223771557364400786498480508928 : Nat).testBit i → i=12 ∨ i=18 ∨ i=27 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 ∨ i=185 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149322372617319595139720706847223771557364400786498480508928 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149322372617319595139720706847223771557364400786498480508928 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149322372617319595139720706847223771557364400786498480508928 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=27 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 ∨ i.val=185 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
