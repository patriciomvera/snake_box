import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,332092513292300,340888606314509,393665164447758,340889143185423,393665701318672,464034445496337,393666775060498,464035519238163,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,230912744001563,230908447985692,406864673280029,371679226531870,512417789546527,406866820894752,389272486318113,406864672362530,512422084644899,512417788629028,389274098044965,420060960624678,389274097127463,525614076891176,420060423622697,384874976874538,525613539889195,420060422705196,525617834987565,525613538971694,406868431835183,420063108370480,406868430917681,543208410681394,420062571368499,402469310664756,420062570450997,55572860982,58794086455,63089053752,58794151993,63089119290,63089512507,282920816622902522117689404,239718501879869,239714204815422,459650896138303,486040249208896,521224621297729,486039175204930,521223547293763,450852653797444,521227842523205,521223545458758,178142092431431,459651433074760,490438295785545,525622667874378,459651431239755,490437758652492,525622130741325,455251237245006,525626425970767,490437756817488,490441517404241,486042931925074,490440978436179,512434434576468,525629111111765,543221297156182,512434433658967,525628574109784,525630184984665,521231601340506,521231599505499,525629647851612,525629646016605,516831405510750,31947657311,33021399136,31409672289,31408623714,33021464675,31947067492,31946543205,31945494630,33020809319,33020285032,33019236457,26577834090,26576785515,22281818220,3664450022650534889795930886253,66311589998,67385331823,65774129264,65773604977,65772556402,67385397363,66311000180,66310475893,66309427318,67384742007,67384217720,67383169145,60941766778,60940718203,56645750908,302267762492004626020765821,274910391472254,266113224183935,266113222611072,274909317206145,274909315633282,257312834621571,556419732115588,547622564302981,547622563254406,556418657849479,556418657325192,556418656276617,538822176313482,538817880297611,279308438048908,266113760596109,279307900129422,560817778692239,547623101763728,547623101239441,547623100190866,560817241297043,560817240772756,560817239724181,279309511921814,274910926442647,279308972953752,270508584964249,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,3723878398533908750322635640994,398064284766376,398065358508206,25962752079892577304330685226324144,468440545136822,3723985993964926170235758448824,454574999821002989960433850,468433028944064,1065642236347990152514114200396318167979369070098288846,3763492480381300689685440237775,16950504684325989337030410764894259761806741714,36011917996005155180758,28883389355891336869634975299932375,345287726633181,111413072094,102286266591,3773396000105323967916475683040,36750057930947762262244,113023029477,102285611238,112484978919,86176993512,696956778759917285346620280948422588240106,113558720747,468434102685937,111950074098,102285480179,109798592756,696981374102783361978077160749058582122743,101212262702,3733781917667420008022474756399,28884102420234740509192335382581555,32470161148251430588725,637611153198628654787030701338963700909798431331979643,295005647095979992025796988,696981373615926283982748220930853237166462,5223346499117135216590079530153562083461383713442724057515,1938453072505124126963317885607733932200365,277153449228916991009379161167478526384,250568889313218673551303019961871634865,8411361651998034496130568504434967558105493493616223754498315510268946062378761216419440500937215]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3858902813534762306003519730573207798034578595358431703719914680439499120158010764810008465568794200527912630732610555935299410326031706404712302431448177820364274381101073418910552249030611417664262627239076022633307958262871090516655453770706402357400905186929402598311726109362378486303030610936201856559909791616242598223642828544268766187944232005623913743161696271874456425853620279680126792112109883284611003554640309102400106139399167670851465952685198182543166937984327470392580250797287374736086093111592240777777446857118516100686338370881399523141459964926917212769670535285032724072969603445998475192638299185783765200921983309514700278765892044441732138635092391153430471928282268579386008077911457870027688880665575740320635562419584501930680642467790504390779613270020598601656260124198953019235016648538740453345443969237781774949959909835652830892404437439736285751433235419181670035952280399306114725452031067931726436878009614840132926576740860938767728428955187049942536162873069533927919260285582467119390086857822068014397852637027427207694166616157101237310698545883798890647940713427502158928781368317644308468198211069614362611518091492373309306644723759506309192568171895640488762356628241912003796963898657768623590015148721689842941890231066871776292602307587757348329192309182765368904051867480601107776701059970659746202317312916855346926627636920120574632698862366682249041733639492410573667943855145356877047884900766469369388156185985734238492557821774634073065020097913993810100153832497807106646650318497235669355990097455420162227360732379157341182702985143433283683081086677516445967040025535898624013344583639916614648565085729443231672903640223645747677680615775091561114554046408788278498245795990835945732398844251165867466319710052638530269584275582186758718361310039452635295572859413607838593147561504860887833679939804704420823296985405327598431306651848066156649723965048086158878307231852700321229698314521458455556380734546166901106735061933802903018237567293356648185512005099572367516965971951906642287726806095914620722060125446833207674611240587301753136489147955959112148916288479037961197405133251113346173438904599530485923147607653951696414342382771958718328755293309119063476812657925633771084118721641662679884039648444636604592540383670276298094690172887788944431555809670968366142625065590021604256296837840159769072174105857394435345295814002520960452663531233549317766649252164068323476166355748927478532986815574118281723061586912240248626251877653823746986670410320500994997786876712860986215410312644266959908837288860317220205611829384121040452408577558316767094611985240428119625809612434483583881681211465797111652364240727152494331268852773902441584151132638694551993819066107619257645082187702700973762926484672631735670273106346181603649038882478879360863854756423905355428417194448070386042464119333970350246974154053269148773221196604207637816544163716343306859575278288899923002126256708624342991523297128132331762268371944931067568519629410005392098629968397991596159149825682639796527622443845735490543479964988888395332039637481390291386161694407304450967422520893865848231877055516055851721598538502073445506662552370776537404073887506547410475167639993259714362145558198497684080491483754555034699765982330905579475959376318303512498380017130992733742525982580909310567035321644578063321367397823352122496782092478294086971916063067732354410672585239072322710466269571225727182282702813846912485648349941529592789076723971026398300935583716224466372912967097253890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641553938,236971304111765484544889363,3723878398533872666546276143636,3723878398533872686337485443605,30506576413988409151515739703448088,101210690074,33207976841616005435947,3723878398533818651938318455340,137390788881926944998404127661442994149247440425534,2828570663971066431,5296942202944944102021617623147914934811933379933765276243,112486027860,101211738709,3733781915305948501027127824982,11151728447728343269381988608708802159084147299,28558900489821458297997672529564260,3763492480381300689685441286757,2069153403848387370242970064074012760347238,110875087463,3496085338062165424393195033193,5709633288407771148861822819547954363815989867,30506893365331175986251955941642863,27747505066844585657975377033466480,3763492480381300689674971222641,189004444636018534504182868827741550903215866827934491915406866504885461012123926458569344,409051883999873,3763562598521722343127789736578,30831174205481346995383677681537668,637615539443058676635619632852488849553821069831279461,32470107067667943396199,30506011840789485334709264214954857,249913119525528898899851203316619187052,30506893262560675186628516106244975,3909592900726428537,111412286330,3773395996563080669823899800443,696981372966780231897218115868670190162813,696982703574168056091517517974264265315200,159525534553754731898718516881628861315,44196019548642054457669199801015182386298763492068473913185212,13600297969516504259112434406100780921245295664559246113241649715565928221083289261055]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 14191293285178087066148288057326516115067756904068055996160265825772008375022814497237556234082784275960915583420028827384026112058950967188177965010547829632750856105392406505786216091273798608227036261059124102522093727676752022946547620459920790559194531013678185963092486764232512926085807219629209446735792712500870738637987533169197324008991165798569731545971557901440013835822047626855087685293403544517184633728518031850257557452366941802793864753564489455568816178142477043610076378255914378001655591131503469241791310976158853844076588491019428288877599703130231333258124396166159841168725953066273779256126633543766907543427890985719102504583355035427767116580442741758956045839399877835698702684651400863823572123614510228742942620291706789744702501025958069567154508252159225838094239991725208121775816478674099426568196201007792838616226388539641565900729737236037600090166359037409403957716782930892523574067004256586165923279947619631212915726131950512856841273917667251258693987941237974084039220604586656664561630017784037113836021377367769742754743086787206942634681561622376763165775615497837919517702721130556397344993523029243679937479560248114970123684968387504415306875931901269767360774790012961171623517788084401691665994006378504078187303115652127651497298085533331648900666997775826307637475131323175078540319883035683643933576350723904768017490290416971524490381544597021617302505078804803335114022479685374358738087969483969030927544509232827139211575516565717628345692601204116647310486109858141768941605375442855315434758695867531462833337320248122390103935734996285005441842612489295140748146790866089036631615512786395219107218657456726622444349591934051452064743570357846268843462427882033339097676171590820773946380712947113986592997309598637637248205625580115532102675311543748254614856774708746639026388968134954314609221990190884063964511902249088187673313849100057642625785696135157825009545351241912519951601256779458855239186978988935234726321974021317817999952613062914320089623992509644754951940056708753916054412955716877382399515575480256170438227104137395625968195873434918960401507220422427159620318586367789630336093782225129219105476863350444851908951514448092757333445576661606686272315288872908079519441884018174475960673205154915067937288134212338187047423424778898799675582590837703019814578146002970405546312096099101304786971649258738374703204389258634187648697966633263390978713164283182785812004577567796982965430448794833651662710151944727648431704660822484580236838066965426623118021579070355108102389378972401547413040079680498283193879659145474186072844650541983219742488503371573608986674330981053294310680621013651682078975228793412870854226413813968929653881248398069028706313273959611570769416290738129699910338065388342193157394578324433070160111771194446213302292182023797135848647149263167600311951573508)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [637611154269124327970946327551919595373294012758758416,3763492480381300689683561157649,162183665868291610893845926274540934206,637613710915756868315705765772804802024067748473050288,10705577402895226992347561985749063910454367410,4179440331810156906986159477940,2228558062140731386156382590217,309521907741522755330184477,3763492480381354750475570648350,696980042846328713859728990309549167383918,2466237714718169757560147809647,42789630000853533793219478891716983663805884100302721124373933,637613710826493983867786713741817282785809022279718384,301055737060873274921719282,4558058480440710643,114097165812,25963990111823803076141878122157564,25475964348302474678460193371395583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7867118511628242261869575162437358002557463471498809411281067470554795693164689739333735828264840169222724444020000610848199857333889073864143528974918325939828199694285948515799857104859046642840591869037751463994717728074699451704191115078909816124492016981619247737721781140984694917318277690128888621790430377810677793235491326989278109135290752734500820478097575936626888597968666674234317259304695761212598742468745319627932318963201630786613845840860109534542115558769435917541911679877526312072666331864325891371912748855828706253952236133858231408069845407478910626802539464085481864258298134788473454392553503657947523992855256814690015281775385193443350621293944581498369912650401318622864752315693261621139644395133412683485352715338163295177851884971406060697761643635999196583159103328906278878232051509304500922056647197086165135790377648097048805532116798649257269274528781522388835534628511228170663218179275850381173128221161065172896241111175205290611516595112530691111527266994925244341229104641742132764386948636284955467308789826100668167633450829485973975728687953371489765996296146568182221846664166352846327411441721774500763849272714995503376206322090173077073400267537133957334143752489310105603903377636728648075170784609915264113396333397491992413736778836598837234899741443993132908429834103949438455336539106000763027572542500108897671166285354003700239724191792207229873950535841523577017978122639225114352510005017701591319163618249989103452414753444247197246511056382548812216384880556750581830126324060440101545704645948565950239413923932744264803457763271573000377132059801601228684574486569071932933183784234412464432992176596393942495752009982701864887913119885930663174124545493218406155770617426381628915784056887080510364835872567396795805483578576066987242136786404061253960173625160303317083407297782957828504228263273327793684032616608584689424679323991963943035539976915501344273936851953554492310022414081674083581725707557200346129165978433295915885125030980251500493158821437074233315810700853651126614903403701892002559468123402760248641567222631576253422052636110278853291147209898135081946544608950035045442741543267916218590137548558816337357196023290111888420793489070716748205039043507862376561390957548316278692289977469467969837858449142489004586596882889828142729174479830120374743472802663207011142957633611297738220297605162616939525192112387392518555473593808361025340817177607871301732134421576569592221907122078932875716435704945360970757377068174221483175332342544674253095797231252774595173302364120340717833124634189531288167291146026216119102542997275357446971435774740902581257897663291500518563084196751007000651625453397986134244518065016773505219899499900378015773548347735735019777331408305710053405266929652416664664577772881004)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3109858921857390249244942472704,2179001770663443881926211048995,2179001770368223919152820295205,9501184684432953236859976620677325956811036346,236611995357473429665866564333782472380,295005647204097169408267965,11285489340842026963529796316051827036395640582,33207976830610420045577,138853539469905245913234529062049234633521312438041,30506893365324092436534248543590176,3783299521305122734864689207073,567352831907621,39195907881,24795162540335207421738,29517817253581004347179,29517817271173190391596,29517817271175069603629,324003336069786156507731758,30107896891158669956911,30108185121534821668656,3711348765417248562,26861305980577678694195,31583672463447323907892,31584104822205959608117,31584104822205691008822,32173968282603196323639,32174472690159777060664,32174472690159508330297,33649960036470056163130,4143711926126647100,43978947499132458473278,4215751927441758016,4215778315720824642,4215778316257695556,129756600833861,402469848454982,411265941477191,398071264024392,411266478348105,411265403557706,27452034198080779261771,391704363136410020340701004,33650536567599693698893,3855534333513406287,4143764709665118033,4143782303461775187,4215848693592889173,200134472865622,472847183615831,481643276638040,468448598136665,226526510552922,508035851196251,516832481089372,4215875087778289502,20771713134087215073809799312283503,2047375332365407694500056957029581749098353,30506893365324092382458066592569205,4486062474086586230,26947666761975597808318836839916373819456742292734018261412946523590563759,2436561010782828160068721874869,3356918203198875970415986726152545875967096576683202121313248414406601,26947666766915526591425435128530134042578305294286789608172863872475928555,93547479530522019664624067250888598668719336364015,3763488852275532137509664200688,2069153403604909313644324564816465576990705,3356914905961772833100840480433191772168717003601224768343772746291193,2535609513438380711120368277498,2535609505025602480425011156988,2386981745581888718978682787839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 36283367701852586608239336171666248910524015519152056551411857144914320473221134757818499906315292515022425078398949078876657230448399190837732245636659970984053123442958150863086423548550160063794514062320872197311191174953933061902518362618850116280353143645234126794586707614363705474821483207099495934569062110052002923720707469913645787519288859184378798004119437558471758679276598763456741432922062685025659456695112141695764580700293044696231048541747748036189392997676893946871821480136248370583746402540861402233089849266378457162818680118859994388305105343509185084189588834364350351785354491631615000684855787503024756263092537363738916600779265971721188584931458817921709804600563584667806793630833392941998701319415680510833633892846659025421521114333354306625056216798054253395769240957381812925926703302196940570321164715268157350772536694326026215823792674556563223338801902468332989036905279433862273425104007479784027840241594623591229243192842896082699996367892009769912753646620699695281678169790410586160506918727075895833208599403719518954916799277727084665973059841618295102262855311216729435353157564600149603949578521051299695960436916567695412792022784880984189268774897785016649360658406896408102546721091831926180192925277169978898122302277051579300700183438854429117988982237921428925336087766142134466269055130483393928537593578443760765644759734582868372955687970924137117208888904837433707339581779383063317129180504980999731767513560265212800254146302971083226679187216209501734131412591236158154697595857099073522559164490665945655048567389253053816203926560325484741023615368722877366038616580732980329925641628912736027034750591539042152055099568050149333061442752408572007912710242450873126348966151192895698181065127572921193105007261686836201093108293494737092400114923778379906571047856010992022468405071474744829326323771125715629809271306972577217646547536539320889808799776982706847926595183953593692072423932744905719460600609275362079749734290456440995513463439276625882415557019162284865254814246742198304634544096897482909183371716146914687573262010117340913134420579980152535893642740730400700790483689526627526661582257854442062732376415306520550950998843782385427567389293487207986209586188757140824776820258643055221447080062674435284711041178536881314343885831467958242855392585581949836367505672874239335640140164183308202890338856191899213386155368317514732817900338063323275737458663163530931594136106651643132036086133359877126025206553842941074516275827941317027814858454349895810711486445150751869200192342493461327304072253133187147187555474779913572721212287659037698904608909292718942135212388577747810502842542021010925388306708418016354341137022443608398862589242489074956726176299438323997799966921516932205457836296618873275236378055405680426693457807843628726054623147117072979883920679507935587671414336443368859630569198706375910460149416431350593456828263597782398470903997360250489659662529515252382125352009541950491573518343157)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2386981745581888718978416482305,401545901518178664797102099247753300892522994923494446373270263836,899405343496221,27747505066844585657975389919942687,101211412527,111411238978,102284433475,3773395991840137655824617052228,5709469946223156062821293514314445933764679766,609134273763417,101557443197612856434628698,4060585995976298829747195680960,49017005371816762516177075896338671639438091999124399972129014,37635699906033354152184,92082575610,220752193902517006692927998957974577875321082798564224703312512557803370584438,30830530399283615123786941785872760,32027385062549857802618,2416692306082340262381890443643,220752967127331570795231385538932741973331202644602646186008315626242980321749,1393966071681323238699775541481266995042781,2466271564641497293737410828767,20771713129250330392972684065053155,4169522296563682141103287572965,3773381483992414502928971340263,3050424501049752422387882793448,2466271564641623431916009691625,419653684047074223209553838654693453721373265296306092198428023286,301058098604371898172447223,2535609513438380746304740891128,3486301506421700763513728801273,1916635794394976446887844935023269713549820,1161472894916035471469968191839073421843696927234988543]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 67837523260471698902589285358998575562467678369968893176176451559644242509036900566244457012215582294727402247594823467576122176600297261920171805291133170341144521947931334309166848789733210425349171004977362336882843154961820403456678895392502238224713479016812523353375107589968885742887084403297630447603688391984842080712208853367506448288552278180445743422755385518937429050049008405640334673323651263859590035604819140268625925776302280555928882537231622763921867140992874992004921773107937074911362139810552297764000076851299722288993986143510284717216696079025057780146022843675541780444444273838279015528971411396226377981261389542534709203873540353327141829738469937331594214126464466937361612993360352787215826904647735791914010400204230591120360689490096470053346759791522534895748956832017594185575688700589517250878131468596600112075438245745934384503914146145071566752708547015983128583270819337852281378199861876250191127485570930398967055589332434100297607766111447922464722759527588942080865517332542057128942610715381018521447929530844446380232493640860472792397733419342254137229377321354657038220429004001050236936941836086351333379593617053886304675143706137152604317600328397629905133017446281541621907159423610710202374524349582918648331272321975406962432346139190033700318225542698126875258055425850170230759433940898029240214305006244075696760106458274423309432826271435744858263291868885140426373100435283118311233276558933375792596333896872224604132773032217948199974305597862841122336003975394669254119526964843341833926854102819002331840746830319764936525355664798561761612325540561097948474710198323141236644722045841620376989242553394920019328869439857713278399356456971313900583050394505365240280692144924107652126210469385876178665202946295604760757602774333384880433456760282459411182899435505015998118762044156599744893002009592086487972575895575183362171919299575775711783828205954358303112287145785703947958626412374858685703140187053701552404873452785980099604159359554274650072020552496466184858704680792916601730888381943437492247627448736770597232663863829154730264285647802323324863735362065342179257773878238272667972182454044819939655514637834246996666138749195393009090998278694609297496433279997106617483005080723031562672159504615553128945144928249561782031170197651510226689844243778352119945322719891726403222225042822796714334104354927809942588975345455341927641498175864909642236649745003832422406766542894207495359603673089380840538766680800017502458360228745949959390828049639930544091184104199663164235069800068466235294698888247661658370371213986418381177642326582071211645937533229797852254591953782528270138022708621915816989921525017075509299947581331088533204281640636062227042343060406146166749196339702028042756541516734157722842652969288449231748976529543365687001692)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [301058541002038669656857163,1938453072505124126963317885607733932497488,3763492480381030438512956447314,459410703171527897864084052,3763492480381300654490598873685,2525699947904613748608421698177,11374692338253528000999674354067571808320526986,393640733710993,3224852227480263315,26947289294740845543570312372532005809035601570634414229478520460515875606,19554352559233979247999911381572389,36011990053599193242408,547623098325801,218002235469401622465695805461166824234,3773395996563116707417011788587,3981650504696470390,275160580959274943604685319674409393016,26947666761975597612159407610286878306587424530406481619125849926174481320,295005647258146966304594857,2416686258943944477469627554733,162185370066057619246939099944359730097,251482546378110312668208050,272039746142385536235871157,113023687606,696978715322273219143025261026268733774776,162181394238423254723590143444214782908,26947666761975597612159407610286987201597299524766100154292295231874243562,2416686261453242209024809802731,2608789465084520484079143657180830285933661899253729859108119263088318503025875962,36749967902938632199163,2386998669362771676685198957565,3496097431895766654292889312254,20203666995340121533765340645039103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3326496665716796981986746055436577151823346234428831173968230278782634657282965259621396552284012513385607470900594993085050331840002493484166943575266152309513056855476986831467914624694911731887583325706551120351888738126589469674255151566154778016095751555286584012778674488881743449694966547579815108302614777310490494431757989608109616622510053084582661732844389160078089938907994027072684761406399135276989352876423532184035409027730400173174112121510455851683446009951636953008779615968664868232419709817497048818524247923613128646613738536257062921191148018237369935955127966558956077495339889224902147161913412591930204908755670932350987239068798892193994106463839213084633775695099655037649667433798882508432366588049238120524272291876026794494094672848700730143904626035113937781818186685598361216056096938686106709896340099242180994582989327402914368988527869821517097243235916082072687383924851464789499632887231921208623937358154698698812618190356316685075295602477925004866643810746907631565873331632725219954085306801744947857846297212834914134753587513039652471961555014747955792699999264680441323423656907440117219281519909871834267097711813023062541789409357989184232217501407033420637026675471470044263114742819484524422154574008300012537157225008228998512567954608526636362144676325915298265784878059934474215864995059160462384154607914941913016837996084298237314270535929093583548089610173398241892992911297074409395077062163840544823346354337453273456858368331637213626208428520373272862105917955393354156370901733912709272340519016343918394129271452753271112317711864873310008898300318197243579185264324135071581354601841578584255508467925355090210522325546310239279750192250710491618532459459584626465640915540798518045783680467366254246068841868238330129949509701665072156103531445098006451253618285142831041354439251286605648076113290187384148889018865063982812531026879076333516999256028338980977060524023079371800283715836019720787154177064393156902737660898225439207821738913279912755018668494403006405172206216566653008660855633722505820633583132299616543070831480396663817059944406943113482070682697134105796663170468538973008597895757525923802513284006786220031555120690047391187335492729806723423684388148774529041664826979236843499808943485545620712829652951229711131710313922402011859887984732953069988364281277269186954339345921898980862146617466354523621066999276541091958857004738095442929461957446928897281437805246122678888847966036406020295391465077922104069782924198263730009365263734527157523088869087491348356551394796665079605687393647792320445898170989634683633553803184815577034728119132636653846142491215415377447974310734439965166520320391611501107228241711327385300201828778797465538862689142982452031537151100863289531432699341371498816436522847354000328468465421094143431578127794896892516877143762256582358081071790330100064629055919394632897772)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [94766931062,577737815621995535004573581643042091716078043365416061,110337498261,309522645467146318597037265,102821305557,3793203032468739777818262510806,696982703330798930958641621352487905664215,1709724840527343379986451813412339563961566,23762234893601007639778,27894593875670116113645,401551526218289101304999107275709319138486675549131988423358258462,642517583931575103820125167538179521944868,308312834257907733994904872,3793203041324257920264383110443,696982703574227489305465317472948042210604,2416681425749873643331191479597,4467905097188941103,2109658994280714175353414524212,1388496958548881500465190639003944322735416,20771653702083816029053481523879225,220752193902517006693590057984081490047288849811978780022905361865140728897010,165508439540536851996346768834929794552,769331915013170141406682432999669406601672750831017471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 410035073562533284757455003547395583088031325313518423137501766074712104079064930253301617380203483016282262697356107516277143332204601207945691647851001618956114648444117383852584614576547867969221285920346809833888388658380911010983782207260136218553466058649158690228050323043818099011542376022524902692168658173358850360270910073540092025435677142106977618253796600437543004482919601010237952814108108025966678919758745691511388387998660712754951777948698149904659505864749660507306434963692564127116311014831348250057772769848289140853081116342908977323243831094841406975007475983247545289264441656147924294649943911156879369165503914347961466258881945962583056746172230257269159321008153462228793513445135332293342904048223307298008458266645760913958520711127260191902290528474975523277587354026824698541363041630738006516144636498334695417795048106465484271933324298713754478441928886892282405353018663864200925859019459383619163371487521479063908841101773059085963210860956928854738808380863153717750188009023362270082714491578656983904116567604396315304290126405057275976251412780195896053034633644266464177926854486724444254164644400819989238227301896337918497441108539595294563740114274348014246164931250345822355344527550106615323138659470272715089483898492036685272294144707101906018070677201345314132005769747187887287296920449569303613008504477056611103764369257078921029185263734672990523665415084864726441620153182687025746516700101239792085741860861942847228202809613169619663853790663594202478823896538627737963095372644946587408049371590782241594209464028896986144008011416768907602882056139583385771502130613912882129886687239749869458914954864501270024792926735293081383944055330939132402368231520727558711471636839106736428745277371031336160132824684729173949317078740529793350667670867452143484766398992748816308359339907152929063806638052474800303638341808786604550430965116577912863231737550511396504925175741883185956971736634910369345552276173062761064645149607464715865416869853506073896479577217787117839710533103882387192545207442058226427428059046863926209051985695280196900095498122793362964231370708270075348666071856272910416498194159538795291910069516323511586449256272031992694980125387783814968122854360160909285773633472379973756484701404797408506638141525842699512770398870579510332681866633454662748386611302008142609533267524694501006118118161092587559085096096441079806887336927598047614173281267362513901084203938902545895980731353126548393653373763580061696404657636738488797599645683253329875838169068371669712939344000644436319406444443518233288789054031497109880270994535249505526826367079642310215068373753008863843030430760576100134979288756987974226712678717231267929363446075319414751635805318460650561217399869658498486727876264)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3289464025236919622017860397037598365360791202515802306189670144417440,2109658994280588074563848150689,9501184684431898710045929967033930241734778551,2069121502376488532262019579972065099390660,1181545458683631847794867552619056606912204,10928677420325372574993102004221944373892783848,101553901350693110162792169,13737890662200313272906749523541115590641065706,3723878398533872666537954483947,403197030775610301500076917117954028893015420929146306895804505880,2259616495039457495967058600229631178841936,4248716608564269051576838266710,257530126901150262483525466,3405101791461777243,22717170371062338806881139237855068,3109856503562993133419739553638,403197030775610301500076917117954028893015419010666895637362122702,4233764126655848399,4630230433353637840,88066000787961100660617647260485692011685762965464,2816262651428700392920092945047879858569477794146110456789910305548343213641834495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1435100413553978292514797734488124510142859561100396143278254077467588536033475607870345406742243810729367676160387033101571763488825398351401542317841770282904164128310992957887200409462562128533944638735775517600157367610569827220484064546294972676317071471326954197147880561359943263291418312724247636584214814374208548723737300679506045202741004921350881040551739775195797197367062410584949438862933130822123198933785058680532365836823407057343066707443236514485942327534855851127590164020237949327339100517290329285030976697266075113864435042964063306318238056261847428441308387290687738689357306140983671061494565346793654433421405022466575907218769648232101133312189896316488699157891102865959925621478467384170487279868421990993314458784258279968409652253025758566915651695897972026404721786459362250772182180197351685772704163302535054517803736313434717854554438058534798011371666503636175087148682022576367222618451508012278639875198163200359537376842482993651757683426409939184025931634665307032056302592028929072167222766281933977975364992522898612690462630132846735650581292198722610466305062490735530847090016991644629249581846125966769866169101520269698861474386421572293328593804259562056151322063024179711820898525039369994228617481864837901581775591752872696571683614491762754639989542351736390372699990455898815415454442296058735757994424152857504382667965345484511517918289655172391618910846386952731882135718770987849177307419568867063029012544591868748216308486179718906386969109810137296985633865958396669207126124630020097477149437757312023517402692920893551856710499646801308061639998347975475170973616124661164550507549602208311062472199325615466742669765070329044754605400089598275761470945902215423768159217167013971989389385278565985225322619135731596183350209077162399314531857955664486135561700295970177161980085002813417409249410352520439369830948977055711849095909940266049276626637474738344292595896418673868222668212139519120642760953840795560965316819900520693489625196631952283947759763780709744350360933635122244718482122412211525873573227116185459999364344373434581722474582441563675184473458947407890579104085405405491086824426720699335033530484273979513011555724306941010942163414001948226967071870369589790646968559254177541838845216718756662033821805290311696647490197092462769503357916960291985448976057923817629168490045089822171287845477805539064264880141563547393159177357189273839241318148677805297281032137179299145781294448696251850680008290589022433109048588520385134681477967589276235229596222889587127928851344778577126346449557998916600785644351786715856087026865066624836296601006017808197236138563513962753123093874201123899371173640472693265708999287587187362067282011666590456808450910422608646918096795429483714301)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [350531844541567068484556421203423177059582965852463495029694013649,295010370129103360006693088,3733781915305984529824146792673,199041177062680434789580146424335319233028506954928123549539916590814930804981,20771713134087215127826616226357494,309521907705489559727775991,218039090035794125860344827033947870902069182433169261689522300018262131482987,110339334508,101210497389,110874173806,4110115682525797128192438313327,2535609509748563508814213521777,696979375635865440794415236090391373357426,102284239223,2505892906537799543916030501241,2337513710559841927693408280956,80392091314101360415056021782787264165755021500807,1815812662295629601137679975325073212162995149876088063374347078532319050071155082,114634301835,49820572500606946141015398403361924548514487422669877196104087,14632355639895863178287241151964013000391902568851995718603054694676274117653309825483,309522350427347328759079372,66719191328468262355384741606129760004622984942923017958378167219193004200271917941903475673988735487]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 312093249372989410846680690885588657564115953312768017140126859371429122494480779128562236761463466288335176720994456560679649233981081191610437074991176226781904689121949231447811923401521255331779946011265206933353977560519650555084594167237317962292535046188613562452676541569456482179165338633745332821145841696385863955690279216636663518510136989723346090820844531395823650143682714098539403650308994353599906636301019484263386536660114363229670094746906956445301184909254264243773292320568645418720062137181995376092289571296520000111793208858743955390090097768032873100985118229732929770965593063262950565223398645519594591508979307655780285743937552488901010485490885920814355445330377067649658837401623430629477337898076730581721223078365944986362311493749860884490357691333335898777246585452345916673868674788506368294825934388901416378970248109236448160064727993860222101180181503074420931248451080934737641194175060016705346870193163429085866161092074715440588007835469496454008397256954503127229502956717598383285854534250906211814477925760302201153316399697787087725123070537961402834850173363199643017327157541942491814713745879311079508042945802075923319938452349803416857407875784671621752971375466184926821367976142327935373300292437033314936850651388719498808017058335832695359708584143909463586348754989857018080181646286443291470274393159441560187934832695771167376144996213718028197713721401931460375619434396144253864078235959680098786215213609152689267182394436800484312695237038525857499918452302749043851270609483748799480482790318020453921749975208034406811751526293665136088673332674904406473128905916089415806918647673806769656068634322303457898606403567290082882175837475864221753607434362875984173099887765349618799720596618948980325940648217626491288527392561144316539829458879965144100808885464510382774261499029566175382538276729188494964853462015597166899456880467230784202534731643629962561038730362563383959552134682901308480004121126103373733062188091292431905736242376462466102261433286492135478964979701903039221302563794807384840206389857044588130974012731463726402426002536828213995279197463939738120963004783245308438145894407702615614496069053455708855697846340836142697893528045979653556119930020736537495111502101433476836885957519761313632335332211526841713548095840511240604601435935215703287917719618530131659189803054651194421406730750969993985620381492426779726410591326360508819728318558851028488349848756947769658071338010818844224320452851692695666215615634756553173100435432558774426425153547711150133427239610193440084837275926478283919451789801727737909203651400508483285587082477411979572356357729444585359770105152128642184721181324987906727625811459720363820571531262870459413272116165263775469663990653383948269960266369236802)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [115168027237,101209383526,114632467048,2535609512109710710468713063154,37783526058004213342964,114095858421,85080409416844732296273599627350254329,26616099857885025129415655864114020366433272499676204538535984304390021902,1786169888776011953688213064548109477860023298257347411118603466346520880326255454,112486949727,3733781919438559667069225149281,49016048974861355701449546086782080577020529468934175420326767,2525698738978848183778019124082,3525797111177821447951516574588,75531384962498129181355072063979795619582669048610158486365059,546563615396186804145063568558042348642138144535828076826595884263284671626214330336656964321651851076582,1786174416322154716357056201037385012714390914756959562622092920990739165910934527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7078488269473184791189758425287416977147079473143828926460230061712801139109116097892618992107943158894898838517398754514277422839269811984038471251537922459844287388817365785701967024395560522940593250075256789717478737248092714244115212542657663258082627178450526612861999028435492801356378771521005325945617745631370876678168527757925519467473863411411319398944774727666045514319968710977442806182549534122516747388572670627394743157942516857227357443725512384157888903910378245208910141502635976115831452219722444542247617634897017430572436929407714289350333771309172976469076693565695083455211055813956776709293642503952867306182850513815250284580217040011959792061872413690084214174945654830775949749568532987012406380416476641771682672236294595125196400152592243930254329739258353038959176932860346006830847111063505354811500574435826377814973409625482145022864424187184446764216205827544471557853302272224387087926629867388424930003658847897886504843003061061585277774089988021816704381161642246962721041574190866594835659667522267267779127511765454223872174444168557532379005214219591968609161472654815245834291082294485427458395117582307118674582154521272662314786367315566798786845558847976604007875341209430526687116613306071582220783253685176973254567217960303403463544937302632012504416909916341944835685750099502990056582158925946125016512705309977821281978034370468744649902061605298878345641748283788218116715339057673627356009893573416103513412859770981247686906740151527727479697157339862493839136865694039682261923310625911865579813362690389845048974105026650339804887687488806325596291358639374747022126124282609627200067824488185326300284733684518933654024693118304754178559947160484954834921197265866143929541292286611337558747874056211380629268779740596380072868777783407837455208646283440902879696793320187415356783547378078186461987345412403893940700147600250881446397820022570319873342696310458140694005051724055010317935942603883255599908269932830481636076197137758110195625179512943411494111308007156913287432272203830543950731368915125779633767774024458529239294395426840309885398741910477311252098723853283523337002068674885458571831710959642184252766841095876897608717940678040003774894039133483745923146987765625095749673837464501198447994920836794215981575869663491774093738733524035339766380736955607237648542241624360739823020006708629522952612336204204832559283152873300338183646439868283361858113967168963137081156598753331282119649895539891735054438886842670978424868249805325363109465992478632305414554222163457188809935927711314794203173812355875848845686183716496796478983237471951838440366045045523914134653572207342071860473440731763339765186560041162883963452409102282152696511149034965186176649073514681362776737215764759554475354618211264923052)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3249024100616246785081262832223927903869493003630657840342485327553656,170161711675713076072135289223885759640,33588908374265346747397268000875676,152738340438469467284614626496440655161901146317988,15255386704402389134323853353212505493435360426,3387146614605051960193750607019,309418212948035252455962200676579628328884557503744482081928064677083093968051,20771415992205140432098727211345082,26616005465158384809893636872508996435324966075220697501362711137381131625,3773381491076774974126438884714,1786180748701980911177093256315063298334270228320663415368545665114451829254661504,231612119709788863677863683793841175770698504069609967303179779661763707020677,26612432974071876165585884099519884,44195529033331898708514649192705760357640550102715283369239957,101211874710,2416692303573204730794384958873,1897355628380959123308149348296529775861891072347761561916929877960049422850205176,11330128886366232923690081534605856873385174527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 43508621354832219760899548829698280971615307915370846806519475517651651915724098984481837962027206708723775805659899602556738337619620535184210394001137656499041330454762222433815686245175562417227697360395287782384105457078802312448993468973998783323374263452723615832017953974298570844014550742233811273267175110807201789636809716909605520986918420597126764740246917991434929716010550656150119480083102739865246576535907978027271181618851245659276564271965488365344951629246681037952116111377281861731030279164964328074530983303453315720398536512848289885414099421362170586945865352272540031343394905832127298075497703493581477167991921582264331064556628087733499702123770167287632348776318655249455371027530275129552412639141937035861423655441911384809287840581260271371421340820222847602612181566904371200323746549713455178884984959167609507694323656154309606083173761792575835061803566888111951194336883374079568202722516441202265672506792076442007314948034561661816923514107675705164882118250342207261590986700694498230277131284515744555436680092839131878967441741678789237739191932436812805390991144018936249286993116222619049809183429868196280896036739960121884120342693292048610012756678638466306789863551581775684411739712597580578768241190850589617408034169260450262565495099294434526576204465439395856017812240007422454999465903157159748375602467838803452851859913182765701116481660991195321051015130022061439457827902475856987713003607034297093052283491526855813976494594310656794313419797177938716868783245011213029873004217331778385044694822031351245027113592621409606164912782042590044512959289092181888398150135775828743539203200562977025086768248574187698563703333301425761858779103172917329129498998818486164651675240315285003273965793835419885638724205206459081094589081573249300151544415361963278890033434874440286701089831701464381498297700385962640232589817486887162596894689103109922894504319070375408524727433712955586032205626474713033876472571336379173539875693309410546498649959875294460488774953541120015424568373788769568307556761029195841962199632660355718040772000746132563181833167823444163215687884738774265166481011253643649360764326374814520466128935408410762017156569559832682827592285417805287657925702392874081810543447617748933364939444927930818910642971949180643538622827288878903414648430782147397225498056532955080654215043720197365351295266735181367083405203842541296657040362434337054595492391058466157992082730003340439695804405924316966347042101037647994691904325430668529586722999172956920108741724411950539599636231470265890780400164339327338694730072533437197848257408475460216553483413753696530943466341558633920709537089161567524830546175802446965319171141664491154516526407039106258558801719675491999813028)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3249024104633591895728738521078833134722399509936165324799467415807550,20771693319789193640304440762836545,3249024097402100890546584640343946532157139759484453851286249750537806,261155133526665655663470177,95841593118,2535592583753909079911220324127,237277583079404843588110059891242182437,113021462310,102284044071,696981373615926288814909220071280999540525,309522350427347328489662254,3783299521305122734864689211183,30992779768962932714081447766337328,3356909969447144559324062609418928494083994110536072839417037706110883,111949293478,3410829862781445838913396639592967755431268399381153984379244926609373,2292417848774359043211937336688733132564450,65773283351306616706419726984679508579826070366182,220755286208491884158249650087665713907624433882539603926957549282181628700671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15725814591331743602034575984992383955005318128451101476931947541065117643546020165040076258630372067122812751635245630970916414054372353163441812795725369295867881321118395975774472996118200456087180034808097973131787498519513410317254338864866800906512302554381959386871548125496904784090726688061359099957745445647922783403255194157482522306038468028189351102569778365080608893779915794983247476797650053743725396849994018733100672995049146611874887794842222544704001285982046854090103631291975919607966556659173183164620949631519316554984727393680762764954932643146430327944261335721777894583417176658924953972774608295772572017898771295718324238867151908128500028909913543114848460021583558955899478600667375585555069908945034061130740470148341049590356809119156389017730686910186930456895440209328467978582370288657052022834296922471970920562697749225477791491104470363575723975370830622971203170611847344296657659615296754983495784388111911280967887843287044453005633851552453355421405803779108360020642216908755153151524734904328027709903927226162078345611685001872862606055871339058914788250725866735525364638462308041196845606273712063054440865289487116737080861909591167310640086212172754143667514909468739239378694081438734351763114167873979775926567552585691432241652918524815542267543923181338684671315918073974855007560986448834464895413173902356897068204139520839318181897255694453657652339715498112236519969969321616733750825091708679842755206472077708559121125675980200621394296894163181500568148875461772949777319943298575658189533467603631101840287836988860864087830096818355310505707790181504416326533732179878688986810187987039777029723979324508160621804690440008082742311816407790925926946557015964560365172358643911974827915800310147159703044229509845598974429277191577349239406903382506754456927680739461022456205081548533389014583711180669130327382263143657411744724110333913633408239849757074384982617785774509963970644767080490083589530359287034161785652077899611304180220854189709492096779085332758748398706155701437239358082942606215879217933387535605320453817777093362211096177750767229520298906253242683105156212311604878931387414485240068170040216640293600247942866001937354191786598602257117719954499886958111395385290686650656188791794585468213543868604889122985300835161810101659245684323771868733255729048863783118856186459120085587655058560444780637154999551939261951757671335729529598748656240470735221844328291248216142347796826294242853177830504833888732663305669810669733093299486653271675180485974591380952392119173603716814497638214538206717080611687247549879201905837667150845235708479776797566253077000576066216580872717101514594475333525075309752724591852481474518461595737824172792746990760624577906180885067824524656214748405117231101)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [396609386889904888019231084984475216169629929771565519638230083629,2254171977249703566162127338427866926688308,168167139277537778100984269539244157142,24297018633396381160904157907628313810726740417504576660291808156021041436,27499523390271003148348687800532643913093075853318703185098795367635495256,8609116764865172951459556796577227566078404959,167502200840368185860295686196086319498,2900663432448321932,167502200840368185860079440819627010448,1225162753520471738400237795981076027713947,27830807214916950210106645062329643175516474178996643420631276982353668600,37339615071783410510332,3387123645014479282234062580222,130088900063802014421873698511060359832686228711935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 24977565717119656124787106202931012353057294262000326935988975117522090637179568515307131847931131644414056448667161597118413999201294058366659082999929849322414480821621494596845319290912995131307981397606532481833731773508063852030506440335999749532109656437141830637673030114749854112009865301318048472058148126988455968214847421944292382273682649914148350417935689238015505116757447489053606709984843652015175616509205927621893984664888472367239143996163453130193045616902848614477456338853745818278785763925534750930182279224103630478190220461439829288400406798534178011567839708630621586628844928506740671405585386831206916174330583472999443265435978827719684765781675352673782769772613426543705537288544034375283545457585118036164261729139402855924385451123879835617452728173944448195899550846288598459841365253956436877107623177412993115246654388309900968829290121541143805544448034056883320001800347443547643647425783578785677019837911544194483778336580873807286257090634467571962234671255636250024755468550799480815127719432448806498271218836981904420362361475151450167086313711669102286451969682165934742706367416122240914914491901272092158429960482274182672645577547642350843061001948868019095559008285567106550514062671916447344076029932809421615391643177783108425135606096663545380048417178768188782135607406602931041345995311519752084675346113424419350652837260814717552753342697214266012350758262177816252728801198791373391004063350572433134301483483660663830604247526954266777406282338292584535993780833067220397846133907512901968673965452154757665941546683683928136415326503897747741301870730467200166871196716232535541799902520515922138697140901163433484381198251836201146509031135280388673468093826927783409669154978682085086416323213651739011098416413333482161195063834063574440903941058017301895681184711551813712642501278558058916059049731519841593523612658636051882939892558628347902406846191101380218780830878251799981435927839962063077532196255427945722143045938946025289131208676188159926986577256073949542275199351082506973540474205754641070115353965123528836036020833539893215794381313804847306733029659439468165423201449547385166755957173202320349545655705324174870835866485537606123819819220399343916752098515200746809745388199398456235471192266114373207123303454646706750534654768846951317463201930908692142272438193951706573940012764510975779762015335905419762514356657603737543795062620117619406524547912016888374432505814133175072908007819794954553075904180328115369127728280045120105580557132748111274917326466560545950082180444864742801568077122794755885969599070061930841385976126441560503255184183909199970940691275225303870663437457750939711634151526736147144512285999744857304803622316644279409328684)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3486301506421700763510507579941,42788575494231859883511988153744468790586153872772571215309507,302259202013680962824383172,308312096280054001072417483,1911588588438081488895001275085,14814540134093923707407747290978930649845774914447165853132937738418846756078870473427,276497354882991776828115888356530858710,2139403405146746744934171716312,301051014243997462827772633,461828554846755158853528283,28640030164507824100883262134856422,36750112053307322608360,2179001774795568617424694127337,20762974029465234512562224925469233832551312728951309077750449298596834031,308312834257920928134245105,30506001942105612290022095569300210,3763488853161065929439659830005,301051014243997454774676214,15543196623104456148915644604727365836260928526265507578726149739120382841487106386686,110876404479,82955905792,309522645737434884141361921,110338550530,3909566521305737987,3909566521306524420,309522350517476503427230469,3333000191993850631,4558164037853522696,309521021829358088429120267,111946935052,20528264756611389824956225522445074,111947721491,116243082004,305890702523649436389354261,3783299521305050677269577542422,538817878436631,2139414284149948771611616127771,309522645665377284733545244,538809288502045,1822466579672259847426824645408,1251217868249718881455945285715300920683200760675216161,2822658050524519784743469722404,4053725690921364261,525612734589735,101210303272,2139419128709628192471013141292,3733769825604958437173826890541,20203419379522542775383481527216946,2828601454055205683,2079929089491877701312470166326,3060342529211794655077980973879,393664624470840,372358007887384040822156090,3477168178373077819,3477168178370849596,4630195248981486397,94767065918,272039746142106232361495366,115170388807,3981650504697391944,3723869932510838033847187843914,84567305038,3060335275214119078536250469199,4053699299419368272,110873258833,2822616937747872391401367612243,305885389230775280165595989,3733781915305984538622387301206,646599390632283280168765286973482695975708757807082340,18554916981897254793004451798469615983517805413,309521760131528172884667238,2466271568035752169513573985128,2386991418316611182935186615146,30505942512520507894589773817064299,547622561393516,305894982708713084797332336,30505942512520507606339600282037105,388074043542374220093336434,2525703575124884535462131936115,36601799413621196598133,295009779743183624014015350,309521021829358072054557561,116241771386,37340551996459176799100,308309292032646041167407998,393664624667519,20771713123204816301605542233123713,85075865770813903167380887598541712260,696978714916476474264982386933970236353416,4110115690790947402684741462922,327668424649612,2525699940082239386080355625869,111409933198,309522350427347328490187663,305885979526554850129718160,2535602258555117275268959972241,3763492480381246631094869961618,3763488851832684163550658046867,3723874771756413820453822180247,3783299521305176830838654839704,2228519375481486008107172146079,301054408372735064688077729,80427462354874916752865515037598034855,309522350427347330101259176,658851137543780115003681457103326474283958,3525793482629349026009961343927,116242688952,113020545977,19797543371422103634332423969352650,20528274693979708235415436524563404,301058836167914263832046541,301051013685478532941753296,27747495163324271374933177840479185,25962752021863695295038100595452882,2505891698054791874441326799827,115168160724,2535602259293131225977212677077,2466273990020489103136084241366,308313423688925805147925465,696978715159736631650144885105955707694043,17282524576943847496705151156923360,696978713618332922894503631139159767919595,295010370147111160102136812,2505891698350282099383929154541,3050430546416612128104173415407,28558890615315806443604149726620656,18256347678913287934654244387073011,1125508632103991030462686182256869025419969172814441464,37783417958417406110714,696978715159825771800767841024046118480891,9858089164411217491131970223479263918145154047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 197476730881107080346630525372677339593029275228221786104905264572091589371312791602715381311051287008936812247960382546864788645699755849933701888238721564661192926734774688132521543996322041513756152347500637218118235567600007042584231302250370495141469993843410268056087287555477648144548167038461315795155158678351913168238781492846255726990260794188020867735570545173042495222756362870869138604492468503016128064427214025199703403858144259484912301357984266095936490365543615010677231692521106846266766245706987738752096243079719753540010025733510351119106589572729955688317869827752009077689024638580136271948502667162914132431539790012038921034928620490053858204547006851921327655304875161386662856747856570946898130062942700118977028779740964214452257242347889680588134028320409297379738406562748286442390731815561797206806992528809923126663771146187442982667116528496101513924608053226605970286245929684266238879085371749778388814287076408223256729954149449006369641378152866709998548405014166339394897116886152703850764502973990321203515884396112206374895103736905343305187070628266174075287750410885597197157364176373677638812779503204844760981810740558738565932348157238614001539585611086509638538763553358895916663886712513632286354414851648316780159583028498494994931922315473556621650282482947796536251076214870381878730676969256931017477363365747544964963175378959324797265283405598048560112958696914927686871545508584047329043002907998841572466227753768042770496067768680369183545075955265361358159640885655919270317749568261751134032937750905584706513825881688973689233573421748667650003382255849556688156689215067138060882368870668486832601575872997245720255656946252384489574685916731640804888387084436168566843885184999032627024587856629065019974920603485400039506537389273325894423136450189293832727222029655201466621953903163823955030775959532303565697241497262737856269078672304188928866760767756031716920634569099586894782910087993560543998058614193745953707176785898510904455184683973102046362309017508299831514844586878151078433489060329262068817001430169969660571086072798463809931597605863303816569037879476655488821736982104156888843750067164206690713818250422611021609366572937809880657410729438463507462965921661284978165671755193944124249788488551419662657804570436657207545626908497691014809443274068263875622842207036884795425060985862774015624492110715839155846182901780891997391234505062939668196832302854079834893650478014585639275484048449084262044478672041620501827844185195671664931115573719363125041949363364751387634052243444091742759738297578770070057759686549092051835517622301902967651807005123437976421821328367299732219491028528440224838653023820276260353951979892030945286543625227927118340532365481100923181034227633742494622465206570937338506442772501830209781769098471571389842462141763973558870338219621895777414736274878086713229977086257751921598978555766529829924463487208242073710035838864882080741002754883628965014970841648983858470335302283593968051864902669877308204762382777801104056394927740141832277151405861018279556037960678259666691932601916078437775094198903764733004836511870315450558621332186630174378823896730366756226303457393738455040159912380)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1203380024952541197647945583918601238227968,86177197059,20771544739177414800245473228106758,101209517071,222468621638926662837906451,3723878398533872664338930379798,22717170371062338806881139238251543,3260977809439730712,309521760131561166825892890,2505891698054629703074910252063,25962752021863695295038106232695841,558584391511074,305894982168248144163712035,86177655845,696981374102783336584288512231770889923623,2466248598445701970702373596200,2505848169197843091267099700266,538817876077611,4630261234711538732,3405119383649791021,3050435380791725033106872871982,118977832947393811047577944239087692853,85080409288097755299539031581388319799,696978713618332922894503631152354712759352,5223322539624668195869797235027481276595083623617855630399,551988664085569,305886717450398385488669763,3405132584231775300,4630248025539619909,301054408372735060392062022,35274390528624593087559,85080409565408419409273415886410099784,3723878398533872664343494798409,3723869935315049426208776006731,111411506252,3763604910925408868345191476301,3773395996563116707419159276622,11062394778565036960462012813493161023825816663,464033369697368,3405119387944758361,32470161110855148252250,2466237714718043645774659857499,3525793482629348993020049108060,3783299521305050677263940037725,511845829367529386793741775046173029706846,461828554846755164491033695,305894982708768070848752736,3763492480380868238557358763107,227301668694507496554769508,459410703171492704633400421,3773395991840173693419876527206,305890112173789270858411111,253902021276796855387794536,25962742186043669686324902279261289,2228553227175755047148752350315,2505885651211994240328923130993,261159413819881673613487219,4630248007016655988,4485992089236024437,301058098586432271553440887,165507141783267514213567019254441716860,29517763210385475906685,36749247195020614610048,301050276302176912354684034,80427705743798627776626941007800315011,696981373615767782922593417160451519032465,4630230441943575709,15745023091536398202709564798879574753651928229,2525669720921750189614031711398,1377625204962054981138424988636404317826223,8609116764865172951459555762766826943852719287,3981527350535793852,109424226537138952113801375701669762499116320379605275651326534332616834246108045950790874,33650464503393553624283,94768245980,696962762638974782829834699979537490390238,5709649634588562268607797672161985380414729443,168167706273830821572112055185643941098,80757600544266084901756893431337685036722810924274,305894244658814945802497268,3733767402735228284338795326710,241813648884704646470446328,276875892503018377040211194,2069121502376488532259658396730630276263163,189425375231147869802389764286326648065,2900654636356611331,23762162853617411599621,308313424697861878548540678,2535607095586705494855033203976,309521317409670403855232265,85080734133502650473727616095751122188,3169350170737839213876324871437,3369037809536085262,295011108088938316237155600,20528235079903912113953252200721684,309518217924320462598319382,170161711527160271948743985524848078105,3909592909584805146,4125765703511387419,85080409446555291025315261403993484573,3050430545678742395942117092640,83567031604710905921999022505015548488312690040999629655158070,30506011840789780536692823466749239,32470161148255189773625,37783490024808610934075,4053593749522492732,4486128434318421310,30830500685096632955806379701873984,295011108088938300935810374,208709485307637860243042913880676052300,16771407327461332594134554514840299200068693328,33798488866542830005590,30506011840789042396676505725611351,10385831803406527768505412305595741,9318321265368873911149021615724841558600435135439221468520,2387020436816935488611519835498,4323721752278642027,8010819241610338459942785486060805611550486533520484966156311308205960979641171636029388606287228,14571684290484573536945358658550100389073170800415065418438158687270749990837117136258,257530865419563517665389967,1393964077190173596047091837218573157543314,291385068013400438760287635,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913785242,66718757476470956098289987441063082341467722446810869182491644880469212241859447592113923759163354577,199393368086580535796344335724540636628,2047223800130499298846135365848633000635862,1974353396662364586120370609871718585296962241212297731297231321699181227875031246684331198033141914456736850991873299378330663431644,18899919860536268906168052208219647808200435199193951707180421217595506456683246006845657605943647875820651490716490194153582004866788863]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3880275436599754105921831522075788361774997068270130197316742654498597251307843986182646068124994328393359240042087595818214175148260265776313262802813952733405324813259372562621612985027407026675937747297914207451145496858819539516073994903971613797704099181136292051568559131823670854308354958482754417639183011615316632019520426809690218563115102779620051796652543728142392602149778807863376271837434048753301432149758710377954459183978364670859854252995426429846062759215177978802640971543027844479937506216112193824867409174816455868955305511262964536306649259060413021605561810036804727744606791962803761153131130127807738542525101730829454419295534643567251491402055989653622285594046734538554183492119333233905630348624581338905760438967436287070092827793801814265293038259924548020945806098342899890666912994725047503484975751538591848259444492320164264511086317505266755171972999253448101677127007811090266568549846800191292205834683766177976462876506182851643459115015190077621911854150160072284030877473310931480006759206370206478899373333549293593642147463743003417723720205708087250689475136731873666193926691852112582770891959962138944497394863443709503273704020026937164790234321680645547918123698562774513844348919542246692868785441728567341925591785962786333832207239583212172703796356546341285135377805110382270546870488115590367820162468419271475254561761597775764767336091727191672539047210971048113512800590104209705083407943783347562330244394428837372796821916596826592032836075476907521820264196057725842701746324537743676524025472040370590274022520576637826814437468305484357942327972887793478094683016706912367092101657123655919070329760992227856150208990407172709401341273793673177974488263600489773529565292147550171596358135557027343084181141620653207722516827616656086242208016453693339547734597789998457780299982059345057604836921573632573063256026330082407061439187211723951825802407939725421712386472032781741261359345832818495332686466565107980307027777945279110288391975239026350598625638644628365714854743695584163474121862051680174593057372107596599934006160699541943036098640816563781786523084076645819390937465280121581188613426509963252728058662392577125053633308919794208884270726363445892868259811435741704073013384335506390585684610912883128108046420637766304405595142394441989964857952207241924164375771885179592533459069017059114275812773548988896463624442213028206051942838355674839167824122814047484015485543006471520893847042064202021248092445246463144153068185908851709927313016395462226838539550717229552338264579570301650601115909023035025816089042288688956257223753322161552138345427471706344410620987271994808560657696623802531803859672220179686053713392683274193685089515959517022931208012920595532348083441448501294876439642708779000065556490635556250513343791771300932186259095667165968488403735312303546065820332937259480234539372790173675408501091192854197438420275736287468341792969484872297835304874358120357723019046786381230721229013133963887718538745044042641939035200498903199656408668269679774326752701245448027807781836353243912603586696563557007409924803625191385090729638600142743730563943552538877280337003430524334415620496161545445476876563907701346695449677670936520832931398088922308)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13661028604479801705528346209477792173769841581179665836445015764067344316503817334329,3119722547176363657377157426748,10304702164991478401066422056660543,680645826567217257420647741101338549726812,4683680561886510293066583470309227192733391582833916325523,37635573774458804383381,1393966072005891313583303992896390014185114,37635663831053085716123,20771713134087215055784415351221918,27747505066844585657975377033473695,302259497341747723753041568,305893801954709855540522660,3050424500902124420003460689610,35274444571820121534172,58490900147502390790198005455852809954,3723869934872273547238477410171,664308280484059270060495355668400039407506,8609127665863885164719243376446236039901228951,102822358937,696982703330798934589699265315005591990171,114096779170,28558890615315806443604134694006693,4269801720039976887,4558164054496522168,20771653705711036570010122649644988,4486062439458418622,23041728497696921485452814261465023,305894982114204948635267008,4209277832177764939280869240770,22717170354137377332263135310557124,22717170371062338806881139238252485,3050424506805154581182138691527,1524523496896422342922441930696009271881672,27747594198527414205355169770418121,3152895787706757067,13738620298054461313885115237059477290586091472,302259497341747719458074577,757354908202952229248161628048265463995222920597942228,5709682301696273456530777796160423771595485149,2535609513438380744113234325473,35274372424054317789154,35274372443847674572771,85080409446566175637804836508893458404,4594223630059450342,421299992220591011485236829239185264511252831411081368863909949415,27747218134252147847145,308311653612226236653711338,19797890041791246993900453969014765,3723878398533908723930865872878,5517633539662248665071357115766265956063889869443695652863]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2112497772904759541937881128749291991168193244949203153550470514958246031055940560703480351368774276108734540056855848401042077971273415939497440879563263469059313086642794428652499312540094432389989928014452995499150365340172379900771278130936131358999835193830361243234212431049049415729450457611203479113494002480399784669092839308566703960802157766318636207359429988590163878022671586122619188680366713686239141436726432707745953493057598648400595304026307079432609138433633078376745851804826849314727989821093196629413497659274659582493829245944892489998316481205048253252732435579846218840113156638599454645010084180065728117850701652141103612674758656545484694371041424507167506361756770050952595647285129317235409679160794844799084298873635381527384608968681822341040658589538091598297888960829046807976083475507697852008624067114101351593502577735685798134905013458290625335563809120671584368086442047848699140946717094880894417337672114391934272107486053879247064039800043723581213133379544562408288209074407071895397557529496276619992313421204461321962395671889832569730115755817662734600414937592333960114777613697354476018910868494912814093832653658283669762569068080332023607901676037314058217025539222791595747355279554655793039426600971202266201556740638070857590496454456595499239402796692123775609178022987386461144770427404493376136610322356260940062691900532323482879708291500430509591579023586807142041574935003828661129332755046537846250911868041153274905946580390306945226441158322469142001946068301608349257915459328028151464769985331743978609356736171791272955994312390651547845079850310919696289987940158409935611463940186341464421703160431366181683854644544288470016166056287494747590654175425381371849478068778310864094984177533478021239609839677874237361437802657934367060905732415421934147803998676016842431974378600630363571574424336767411573002702782894364116411919162836016683488527558126791920487062120252297879809996602503577876339187042440637274076417172173136159035986462849493031450725358948555964657499166517913774028884423523813883403740868656515182189965260976560288005149053064556895574369513759562180768881821961816393355294946728869621281293523920297380963577555225786444122924119656138884626018760714146516498485045894208802998788046407789893779846808789694167120190292370688000390735841408224129017405729210119480869250026371819159737941950880601321297148178505776835471934141384604111068049481278584180400329441507459722788185250682350124928083036322465486835316429246051009895413464831548130475736470201997735812894010909258583611067234299668317600082834248441439727867047980403439033181892311348463801543099481542507032955026180119699045039157994252604733230821349960901635154510884932261667418920287054049547009085815894012840339196245452661727248172539911015948051201715769154045338733872612897490879720967775287780826076448530573403514196292941396056698410837464701859235407686776422523259780277895301524943031730729129340)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [13660969297216886571815775987069489463140825656386987562921042753465331908066146398213,1667598791164170771818840231253140881828492349330969773214671031237853708162314247,3179181145762974428814895820811,30506972598331164416485735612035087,3723877190198438995841274097680,261155133526670056931209256,2139353838155034741221621411882,3733781919438559667073520119851,221658144964200904477155236838747210217434409228183921615566093628664184975501,4107742508908589200,3724019856431787386989279195283,3109852876785534289533020745876,3477168185889271957,18256278286563715567167150199845021,1815823523546733862142443129191114123029161187392833606393778809543449268489171377,1815823523546733809481274951465183130160619044818522877116832050684353254216839613,75732963355837727057697453827382926148850199740465021482316236,3773392363734387113647961420268,696981374102783347463882910898697907352047,376365814108943916603616799305912071488645810226558110384510590605622187438584,45943092542595692944777441318623111446821529725892931476765250625989292539,66992063643776217922326770706008954625544336279385837719852047848266151115747508789219775708582261247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 72555488267115450173001852908577206373416187230340034101787077526314513335366874861875912706069648932424756660944603882631805432620999152790520690883783716001370745400042588441381189566418840329824189328419018942491772832709192649874809755261160067481599149486128887358058880640269931925622889330268260028341596738760238395514424526727794951455496977369430974903503436565926903656357016726366011119458369096686354293693697409771075361818991748724436539711812719092523045852092725271025710324983608465238479653862331771515154356256988681685771421056168178767807625665089586800694363641317839147159218045237636149397146208981581215546737037503046043437104167935262717399202533706417169673943626447472708112841240984572691571051130981855605211049647774846964096787314239340025979900424705928419517725241821736251696216096961455443079869601637175244110696836575771907502198650845568583766289346978253284255660936663529026841146862664426592094404128878400468193519050061189510177662027043207232169868926802097121115542582702512473277406875924372723012033498805067340214116258191911750673706422231575444447363391613868864462112256268418590516872153876118364024531985116928685813381273428242032460883799614810217782682835201378682100632341737360579639174282290021246257750772404649300709061326159440319393106922606593303849443371154191589326298373248558073935457122205654465348284238377776524962453320076469061586077310508471305020634114199272894305664730027290418197849985264242128788185190839155826805568941034671401905565112626342842103554626629449017614734556215670766324026788297441864899929040748631969931461648919912950173192391020106635403575374508939559661207000109083582156032835302938287914063301547580875718559139080308413165257194544177367231779424395433441060776010504883041114816231938036201930216055724274973787959031872127743108854473585734843571620233803415060288999603278458284573777273154435168261256333368507160890635768800286893544966188217100679877486806953496583350506482326118991570698063315955647779159007691144152605871205268244869412069048778246937156761266634711543262708417539000169824100906157386870691318101448958688777413492900670769715140104303960053552936229578396385074232373108249815778641619224359070706769965186820928371526043760359167433692310550916579771467281372696828139574426844770300366554883275894788734309616663997388272162740168620490521369782598239008214528947226319107818707935394848988538714437116086641635083335455610716828469940498168660453134162012285475202251173674151092682590943034895292418652318485861148292509087997850288367532127212310370898218352458262449198294724519252044512685233339610135443565253617721696013590658788786521431655882513614579786172852542634332965544022890466205212397927197290538274605839527199092916036)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2179007819424666690570567660148,18256347675286510475810356862956149,658863766020897815031130392129531162440442,658863765777508899787310347042164147008251,82218076064157726863610773826065719025020347134717,4683863145459184996104526008900772397075683423916594639615,403193816899512783590703615138216680147399623599320768200241722234,3302963749648237166007111375188907807157348417986596777459063141315542,77831608506921116541696118548624475104792832291819,502932032605588156948689900,10385792148212051807656014795912174,1938453072505084509250413354159590314488815,3302963748039190467749554641743726896526944514435313956014622578455551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 167582127707482963728512976127939981447962255558067115353896379368161820953870104438269472516424837280753722121285125228293277818804252395992498039069526234254836394578924726023604660428086392416628379103040607053449563597916314888226403260160001461413755777435131966098821729491021803403790062760292101798144244037269910257551169658733411141240949966922929261538769540437461903863555232942975868659289341877524363529908037711396844567376530540017761117891300382080496531384924606084042597128863085916469211902692141227577896554401670234488489735032690919959896052257538863078538222476441493873045063509353022478214626458141808810418786899207622376678482135915029583356608000579454876555121423444102272767779014308464079968010797683365215999168719090534530158639131570348087286628918735488401674537311354677629696724057044252463534365516161649338775800760089033135984630581274596765203675729928564995945816810563842335204560944873643584267022693065311567668442435837465826580218119260688995722439079526837625676308156077682789597612039943276267386524167781070513195116432436897726168804872278280747489686204556107123419542046947968250154441042104165348677370339169304537917555424497282720331050740445320715081763901894490726322015158066512284878022191983749161622877703751146361066107693416104110545158942970451700217946542990929556686420860691400696897350259369634995982564013749516232289554722625361373993611050285077443351176903858130019389370845941394454742591695020373528117894906001392018074769330219587262622547250478611750907068927118777948198020094814456890413459844331295490566389983598880059887084412526157052029960195964083022253277956199038708463758977957943570248242621761638175956400959359090261115708373921859232593347798576955192082211794619854408572734691599963913099191505041012769216493402029359509904875458019113443885245324608470894370289373268330739263683098316962851590489290096116209951513755229500005435180122536445448649985711729749172045623402757349060519077057950544788451195050983161212238275780683964971076251790082474020692325781912537694315099303744858573797498461912342483314766052847706376330198029511412256465921422329569457690606545565736750429776911549452119341385822071417185413851831433483308009116447319844934860506050510905877186957239221968913778828300356143177359698039913461853271927937805910958589909595478320209943899140018001584447973118870779816538548237741859114115152854931836246892114861407613969300237685237168062368008017598225360369958283099920624118202952281341581744337605471663480309344369815974404709250755544219275678302505524207695443201195456756392433487153434663391967851458227304635601634968338688589740145502325996778885390559404913549520319234517604118172997305156854241169408895097000)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [696981374102832885625458337764288428258325,696981374021653717518251031100181190554649,2535609509748563508813944894490,85080734133502651802055275002784920604,4139817788514937198574881747997,30830530399284500837738250574935164,49217995226957691740754905228911476743064233861177118132679904,2535609513438380735317409576180,631625222767078766673821750665190008567032,3837508939080611163,265995560126508718927525213,93182014885527433664666347851554671396963769922967,20690563683795981453724519863498141,169497097697633707674127224990917899681,6253339164198836135925627696287918811877638079178609767922,10036386238300503480278954014842997435781789178,80425352617804778330648790246408107515,93547479530522019908052590535321751124778112660990,295010370147111160102139391]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10006770148197292727534540580299294784545615202956232356334860212220217914091296708871971317461800268277095726967740935708998100860079478280341793839547969450115634828262539968893431396548275765310475638199698223031722312801471582880765226225742687942313984183084253394001485591554110102893409690967463798220385222194638768157659845546805726067028129814789446158885292779176417155749340445834711414637992312281232579893273245674676297997651271675576813155089898251111017410018971721968145825378137134825398744605106954915961222133586658364294552330387278925113195553389482917627087339732814963426833300805166146376708526039425129493170101114846451437559160017232526031051377121231833784464803389585565155799025514997607847007374730220877773503022765402316781659099593148614661046985927083366931094702195302773816481075845120639237904811117130436488272540459340111334485046571560869076113985950380189463937472899009357468520702625518128815419479751776879316841520163660876133195446562579577671425992681375637057260570542464343092283437892442549374133410652446196049660519306994798515935467577608662190364242753605737219210631302956614174414958376634201061950072060656529106230187249036213672734570041606558409699257336524498186918451118460035527033891752348929103097546859432969838298735528703451718416513301992340282320410003702627447085552463983932480930811177574019860535646573224837068501366797820817890878451184479198752273669826925706416913107055417009482750233285291884182455329295628782305977192378443122308053767870749187786377446689604811705673655296836813170040180393811617681544883772708648782175317068996363266686918613918178174948285990475719982927516773238566087222421764300874696482753419936836491675460805244738485165485568438242631211781016079513750858614096288052532973021267566150401210755335519678171058562085623595779687419323589905096806176215483994994385143956708803581131741665882505613942436121614986448038820059084345243114003444268393286041496419118538732935667428203606416532860415774702810587656928558431407757965244014434954232765684869227330931923302947621075127458593177812348810978500381952342332244894144667663970593394172004371254840196420731397120760574189389694558996922092458201841770776861443968663752002193914021038839641100086058069760732994630238872415513617533499087833227215885682573437837734622233768135107108389835326474288561066657195728028717594217853552071610817793413194584254788311118039946626701950184063539114447216115800091008560000407577371884474545272030584028324673317935882237937322285486064920136611922700239110839158641351407899737281836984596843631321922084235806480444518093350161882790347690274725540014383349426384103568992993715961714565871974794045905920374997004978788815061387666629530232016930925086529134874638268006705253839684683471376780545314917778552107148251133)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [308313424697795897379829291,24340010744287881665600222415861294,309513495017317664118584881,19473341764272217500552294321600052,2535609513881156660471224088120,2416730996873926539914798478985,309520579431803472500274827,143573987109859426783292477270082631375,3260969004756776669,295005056854177621121873637,37635663806857926162151,37635807867068273145576,419654487050187736897593199486975074849555441016290591114407327476,20771713134083672740419935598294774,36011359356102146701055,2228553225847157128276899804928,5709671412660369677701887191893852305970738945,6423311598550435232545209456174082343740192514,2416720112409317190752677803785,31879757181105272928011,45200429350174212777564786311614909613506911505557878710646569,1043089252123059276489750567275256347770418615061341315534511613159577770034061431707751561083,31879234688781707261820,252570844993723508733944871143557969791,85080409565404791598616691709624235907,25962752021863695313028309848733572,1529994602086104729265390968916284338386827,26947451087342188430002910201590159873714329444237063951733152480076380046,1889947649872307665122627895203334135384559109952361513444646867650066720917436310,3733781910583041524623104554927,8511567531714670139469128310314845082985190505761186228795942313106454067674603914577159156545473,15543241085455704875124484669594590567930402330028181613341856284313799870957454768104,275160580959274943604685319674408876010,1125519960302781522809182932940395162268966363449800693,126831086313102778593483174282865454211505041670294391603539546984135032519741033637099516,4697656367175579111248735025561666163603678932989183249019411901447316393070729155748524564069227045304023039]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1771680691688233603617842298345116551412142485733838343995605568083886220403201344598089312049473497965699887987550119370298377776454586114687376886272358271263332502018103462304991327000100955841034595359402458356206642938631137288739251344719630156713969974376068854214741623171174955413239401479022031221449956414094255939430809778299721951596445823913915211602681772194672206122635528699712280031549361854666208812099414359407918282238886668612763491804242600482486703139507506666720919875935638881364672029295921708256874793617584226408683571751766233659486596971346179307416012428148904064921936744521043634424115264523438691637223936011668449990495660624842120521415603905167563631326926834390997136529277966151389297687058841625270623585024256998149403717464699245051949015718803741920309157379853150615542352276676608719054028171482136025958324290355824255126901863182221877954036513452186911146794663830137498003879165842705794258484319691292027717323137538953820250458991627322604253575494874654273662793828315849801395330821846436329386523426389473309084751937170628923535480015508048137868083240755255913583588146102084224994620403822451685104939331894515058363569923095946300021580660305584488907957826365179639505453081749720745349588805165023652291614840254224113921104693185379652926006195361951959138467684284822852700355277778076862379363077530470618465912107130999211923137096583031686001097082290476045603057456491897718082594789209340117393233681831992967054676794372523188893029690724501671509928127862698362303763913480827298235291683036666983935390806996581075780917353725984019601821677141008835478341711972430272157133176608815312691253065969845706409764045886659087127001366995616030120138858458363272405803761112823471175796888764926501440667642430281356564533839994227593412312161536087493463411956380691474003606345295226979546159075983070902625877160295543755976320472433827950296759823967583600491927481826507550852535213627069061171318841106757258478145814744801301804708794136226668131965184321970569939573951216049252598661661429719816065913893797378841035368612289281424923559774285977343211782910341041853027682357626473130341931904916278518109905846274129328126739992604928553911287031786917083397584193555378811496009211664399923406782405370232752555455715753405591774587419339420928041850785286204269366695565671390238091495513261599126839923350996835027077600590317125812025205401398957353349340945926016939031609114679605753476008223155573455130998314222513691740269924715078294484941390645072729356191427439480925642219044440516137308265864290166431942335559067767224144376215890523789934795514784117881302805318843621085349701471566755151308882097248894624152501005622514942532484917990329664521135230995270234741758532030245140402171864816822367338709581478559267832247948474759084242576258328908327299398884340477810388842922819159496748988051898424)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [231612340889211071657205602201924172893949634894417679362593840331388818176074,2525686645587860659281306335309,2525686645587860679074663118926,308311358410295443220346970,170161873994446093104884662605880506463,696981374102783336584288512229571866671202,35569538438201992591460,37635880019229707384934,3333000207026239592,20771713126829232270789476226218093,3763492480381300689676313409646,20771713134085296324112199046674546,4594197233455872115,20771713134087657903736380098132085,309522645683371894986717303,11419370059213399892184681947863272733923817602,295011108016880720856889519,2371652691982211869945227405971000016171243386550976971103130629491263221404940520,15543241092695361019697275048415887787002363069843901239210085429548838381914214152490,295010370147117771401083282,2535609512847940792173610350997,127330230972053134337127748196253759304150341222384309360197143940801983501328749948975612,421300393342035000868755680150140523106111844790454030790401079807]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 325971577056396821559293775159316666524265457322294834439016768533254047493265264268676321277994065296439042383295231675604045176810769730811767896033515290480186016145453664324438869558146730635184569974678276115990767262196787169382168872731150458950594818246240407063826767667553838916234629568733867405231472556930842500887276424961160218548082708619796566284021868692796045739531986815530544709728011450080836160708534800044221805678593763257942144803857879499356823413500969783549184191270644066905239412337296083967348387444163070350417815837812963310967000926223767686479465979482768731125334879847264198278933927747935528793226808680201776146606069498197198520559215683703137431017562572634915576238296573379848019926690461194440251392303392503433759099468178900435446642587826895619845904803285326397363975217005297186576658858525933922197837639474296928347843505501910680303371333162401870358100176787548601859668054200512625115006911191212055690865643876817756219803515456212101355226199075534807186403838452635933468808563387253306569030458346511626183728518337924513347905255552053699144762452169953703273329437376269407824124927218156925814110750374933020266361833526498206804091386829785909109511959078630041609257847330826724529530219482161186631761287223105271995911438380365704898105126605811885413596419095696096103742756339097013338095203143737972153704182546813182587136642025929087348985451602632316580184086839478059671414556727205458973194141811820801390397567326694282340164005523871322116143268987533227643501895099618440491548070042200341724261331296974601770860446839936782757484188520405885440732326135600240128230305014494147021252136955588347200634912950514449846464271270600694704121982033953191659538116848974330549164153206752945530881242162356122626132062275557917411576990478321524400527845141198794671154766189513091174429252131035146456877658746860018508808151620842962831929820090356376246394607524843708430541459119439119565606487268011780852498258700923082259942212802509713955842550185498994640916859641569171835856200604402224466358784332972153201400674168277827564899166037814842306276572843726093401264400136593764455782890935527387265300554629076021464515088377001716125576024426284094890696312502540086047310747671213844404805236413368652530484231072635584967133811317123904063919328389818237161667891906585991682084470197760745740306882038703281101921036059115875618092340070991428368971614811051983300798798466295784701213900333418561099310848990299056226712499946234879910084127804719641118955998180803906811951473250830861965012432638780511341593167559309638186825337809412374001737409356549144549823089044715762043230950199112467165277752296553813650801249655395786592440190020376242615078831854957790101789224528949504516099742841074369403777103831295815585256348482852625505003775203436)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3773381483992360453135567305367,15543241085455704875137664574738007727557414699998084638695940422461179620028900850424,1361274370817997264504687130654354963315486,15543241085455704969536972429548022342389100077891306920289435345432879894801156291479,3405132584229157799,15543241085455704875137665980808796454173905799214915437213217629388799179972631739346,126832422068420291262987723766228167950697478633341683211468911534854377846269105437555682,6277865079894995139247287602764854073019141612483558128623,1039009708461300499132597578141738975244500062915249835493488013224164802203545699563264424957,9278182700229442031286393836272290312159935487]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 162513193096597167515631604293786630268850629707512119155787573615298863980834575834704156039027506323799325504839135218278884681255761259554265861212941439657428013502017667681152414105726522659362823667782140455649489221023877036968470879947371498776490985293201433350492715752291028923557114417779801475483391347724478237244092417207640240716020121969784743866899932672659080711084446564102020482219554249159540891958667831169023107793552608016322557974947092554476074769637888258423154190950702160542413931974006143497300437252678612524465050050617564992333262785640685918604927076654386950043468936001021416713276070166240004156857627517275652930687793594671139784285478948026033449239951800031973692839908453668974405472265712163421636416205608553164954258674838708406938832333063420109990028330980654109497227375233267386066425683195804545169105938655435767308026397329427193562087182016064250028718137681918492538460325538030989886597980250427544418799713783324294467100231678929132611402760454289847162646652592475843425683698301206976890748906963925012996030540308723898054175454181544249360118909434087024431533711986038903397943588328692838595506621208779020599161375576130898797228299921330838801554890928721393456001178346394375712995102680517045041424586189537193378939813445170878335401493775193961721461278022598186316844549366475847224236018964193486711332852630547044771507762467554826445812289051234114924941014201412041213678127758569376310400554609216491061006676715391091799184321919501646965774414040688386181470024860927544723880850421639790820086018059099136352576270676625595702771823922215732713346424301279485887629393122338276295937480967326580653104369921209148570156422655204289250176647837677842022035759166144104798623415406014283276420950278060825854595999898035953243310969778728172183527706824812245485675855140595231017248946259939785189887460036562313126473771147889080802261068949018716684317197581921246145443594935901115837723396405602512593623766418057260178751640061559819420827791318434778308036528638644158881360918182588003928693627550605827213997149577141013218075657649882538938451486010009127291974178266826614327614994998516410541624844599777832622906865790176061795018771576276551526108527448038622101090496565177734935608858122864323230137879302387852388251165581274623376644073558321797411167171000061135612417837185362639356885702097652695787030033261684118299320303774891750260614008451823645219742566402511493081827369965899800231795664061561829702314812544520010653967221286867885496933749419499890351682065039682649833171942213914903970560225097450381544243551907695418425292032386926884144999544929392570416266456735926397901190621711725802990653745538761885059633587942091904717900684083328)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [37635699906023689305143,4090336455013078189851198176313,25962752079892577412450061631667258,309521760077484973330578492,3525939764424463910002218908733,231612340633076763955212917624639079419805315764617401206536835464356654365759,1667605126526050290636493359496918955715901583101042262200083313594710337062583367,370281917947681117790827113969362464964470562693807972696801295462,3621195402294607048,327668424523013,261151591571659518334745864,29856974738309073029393002677157132,281711595204945775912861101,3050424501049752422387882278319,265987294813891301225676208,230704401976304511762471746837853931748449552870456019656484718304865724546524,1889930460989886474790525449564401292625358569139647775655933632104104991756795372,571200534287309390472391665458878808787943242438340085125645605151984519150650128314100047068045640875519]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 41905887411635471179879638478680192273529556459632083240924310264954143754128409056009938637495093216660485848006070052031261488613315727003814496265342375086283939661540998511755852721821362272900507068587883636724226368685811675792982460705239073659661417252073025590808085510083110569243940653262411589017629618944523948067433659544955771036782738191258558126895602820048644585684109827482781122321068718784999740099432660359603241423096302239736437228815522506411266418406985961727181531081396988247290467861475648022051070518997960090738855304642203166366350538257359182484225417927690778725783584027060928539226404253273207374061439448757310631339068655679373668945586071115892470949351199552842613632636572905349326916414776051717153559452564673530424591253179413754643078909628104740078246481098966044471957398010429898387198477487496786792463811661989352565850831278138997470542043282573256608177527664253225639903079512550627414631432854708008993746664375508984393878799989943108071726624549760498167906720011505672690701646400578287790362769211337398179620691595790756422219002952344967446549519099180272414500607359715090448684859740850692928058432735680857256622416401775820716161052133977665779632353545169426274870963995502535640833356439009556523384451224609142635213568116619660328955368760209634487078559300884000600067836696531101719120156082285474638538762611256518881260633414557275663445102873708200959344632529866095961444191057987710600367656574902305590725156448339117767763339946422898574590400198536852503224408738574554048583753010501953234924485062975442514396111733676184871989435106104148092261937981785578919456358646994276601336438341076840996595813342471885209294458466864555333443411351178263151003115150200460250279135228980984380567382182417410655838998734725662951515301098691474944232032131537734142860949369822607938551041543190261184429733561455000911379809767740422378657016980196253332789980482305566656040534141051205918533583996023885869737589223083528510133231262616847787438208876616201873957253719916788116005890783799132893480040582787273043607625161583276043874819288399821863080337648200363712067837158960621708771774361363897570476359348295340363686051590248774434086471549060949233496136540268791325060042498116089611689647845707658347110459618428405309409423451993675490459751246591200143774663355550320964127630354643895659185386991583800455059226471948500999688349625903148426911862132094855212137723345985645195999454517115877340416358381723731322829445588607479441826387611570265733491541193732051650058745135098945266386355697956946662177227622867467376635806101952803756364849722227995219623320655608031332976831778674010512663086764507717539946712991106436052592924757190097018583425922630222035641738513376897558976902236947936465157023386453150273235104154994459417832942401997127704)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28162158444373108070947607263263713265346433336273127621667448530395086355,3405101791461588500,332092512812565,3723878398533872701730648800800,208709485307637860243042913879870750256,230704401976339056912906544027541593422561655867059810764450611451381013429878,126832057677197104548997613373725388006844468368621893427999728920501533299861476518018691,33208084960996975361669,126832057677197104549118926545080717168527966430026157905721780404055415992352968924085924,35569466310229545762469,1889930460990169598664577215554493595157993762504701334622053820529827717513887579,1889930460990169587142027797534950063582698606054336466166982869042640989261545421,15482310340954930267767919897870690969651136323237930223250347205773918153574040354799,93547479497851587666353536035258180382998642966520,127329805991012641058075590598473951659145905140498275559817150426547304528406793369042943]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 11562310437715328374838305168216635744710280978135849526296644288285808126068378100992484622785213004511510838702304005616489046919748458324461067453034675342111754573479795541524218434424664347599319843199717186758001395175674415254022572254598468060208260728258894562781521458086318191495055420785034065413159812780839214969398039278634103838923282720836925689318259023556949275055911611097848578374449970969681108945217155190995849470260565026990723994268144228570075644644516675254446655704654934493919795735729919996835267909458470734211313009401506480484104090789910006117313341925440060763891377045717355339167285927800979080330160250744921385492334028000035008612687093771928732415109654844880524715076710038043511808487274805440331640716969209030523231437456876637608892905640067378620830302739601745789868780878370478717323231642748122478194484919537405158007055682259863832488809760321239383265841298767138567811574604864671999137503831105525117444298456534127656752589913355806898855153480026834897174525286998664513420043516213886952371626723842900509093914971330636702715462676128311786220864027908722268626851900878885033602117975844164436401746910320175576522993161830932972424325181215909561625496951174682274142679138546273831362621551958174772214880389236224841050740496077091918691626495402171614041138029670844073818690101806373400382933605762085304535867463832577655643819980477609991347158128910680423258027775670527778402137378502249361292352645929467168631043018992487396450342555536582958061690954104187614824885194169063962262001474436959690783661678178680901520425880040738041446709664059037902472290654537828941199231258266094703445457871490521968007722380692110234953469067568754842868885266590650897811157815635485518299953760615991956007822353138588824169751059132769373535647644729843236290391442178448965871366602969600580631628173290262521084357151178340150195223984315109336531434579256779339650263696057511670950263028124391092395130308512991245164262324537772493486795051202225378152935613403165329939624284278968027772530842817677037683601499316546637817809316837743240693852979544133441703517643487004431399293965566104059277259835658659712094385291118344103678111895119331840772146588114060630852957587546328911389966867255592763595327649465974772826519560325077456886662789145899415404175925116410058077054682982026000303933191946853157683317370093674610086318852188192994557885456857701271404654445869439629255721166543399257878789324842766628107641590142315676531720598758588892069222324378223685242333615279081003329128873921588715836715666108136618093079993557175367845715086031265978146281957958593770886829950762995602472214836227568461508824722229758746182145391282141581189219596076944724562766630980116082508718817060)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [230704401976339060930423315128778083933434887866410247020851048350824704131140,1388480343036021127503721462058791622819915,3549128999011893325,3693384937729835086,276497354041139352359957419137700872272,327677014589522,3261452854002459377526160653807820224719385714171853291605,538792912633943,464029343170648,309521022117658833593450585,538793987555418,4197618765567115357,3332927621004279902,3333035391398330464,3909388381899210849,3909388378676412515,32469800785501563273316,295010370038993982719672421,295010370147111172987043942,2436561007091605847881825435751,309521317409705596817260648,253900693057180352771145833,3404994012745973868,3404994012746498159,551988125057137,309521021829217316309450868,309521021829358071515529333,393660598141046,2792522055609630840,3404848873453011066,3404862071351165053,3404994012746760319,26861179837989486837890,340889142706307,393665700839556,464034445017221,3188794843964260487,3404994014356586634,4629973125887443085,3404994014357373072,4629964329794420883,4629973128034926741,227298716170479831587111065,2900529283439935644,2900529283439542431,4630107279459369120,1584749446703605406305039696036,2900458905031950503,3332927624225505449,3332804475701969066,3404862067592544428,3188689285478367406,3404862069740028081,3333066162691522739,2416674169685748197033971171510,3333066177724301496,3332927624226422971,220749432961246611762406682744005288659087948165123742785433193911433929310401,26612115992504192394536138495115459,4629977526081437894,3404862071350640841,3404994014357569740,3404862071351427279,4629977527156752594,4629977527157014740,4629977526083010775,4629977527155179738,4629977527156228317,4629977523933954271,4629977523935002849,543192570937570,551988661928164,543220756857061,3441027209423044840,222465965343991384744149225,261155133346521670568657130,27747218096864454394091,295005056800169633320157420,1065642236214044088628962170408434736928309526981656815,37783111678449780801776,309521317409705588227326193,309517479982482315373723890,309521907705524752689807603,309521907705524744099873012,309517775202462693835423989,309517775202445088764477686,309517775130387494726549751,37783219778036588036344,309521907741557939702284537,309521907741557948292219130,152738340422134574384338631923097239920279353966843,309513052187373504032686332,309513052259448690256658685,309513052259448694551625982,309513052259431098070614271,309512757039468324679860480,20771366387544971171058219896586498,3404994008987877637,4269898481625088262,3404994011135361288,3404994011135885578,4630116075552391435,3405128185109561612,3405128180814594317,3441165773926580494,3404835679313477905,3404848875601019155,3405075402644668692,265987294922175630145372437,212794558642941571084337430,265991427100947728428843287,251482546378114711788470552,262354761052225871796814109,30108635455098540310815,552017923555616,552013628588321,285334240503034159461450018,4269929250501968163,4269929247278514469,4269929250499739943,4305958048057803049,4233759698275680554,295012584026615990945005867,4269863279804301613,4269685155697148207,4269863279802073393,4269863276580847923,4269788524017238324,4269924866682536245,286549955228785302863790392,286549955228785299640729915,4269788517574787388,4269775323435254077,286549955228758911361663296,4269828109657063745,4269801711714320706,3693261792425296195,3188794843963343173,2179001769039697793960267759944,2468265085219914058,3765255598414250317,3765220414042161487,2900529273775866193,3765255604856701268,2139341748600321390945778549080,3693261764239573338,2900458905031688541,24794892297952102760799,24794892297939217596769,24794892297952102498659,24795396701117885104485,223678138114639618760294760,223678138114762767283831147,281713661005989281802797422,309520136601859309996360047,251482546053851139497542000,251482546378114710714728817,280502669871783671723475314,2540322671742042483,3693261768534933877,30107626648762680131959,3981522957050462584,2540126954376937851,30107626648766975099261,26861179736819384500608,280502669871783687829602689,280501489100014571170840962,3981663682461057412,3981663682459222406,3981663689977250184,3981663679237996938,3981663689975415180,3945494157615579534,481642735616399,4017692487533478289,2535564777426914143719394918802,302259497161586142177214867,227304030166014491901706644,4215875087505736085,4143764709393023382,214005550966207418919862681,33945342142012089975195,230931693140413786476233118,3711348761387057567,288967807336567059718848928,4215751927169663393,3711403721937437091,269622632606906276981490086,269622632606972247679156649,309520136673969689182355882,309520136673916904034288043,3693261768534540717,2416686261009979831313793171887,86238320838236439354591455693865199818165680751027,23761586234516103381428,32173914188796843180471,32173914026069122269626,267204780931709796948558269,228496573277049315358851522,228505427714204695943627207,22286062947366245024203,30506893262559937046592414670406093,538793986376142,3981454772028719568,3981632903649837522,4629973128036499925,3981454775249945046,3981454775251780057,538793985327578,538792911585756,538783247909341,4413934498418934238,327677015376352,327677014458850,327661982073316,340888605835749,3981632903651672551,3981393199377564137,3981632892912419307,3981646117386994156,3981659301863244269,3981632896133644783,4017696910007615984,3981632896135479794,3981659311526527475,3981659315284623860,3909309213839213047,32025871844267962450424,249912469606891006056734628255709315578,3909584115639271931,3909335605341078014,4486062474087383551]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 15519938062323994065336629780050950215945334411020255969740811812674309186637256906302581778618158136902130655266467717441751217322020198701127267765182945777853428767504405688123248364392189405339635870812913570372040185003719351643542208632763717471570075675776134339311759284028439195159731874408189208743539773962911192605276333132368562047654532188727279212558079202961227907508777799026483937465599096600376752875615814437232315323860537380315624875955610570342182914196460386300088203132815474005864453438419679348089744965326472636025469731398637879382982257502649696436625418840053021518746423966229375108566570924204776676669126726246497405920754457488653498204799837014109579155129465895098860820425397335482679499617493173779336876290677992813875466073075255264512645267123366962076041315976233766874130902829075873517048114239784084356301419416827483169642398909023507900741018446267006733632839734589226426700523558790531059458250718275764343687828538539951209491632358053765675728847630426643281612763803799730908664943551308632654030617337893117070574595731301309342319520900878840423765073309840846980698079553850481566410079284932888208781560003122117682628734665295833331720507635033743625044628817350957951612022760948751373717972396029522215128620844332675362497467616329735002455173620851304986462337451954546746744654224566892670202521727705170945604866944009465009522313040939516897833468565526938087404157484986104588105579481270815595360363124025540478613961947142180464262494991723201743236936613114594042929043815149392656433230171314526739214959473235488347149904437797162351585565420649078491067596082477383240322913931813575284799344866153182670559611094033914428752638254653216087809811323804515299538937440679747609906959690311086079060862648526393205073244400638639155464894730398159414694773731772596739322043779709444024682950145476341778037725886170614856124668404439432791835991235709306114630978645758013522934427414786484235794800966461187508076470163752367446405820589695516177153469997756340706874880027824540323357311333691785386224754406206769834170936697380081806209727635932215997806685777486427033933186605759092065124463985881704434219475917983869485494377921188928863790242685263830396075497581085824275677521527081690930198497548845523899041524105441308784007487904354446512415057084058352892361946334464354863798041058723314019343767009207829084523551520018212321024356135914090111230047445166675734347417597889429954042869983896269369782593427136391673322534406810506353204323081015961174110085099779650791711491245040772933500551769569093873119537809088852268512416972788029768391660814471328975717336946952557212213819421587499103278715891654943269195422365589023306822306249353211979910096029913537749093848924352486457191640327829711176654410821981536808383903346036835525638134989766361419978519766301148760514049178424728396354152660572227952404232712961528370034026916036151074574009634291721044530689031022305752690240554358757321165100721085098714695974056937126570588509811124037556354092784781923351336564929573352245213658110181447332948613243977185162291909328414583615337282594102522747408522581328981397763889401322943733246879663802925915283425429239316163920682482036505574478964954626176149933942691159181559931516310523545188567786083594496737025629152451910851991943905483915982098687516014107313332351969873134034428699157640252509854427907346973110014528905030437646657034876848972424154003647769369138741905169264026496176362117773732369103209331327416418851480321236676764080096176703355062468874309772706878919307129439080888932666273227964977429414518639552191710079863293610035344708597)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3909388385120829953,3909388385120436740,3909388381897638407,464035518759432,4629946733313409547,4629973121592476173,4629977519638987280,4629964329795469843,4629964325499453974,4629973125888492057,4629973128035975706,3909335605339505180,3909335602118279710,3909388385118863905,3765255604858536484,4017688098882208293,3765460118317056551,32173914188804359438890,4197792511221318187,4197726519855432237,4197862859297276463,4197832090420265520,4197862857148482098,4197862859295965748,4197726519854121526,4269924875272471095,4305962474826908216,4197788097068679737,4197814501453873722,543207871758907,543207871955516,4450033669553013309,543220756660798,194651372189866627919561283,194651372802360576362463816,194651372802360576362201677,393666774581838,310712679712929322119512659,269622631183768794732413527,28188912916191249416797,4630177654647833182,3332995813542216287,30506576349909879917184437866742369,3333017807532868194,3441165780369031779,3333066177723908709,3333035376365027943,3333035391398724201,3333035376365945451,3405128181887943276,3909531336394424941,4630120480041353838,265991427100934532141826671,265991426992848141084934768,285334240503047353600983665,3405110588628550258,2900529273776128627,2900529283439805044,3333052994590622325,2900379739120747128,2900529272702124667,2900458903957947006,194651372802360575288459907,3441156977833558660,3909478559836291717,3296967015181075079,2468265085220176520,2468130931916423819,3333066177722991245,393660597944974,402469307433615,3405128185646039696,402469307630225,309520136673969680592421522,309519841453954130643534483,3765460118314435221,302267467199971058545214102,37783183744840985625239,3188911412866335384,2972668238117618329,3080825021809443482,3044796200899723931,3044796222643258012,4215745300034667166,2337513710559445538330243383968,4215751927169204897,288967807336567059718390434,3044734633616622244,3188920201175384742,3188920188289827496,3765464516362781354,3765464516363567788,4305900887143367341,3765464516360946351,4017688111767110320,4017666099254411954,4522139652303307443,3188933395314918069,3441156982128526006,3188933395313345208,3188933382428443322,3188924613448319675,3188933382429360829,3441165778221548222,3441152570391610048,3441152570391806658,35274102256442300449475,3441134978205762245,4305931677227500230,3441134978205565640,3441134961562567370,4305958061211140811,4305826106662470348,3729365358919303885,4305896488559985358,4305896475406648016,17526081815759774970297492456751826,215211524550189711525495510,2079920626715704056644019045080,1584734937823747352389596234460,2436561007091750084027724612320,34979170574622059414242,297427630913880183925654244,14442541505098924770530442886300391,288960574339203587943449323,1862017788374426322114429469422,309521021829217316309975793,309521021829217317921047284,2139411874859382312565744091894,2535586537648440792181857600249,227302258882196275537265404,261155132968157723046757117,19797097653767791632988659221414655,20284826289905448847676945359848193,222468621639056402794038020,227299897410698060177752840,227304324917506126621852427,253896560878381844193493774,295012731402221048802198289,309521022027578026697704211,297429992673582371053257494,178940503226575527728792346,222468621639056406016049949,2139341748600753815682359771937,2139339328978659500904604517157,214000090081355298722169640,1584749446704686358186202907436,27303343091059478250286,280502668286327467560158002,166828499292906827820227497280958907187,143567333845580147722294597092966449978,261158970233207414619783997,1328608592659095868902732495505557891367744,227305210361248067991782211,261156904197888751336833862,1203318877138182205433531314993798633636680,2179035627817570763241108292427,2535596211121753634608466641742,49214954405602879546486189882680746138786728466410104030380881,6007684863965195257139427475893344589495902724433410933587,295009779653006064391701333,355454296696351081051147556693009713717606681684029113356412666712,19960307770096206695849335431414618,2188940354106518711008780501854,709458572217721635233576171013105536941890694686753632,32470161141624292918114,295010370038774063212282725,19797810808792143845019493331157864,31879756987588809474921,1393942805972002060325963785051956774323057,287757109908769475543450484,2535598631334360073257549316982,2535603468218824695829374124919,309391818828198875135361480637197456026781775861592427698854183806,941271192896356183588349651919395711583684372801633471195536735424960242030625667,261146573588835516111668104,193440528647535644902179725,295010368723722972020097936,170161468177813165923924059079623656340,288967954964510066754929557,2367204931050850553443844572054,35273904049691459273623,295005056259511152869819288,58830838314538093676715814765549238295972570514330,7181498804399222298555642543334888899311747996,208704292347160039917607896424129577886,210371393944979154694849443,295010370146974803480036261,30506893262559936956520422124045223,421299389471635987807390054709514987247731041758928583233805009833,2535603468218752640433017275306,34536322565486465270700,34536232504485276042158,297429992673586770173772721,286533720436622982919668659,2178967919116730649118830904247,31878351864505069880249,4522067079435600826,8519837540881466072062855913547922577394647995,309520136169463166354867132,1393950783449644545547652123200559959688128,144753916400975764924008701232512704333122637934032332476610149205450275570628,4449939106989622213,37928235323162301875146,20771663582629964478425108410549196,309521021757291681923482573,2535603467923100116571523138512,2198842661361722366229431206868,20771604179638571621174652308571095,309517479477901026290975708,2535523666421370264075031692256,295012729672812405223932903,37044827386399963759594,309521907543375366842172395,309517479982480116350469100,3765442532842062829,4269801719767417838,35273453658931121898480,309516888839801699788669939,231608032608649754311932758244471842149278281605314881831869769774606594491382,43389803995164039797646577297781564443007449302142271162041337,23854134017363464790788227096026442738312274033753752954601758780335211516,208704292347160039917607896423324271614,32322587195657725953023]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 629832377376209482093106027852446769685848653557763912538956653521332648890413916081095014226013780217197061931071988886491071929486734516273815475891345052647227634203700955995666225371146723434228612095511955565642445392412902471349797505367672811978893457618051643633518296148060931456089118316690833950977111953141780082409080219173750965209413454756676226432251126750788156697603636202150084756750075509334403952669874653279491594492424135459441820567606214524151234506996306646710246660543249675958935507713553422227584597483326894901332196154367493875011753350944771813442017910216609217650886066090260010106830705526927431038780682551931875378990462575629628521715950833324467275909328256293395529895193783007461240184222413092115151363586624710911424865703567575628652944568878683036196251719310625686530479265502123833764786118349572485027144432863877098338436668026470162435879378061746509419674003909152126331490342352032286346623221933242552455697897995620928344722440095949234524396038920446889139319579994514555863056661313296686822284051523025310175313107543799898320194918390149924623759171629065708134553282209411924649456497515491080124622161947903966774485926387812717768468387391905887897557720986271310597671602436581238485564701176403905358219779274109900370191120730413001134685951206452489699227987803811766873292173670409250578998784269296122334441474603794821570731511285266457924532522172319468066765029470958467596394597865270595656889045938838279642037418394396363982477743074411065846612863063724357048360727741597616604857258410730101004653433961875868678218186299317846713721586883605188770520925607646585859016817630703019196251821395442920409736568028899910645889864054681518177541064276247838375608278905235235683737019141215347568817125377498784374633873191147516750219246378252734359993981667584242989938330316538133161425631265248981521390159117454012315805860972296286737373686202690710942994124585306206085648477647878384091890889967036903937881743547735047595460874400437770436886751388148748870833258053681915852575310475911430786074609596315366327745224826230592436354651735468769933116865717709411132726803802124409599374136610136950173761787073003209016881378155098215837388915482384214704573325468544002152624937835054415341269748391803345994415035136042800652433575720289190888765674088391901419479971463694377464085973956978309593040456918174183573939173654984336555691066496436503498718445657716001271337144151270749830552776117393494992341968472629323646062967679900523384630399209193364875802783854309661134106084221032168048327480958805530541082940063774138577020999855104748815527721028180740425773221860062743114921357162789949056272725117166232070136119781592154635472523685602985829792852326016773427036355592803142982085739050158754466367525407513509017702251634761293435873947599920299134400510133340083473092591486114440290024486264048599439137664746833653471791723430350966441736848703964686467375377314259782531702157448923575116391395106361536084497342776530545480985785637300297235386625599231368360108348087584972621074280003247653018759207757376784190085557586235193451227183987836263798072761634843730092039925603798470339629390767025252040605014751559230876148406594295520269405813961508079777521221675461343712885788911611070246331631809591763073406835433941989528710687106719402869444025070114123502797560451923196834307348753866839367598018558246132095853601529675388328680968887332686314171025974014431383027462218451338766201239752587584923243892130052179899622340712677761009986836245765164552495651364096669839996704653033544838270134132854262427423741)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [32322586938345965372417,33945288105411483812867,1039986664815961096132271329015916470617093,2911881593916438573094266002932913378189017593396388452587986483299425,5174007289003088672757377743691406085875572138656988808290,83085188219319142924822189584050439276,10385831768338971542009828029908079,19148654818123022965204587353261171,2535598631332954807236491756662,3723878399419406515654096602231,28558900509164714133691718383453304,2535588955499953958034035721338,36454964027177931064444,355470165798016426272619855178276841124025314948188541354164503677,41180264184307928168776379420812465864539420149657735948027007,4090301387899555467252321830017,227302996751809671010337923,4215789310565008516,3723878398829110705291095983237,3289357048356808596753262508123575001063601390627364777613995899241614,3783299521305050677263940306346,11154489357082678434240508141210932217217978195961314077935088339100255674,295012730825764712262682046,12488896484581893238355989401732150437699798463,253228318989209752806616308317693298117,1862077027363117149589393524170,227304325025605711818474956,68697178672112576322855961288889438056367640954324,691536856150730518290133063330027249911257,1465880603761299216141966263771,463987315018025158133669114475026512346859454572873191,562780808802323964241648645059735959111537289369011691,23192267407325086142427286178639445129693408231057424133430003728462464497,628630226573888774622311311698785390773449714075321855]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 54503913334994054405254308555294065499787727196507987425273678599295669723478938522285563312240240571385334008737950008572592581521808520748875564347751986821624770781926320549070008119709235571808151024642749532383865228804596810921020590649961656319684590833160499653945653411195705132583699574324302938592506482547619105400776693237273852835760160547151665333875247240737393740157119729690593893331502716142235670346615608702260259953936080509099046255075340596195507055613043875243593074514223066271734733759744829293179020429146842381556242116023924652672854757321247986289089751851456111018793380634534606704108212177267559385500770823627448601504246404071297486317620084822950118815436983941098301940104824903951414590278069961461452524298375815662684775197147389484448172943548621450542519199564214408181777603638475896676430819046928217012073006170886822451331744531375613784419177086488596320854264334689125338388928431028836361392408563088466347473024171300274493879151378714691364577680966070940774664212195919143316831218677418449920112434883978537606673886812525130454303269973478745016585093214992359177883891460226543215884361042073244717052703942951618910224733553704119415396224103537305856436644037418011862263075004790705367502891830692587446436743039491818466870684639485095546663368985225492499744721213116113518632195368359719236186820854997697626660789582140369184818059965242657943703779701622102553230492013371103138784963915998873317895985888138516054863651079393501102582061428786163542894023010673506253336222941715996763162971065348462772408737604448501359625337575440567143487572170948038935875817476001351920010288527879731507982303597529838324815712627959088866152689433239373693534739012549853778150205822084554786686046054779120105412920857110453754120350534124761245709389652698537722235584097284501062517065402880124310279492788641463134349325900541280816649337743813140159548311948063558652383280967713183222201632112551162941375574512018177360426700638261219585269707392489154208435408452701765840018534140181829522281280911644042559935611186061837735655207982381971503782264589057090020680279509511455174111488665603095649552208383957491106495016345378079656154359760194975635983108923775930193921516558676695671928086567002872050578140042913985538863435702903234242224983306667761573860623507593873066085367866220583369973484435151740458556963667994662254038674153042516968171975560265591565318124973260759452241111949818217131900148520108234270725277483977071983462264140268905672947556577525060330334697252902647940475803082771262171062066903490939562875340637175296795383967334789350732761733976603431506894796057364051649671715241051087866650825868684803868602683513505851538488491002056607456548310871620478718182873763751053915584599035618808940714587077409946725858857834187644491761072808812939588887474533033262288417199101)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3763492480381300654491941324407,4305947072536495736,4169488446050004713983294326394,2750158121240803327994916378770996144785083292531570030315290230933120,20771524945431133092949891904718474,2535586537500866839592181188265,2416686253778423729694073833150,696978714916476474264982386881187235284671,15254204377536866687000707178317513,3496068412215102958068530693836,696982703330590957036026642619962600998606,3733781910583041515824864052956,696982703330561238008174828683799009478419,1361632001597006644804018332090174765404667880324086216820669238364029,2476175091301586310109243393918,3733781915305984538622388881280,157523903292698228546997120399262107523,2535598632218290407782499501957,20771049441046023515519247469791112,261155131941134673973364619,28641307718628366613326958031062924,250273620558495683493513102,2535528504485741876639500748689,20771524928510009045533165497108370,243559584500018691752980798989742122884278063438041174659538503571,149919198636926663993608129,1904660468516314789473890580055134015724629946883397914519213540555740252052015062,1904660469731116517841499459542512398046217515223211664567556255688715991238461399,15602978568941932211324096349318918870487143694523692169430085197107793553916701067263]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2814596513338473724698276050418990349836617047232179586175364106592413811289698920528157246344109743979544519694393555966492499034538445543865145908243021389384608494495873913948113173408844494922624945891209196056788888145468287575082058340007760729731323881437232455032625216447585469012630804218084350621436202318030801404783554311191531177492005990146303515329079176405363667769000433752632541300241845126772670899828250406494527799614517106670247356031022689793009318902399732826717278943029509808540690699061031865820414695569849594693366427114184186030306633734704083291012496482801997086069100702707893730803412659769282539206868232884604255293710342188731581054079011770815877564056361154435092116821757228219776457921641563106341596387617254066916343348950618710211874641144916512798765521194826047750466336290657871254923005431606053706484400108091692012731449451760903635938497086269553405982036396850696813527297846006282860284966296172036129727338516542527433128379197934157083052562609666857009689617024392393872263899278010553025281107203189996218584631414318605253869399878408077369863922610826085538105814403298709033428060320393038853730610319629070312400289255235065723373409170671337651197457343901358555314718190403420211389522436488168133488216372723883658667498052033100582366121179691619830978202700643866201839568107682272650774353174691553243669133507799392130688410022503192755830127857560173090650748604072337793268305972009015017213443776962323366361067763004768835796181859497066995412952170968632115349915177589795851359110477732079433605838052623673265656138392365417743002712912804093241200215273073596129755144883419327975142112941776811702623718372169934198652390098135468731094712191304433316029544174168395560658272848208183343690067373373290907645513890295561503709661691848140656444056221113377586488484772528128122096964289158297067369820090147461332191104598735200797065045123146163150767017540435399941454594562639257215237890724980802762945693556270683062551678190595472471512311371632192826264452310243810512294809180264446613761400603037626977741983027578763954991697025995728769236235504996256832767726386556184784772102046029102859343896275425380632889041006798380734527053089184743626216824313444407078542121667966887241442363770896692827543461080599124906408810176668909704109638809511112138481074516024153156381790607694159756408039335881089173334316345884034331286756179661955706497489360627889457355380181542204461937519480549472012760504799474464781995549876368143582622312737825479875995412956995451840474030213616953204417693716565101029891239044837378522131721372644728899073591858002782731270685098205309989441051292591049221805068332008722076106310508586962490192773175440587696256592962236635361579652221632144666388194010893856431597528354150538532382659249825529176045478544499198202799667072204117166462239764099702571382011124452678414553771671691022768867896)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [227297536119247087384545385,11154489357082678434240508140943312383805297077901801974259077429890009391,20289947003308916847417791038866840846077706296248073898314042,113996090557604261764815213799852155108480255610020894256744806665806340573500,295009779274655323624327497,309516889110017677432473951,261155132914114527249058144,16949568225922994958199660690055811638800173410,116710520044939324200875837621009678283426745116417404300807613262730748905843,3783299521305122734864689219956,696981373615767788967665741560503438690718,1361632001597006644804018064470341352723549820811982540809760028117422,1862084287411306759111644629424,146231631844632595875175642670782007730,2367161405736433252528250472884,309521907597321788165474742,24989077562165677968304131447343543,51428000841637746715159013721899347747648145637078307026291129,51428148128849754674765699862894820892501231734304087317727674,95842257339,85080896432399607344208680686349732285,170161468227340440968850270882579368383,30830530401702795198805484865243585,11151712076953426178616785884384918095436237253,3050424500902124420003460172230,30830520495764186554722439661013448,3050430553942991833956418374090,29074608980639240210891,1393962748367875472442148667154574142261712,866419994675665,309521317301526822622415314,298631539093010370434976211,80392225085929375103134026126340267312760448666072,23854929335789743828502623154817225758792728203021641106875897811415747050,10142403245063541571758180453599724,5709671416650001142851156340091677618335435246,231611346660263305594989135310212635040631770322148020643435762073494848948723,1002331621906340688702414761334780864313361842621412055484929041511990399211614869383037471231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 81266510778957434839076411074028272226447190301590573696737496745700678602856035924593580484789233201655245455739343147283152015487814371256136599195332014447990903512794135362593709392117415068876729015304440816584697257918487430545412490531794288053513049983514860230233869607590121909384464075391614233283292371521410891671710224167357815124664739530733752259730388430803895949529387991368026976626548330967069973184840083007648341875912001821813155197778143329747860555183373596031254688585295460102825929425077771035957990792795181436624635887298916271383254703837104552774989598453212252198022175926848375369831190468238229825454864819151750455869668896675438189087598617395756376491444468907820937857934526220419047709357593375494258390711414952331255836469134158096948624084816119578490092128092012233291987457491627661616702359180985085890774610305817610623012304479646091546197967827637373458857785712669994343710365333039894301636699485222292101639482376754375908963983551257112465792475672906500643264063430445587654566230616228170368223757723387362719542924532896685472022998068147308312671836548372104096152856673895599097488234821572452392200495123578253901271267141766649775919806296514884792462477993387703139430558901590845685673387597062160294245102205922152715984343993313398385535036845038209505895279315689076029401653996012433452962830640105025723958826775335357337437197829168403345466941017480527653755532663949385808164042371300861527499161920377317470411747091243748938223225051215181207027620270007289076507474093783951428213598880383849898253588404256125118055457007169677467667667933366679166804735717389534084475777673987915954241397270173740360313684488172245194918025167277357767421119956801351182738691025989427523831315974658349010495055194452236259512138304535585971978394929473471411737502759823095515544321820113447862738125698605422275331636557763900841922822795764178606428502456815430162330137061937779837445532684513200047958369164138551299828650919160913774372345579010508275362064297294488790979851799163240923588024968684853239086987033861181576135588088187304375027580331300798306683860850093893810952407735135917505497799423061044442999058099437777494023625565909462245843562021259850866186976314046857387786144554352030687134387973453524708852926020066208571153932922024311796769868705900020309936140016239140898910446768948244153167916243376504145612496944939546839545989604086815254081014285992066416858366408369318638502327576375296947536408963744344723251292660085263610667552184944280400045445792782419988427982013250848451116723533982380769947452480712788662120652029211388004648008754501751866799431051021323111854388251042768027806601022867813208694483221812769771392762959008646538064514317599256512572530229014791021998939833275020540897552622585032748945185486888708192176731902585897391357782688562734786859908231215951649779669741644774617066604570061512541)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [14935905067715046288793135110071402843601227389133808457969735773547218539281532471809,9813504042794500927569129015747376431374977548,2139382849275256179978232547867,261155132914114519732603420,19482031696802539784733,302793128445044410181831210971959223468843002414484510654913989150,2139382847946568092348486044266,2911840454896214044924233521674599397136970939334551107658005516274365,17670142330692050580447344558256856854660988631052087265989589252371008243,2416724948111604731999782226677,46773628212517074228457896424602584938600830126870,127329563090654203885501701749146470082946971477950602045150649990841754977410679946103590,11154529808522818195712199976910000294108508834343756450004166744717020001,5709671416650001251793506869829949262826326883,13252714622777399294846637967106183109110130041771237191567721604227156953,13694426388971995377242462342291912738067001015990141931098123154550311921,1548226921503637001992086848234062802713670064184389299842154591102433065084302235616694914034,33071461549452919052915675146875436679128965999193234000405798390793761498630325351584321837019253637072923282430,8144334741569774345527241710953899280560745851668664494345045089879631936686076569113131055467519]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 18076061716885239111870133580551990875874594050624577536016681697927025021487686586542421811939328940866428852232627076901381696432179294192453991034707539186627216541152779249570917749087576959317753384000753204912721920274758867375338005112944247465126256653656776753365390520582773034149215431047536548250458234441438522969707714809929665878688907748918655816991748680942416566715884534104420354618384390599186759946460494071044233951518217525869304535775120709740913228214295184271558502637568172182342315929752732713027239316317187446983337924812158978374226718758040868347324608455562126898840578511639643150472783699976699298034188950199146515773194492120344530387889766472752309154079869145970794150763027168675622603514609124123214045557487738442135105288391653302254487762492294614608696092508596922585968438739642745537611992166697434608485366076179119507330413304212148465489876533925852550096858437143728492779135297524915112013668084394732776872036765007425941109097369708958476365805167317578132801517746724032912546831211809823651793745255463387497379062208193445867978861739949137399770699060713392025395334734548929197555591082984916703475092957430117427004086310648878117832114011996960429795837862296491025539378818865121828340298778176480539906686343825964850646888899852954028245330149173449969568166529046269078209844181553308271881888324511243163368720001102152312069120713269169450536636243934815384922485986306227854243391163658073794508429804824835891657527397536418919095784924152418259218328537718255756088008860741234572466927022527763181608922747830545038373020795073284334728866176918982123966887817121715740479229860443839955245694799488468472220216313752546806606338892879125030173659324605458027935044253900016584465909108351740248383518387720272414571501070312322363247036827346480621413574678633432793593032348028777969413723782530985216220511217252889779225903340648823274908070334787731243596459466421886264997267585347874645160658721939533726533507799061063035038449923262086877496105861546782227989476543798806634369535147494713196586843518036562528814400581505295477249457373353310318545053735350971553764595497580143645507673234238840349826690593124208573940386591891204639802109404948317910160551594810696525487888922159437102964447755047542499176275515369763080413010632224411842777827225659429249899371626116898111717464254382470281094438332318534523796181640561407335778685661696086080949646896530565141826971953876596913184372794329306966422370790144327526242309298406788803174863005210753297777615880284658638777220944165974121981741577105568060000463770472232675101401995652161963155813040980745271856836476491820261769248866035749703766986965518142567090172986661525214075289964040857115578693039110109110745717551857244979208177975509097363433706637851874069290357973700853540)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [166214843944947100195892276479284384159341700169279698815609359429,1257898213499503969488221260878,1393934830117289168279579051821067371826353,1938453072505124126963317885601132298521782,1938453072505124126963317885601134714440887,114737691729584465452782662911929695439584364416185,24106547464056156491143032189687613212741013376748757138427066,231611346660171157339779147771851956766408558693868987434960281601147326844113,34388009956585592343834,170161143768209113647870513212121173277,30830520495764186554687263879351582,205708359563093253694688029201074975767392684095331428194310049142,262355942148324517217062263,1393960087964485400333164543738041089019258,127329684196212642148524473257476704573080542614620144272372655530090117484201296154217855,2782961748585600693330107583873,231608143899433015178252711939676078544066654557962174855976132608233505836458,2582517101502935231260728623262898601304629720132060973388588228179517691239198173196624931186635609330151351070130064893,162183666086198072027635503972758474239]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1767573425226499911098877484228911564181250081661201075264610314741482737143630684017090748326873150943730453476159760824994714147640621254998457802946605964545779589776991986002740146929614030626018003275455448695606173747379945720701720807883639654341809592648317454479586278635217135627155095182064164857161677288728755213775866368887215133575909875650801269746951808605499163605538236041618042438645368569865738770690704202734340610623358341937032289864682932704290788730721455051160801387081916885070503012979134946307027909304945296515985702562511924867234032074869000679157107551162059516445664083247718849804672022012969588593144830439231576978945282417608698965031580940794669822350785952012964772419404142866518047205173622633492652356282744305743383785449584542650680025238484730213751009612490705189742254648365143035091316642106616001154710657752624411688312165406306737582245067810976353710123038268608518437062229760712972011707869180322900428499264791490508542299765026870168762756168324454568463992099571973626286185823452271305935985843409837049195974169277985148027405930018406724011263779123637882688219563050134169368329104257220627562492536064654775089193350615603452351975143311572461291755571128218661597796191226397311649829156127693359140517920909302449675020293304952001239383181027428302589011086326091092429547602829425729821029205111428732951913148994424519906809839729860640888347106880321247867844343575141325592018805866234613855188977449042709068730279762464752636323852117465132360963959990577320895699391386821587530467515414683619264631725594399662141962031410701647487488834462469742553416718611357856514558138553976359286442273981362868378087154071431054265905139354541679117658632982195259142134325929372878181770141691700113152892183898295516736693460306783471807897502880835898095952648429371032235742285986058013376790915758989507165249685322774656713312863468575864685973152012533569667366186340467400416927495219712159281559650273148477255160551587215394369926452107251902956691175727265968777432089279544460271051713917208845693407457009423958760422823721357876618883894633735614182476062113004574720907850262118408894796947592064838105965585279381304955114088135148724890638357925470891853992438865431800863384420632982237431631667593715878861028702137409903844811546095463784927210604478277465975301087150088578865453254499723111228393468906963317905241599804283699111994100085580270011205447545724163967890912365161572905205522256241523498042509908787024815263164959578813682717018192459899485502424931052590922135087252624396679315564104926192610984738158033766199793050795895811148308029882468997357281370868893032594529912690391754264621487535808402797709449588356748125718508839768516478015444038148753454615043482315244411072021104136447528799916024800399505077482535078466291492149529378701188615496838613846895864415587228)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [116710520058419297534451157518343141225446163716597379991560353775882875326090,1584732519972108175907804958388,9679220397535906300379796911529086679696297769,265995558306801545015480151,19797771170528532677318195191369588,113091575288379277637089164435565532659293426335925535555853881163732421332969,85080734133473633892297085828121546734,295005056259517751550955504,43391839340823984407274911095661955212623817317220803140145142,113091575288375985422770988829238516064456742379043618192470368666911097638911]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 42340996028123761782897850083096649008222488441797584583500157771910208068062057692830066374466733290492469579447859227774031610496188561258330475704501183882690996488769917234983103052801073114866626705143310087121687194466557201082256387890423335480759042128204165732841194138760903561658872166138275265297951179327691146137139053697268898309194547590251345082309152979158548631814870417220919555123201448933110384317712188450917466697991157770322396486162954991987723321419764110301172838318733873385336499747353030432052459448525253870056368742042392450592034341707728417207748583510894737790629390027681523460526607506682005605330912970754810492965466581448649124961497945110797780196848750669415112483024557345679429707384077711392550655017932367092625779205069948551696432093184248149388441858496358893371493553037447568743576639297023657093748697373645494519285083790950595438471802636761475157056652690734929857256507563051025178198573732583205396285594733730402414899467445490125377843413527185997350016467195202470367552681456014699770039812168533988627787388651894523466968111504141931261007339490165691638630657569954862908289224728570403642046614641888129504189778094324153723160700384404855474800930218244408834881747055290825633750000003792116340508461681040133517122211010436036715299706546306042033248823388855054570816113402274908599546809137826436361202147690572191570672246689756493937576235254137229210089982325326318860203795725682982643548751539962381099253528708197763695375363589426006100671675788684248556247622371748847371277180782964852177633919352029075665449577751868928774204420122068138463772996115636303076711094236086257839599321463427065902522326806152609043545779175380285813031042208208046676661828284174466891087367032542012715902707576744431600808392198614207543415196411731914549040912028480294355583974159873431764596066408683587058893486904550379033560193082560265411591472193803921801901107917011845575836110899977494802576838285092178290464564361924886050115840710080833373346949725888424820943655556488025921375719605086562129891299065453369743590314059245666266991405329615095365684592047485168234361355131618943701604589688012907162933253979361799897345691178388844480434458993706432858369099896906379936279757284762239335578631458245723430641267937831128439226111361429885696507455139388579827963700717008377873296105967658904113826676974083693574014410913773801319041106581679116666642476399999112263855444650153630709519253659539126660522777184485503454356753319326279274252051686037935273101036169697923561639855654330072718526573490609587848872778405912916448653943024082469010068514249920573335538472078758658624227828027412203817100284329966293803913038709828927596744210485881663586712581392278159750797459163872371622988652804039235531721620419927892882359388032)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1393942807676100873351116559730264211705870,1328605934121935062284221904639020842504330,20771326816993160454655685795008722,1951196625802976387225718542577,1393918873620333131518072325948001978470652,83085918346450797260202215567088701723,295012141034357510748787077,261145687928841642823143828,1685162881540859934266884335215206866425086447117515327306667546268094,3763491271455481050865130688959,3763488851832612105955277459905,1197877682986711452574676564711429924245969,2535567191292615268062612574678,1181544793744917279282357325100405435978207,3549230175824269792,2179028370720229602599917736422,2831084029463771651956614068261038414542986189232893945545417858769742634590294507,546557873729396496280142762055908504367145942776304500167542212633436491967908781093076480503110539825663]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 10702634296368470941561255641036846633655993529864097123331479604164003097793774766177506382473833493609440044687758682827654218957922186285772933829241880827059876019847195743557292291140150006053239804251997059688644986177833154582452162804945859222655048228068099507699944479393509687720576346404741644979652654723936014663764507039671875969784511279978961500945937217854550272589304458889152158255075525820477468548186951048411511692911017901054478611635418598309002010308197037659205467118602508076013426511140389605516303763221954595630512764809275957030198883779613431842381799195525532016881346276899108939840118570753645409927935686448178626250674543679776053530984923972595814423947930995171734066805540475219418924868718212271129254000168819734905501741830043578302531856107131636006864125083104446542714926906670390729141686086389010037002308367255899659825567136740710633988246845904608958341655955353629755547762504945535975110234127828142308318208254626828080845497014820704815807267692836901171364316312170808327365079140018717954105521941932118026494797017353071754529183192746365308337900147074531875050394681274069008344758236449133274975675614919931303301993530254175035524611873774497552817414699379381415097232747271742311447044321976395995476986812110650410543802334812658579712639535034258466946564067509354887097022276763554667365300192296266473688602349963099176620138310657935539820509049841279977543364617482748499186854858211872988211627579941316922298001925486588706512098661563699123880440315492146573298064293716748929893214522078853794297527167416533498896938469056233910160273065210583818578211778059002210613522169961239120285758558473188872087665733708246391698928196417990532359641187756762517853700845917951808231534377338263242846180132147452518229267816171676989278286646737879082604216062054852689014119347463295920923245771767449138520147716002590297470388006382630293665566462198026879408174548826422466136629495061115354681546647397381895217643078268414690101265385801353115361286741084214088284929921525698685654671818398070328813654263821857780869615755648823384285174256539316080255131516912852122448692575735278199079704753955564575709474625120421201715574931636049457405571136499493040811539243996460020876461773625087270239164419463366120613756903509398433295187846035777766739647278110169085194429645920777910177733455038176485403383982570976725674515445832060600020772634769233271294431450389806077852740830031599651728664290397524031861738761288233863311281716962697685934429848353525373224631383205169333131881468181426244431084611585034093187845815695597309584219988958200649760151028859311731546726719350442002384127010674927682990206369420191566285402424152854057992884637116079153967932557965415734666218611508184928127677983012872301020135540021964023320445268456944803496094374826742980)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [295010370038888412423049770,6141476121520896650577033283509823194215771287979671178356220092058880091318448319299899713802810,4036969711628324253761526405372408856258170816211086367325478474148656842328023550087906150863012582257742470,70711110351969757193464474875387740658866302364107623065473679,170161468227340441263691931287271002769,18596551996449538069149,1181545458359034043003303061292392625394371,288967807336604443114197713,11171279979939410185213527226815463756354000200925578208413001896422278563915928589025,1043053935130373095293746163925855686798213930051467377671257555795985439047512167826422125362,6141480195593577850029279301075181986600584889708659098772038675721312684179043785423864545301307,196324096657625552180371548121350067386596392021094996613595516204190418490222,51428000650067400160259707335337842630997482294637105494414191,1862084285050087471287615640432,278081128415299336834929530,1608230006191720801057020394787307244985018086027356644009382588653769995768189823,30108635527666307748736,170159033932141247012686231631111541638,16876708012936655694028344369107849,32468539656637070857103,20771663601974991489778396503757719,4193041032183741798360739711597102032962933661,5709649621961383353908069061060736727443624864,20164396139865400861850527444300100324898206749025479634465162533167777261139232410051211888146781292756436335479545135256575]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 65422642526394291066921915101596813845576947140470537106602996813304003824716821363126740555930328006487954907475332859112231078613669918304109242142630085174207617787405158568048475250539934427872040401888346006150600559136107847813954598778338954876519825220635901949648368604786461287509482224799961000477722000759529557716365507144502312224387468759298314845798386526935401067441553954515981277990592347663065951018023582251576760543765467779163803304941576899109228671162774647429386549147229459072287878826426456431532887038058401422645176101573568191209876549164729863510795574893982685264708880399282253370782827112664222126396454695688307053747261447917071719827812666837521890929931947225406975830038585182521964977608839194784477371454320449629889526826749197180695994004441947085888333491009881705444109530793262392655205416426132536174812271837219681811315547359254086801436459219192956173410507151487261464638755252539458483149898763658905337651607955677931665888430862065632704448001672067357715690812916224446191775941959940698346088727782868057621113218124219738257238851993103241423209382173506388113703352273134938374145310833370750490637005813548031087575536734067206354907383152997369536616041401364351098017615012854146706034916581059813644240328080539686024340168277379369688213174009283017521663625297405895664163892922289105655897837918088559329433805601720223252917532213029993646252076483432684139400540593851206241570496267932312016996270680663237157718025236277422382431835051540474809868916069539297495362822434167040037459233003935217348262946281442887384606719362972766493535840709792388123902728518297884048223146387658600072766354505241517151460794316260280617518249527641077789670655518669051967662492311147570569888212831216448852688991031792957243741739007671585971406160338673190073392976452209815739731688691730970492788667133990207898489281614089347108193060234675572029545530386500085741411022703292509326996534471930475711659031802234991269524851662428522243451520815659517118327284299038618112762105030530320224543677188029844638395564819145351759753595454603418975201554044322941358268237661358009791944923477471386408550373352728610739817860672423273534136965028483839232839683252977907896854260000768428233826232827479569467552390930955672974396244069772868466031661614478771890829342224923022447521069425656665950954798206927516728759761734589080668374379692632460035815719146328995482340589667257239424333523790189906083395788723175254347680000113235465631617613882385635765532543884738089425822866818957702527730651875584395370434103222654075780267233915761661705182515583056689336200503969351797323818109586119990127868996625608540686592361354551829083192772304454823647796569046564689607563041585799596967339169749159860131274065952185661144952458548130291299187669122963231825739947474222561786019904861967681336)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [85080409535697858466352200908467622924,15254035992299359008612283017778195,23964494559045044028628149904130873538515328163533854553706628565356926176,2416720115655601801582084773089,261155132878006552507340008,113996200985542517998576806860026056570751210755456169508502346958271076783400,933856878473564307444341201797333455159979528949272559678305821277619323662390586,4129908222390964493297386673468,6277850104617218836455977900093820156218957328314369070409,7650155548455438820068953977075121763964463992269801652751610192254239268842462402001,2911881598536998469509854724351573800413153634843253518967838896969170,1630466612662397574081878045729185768630579467530811582173570388522475399233557983,658863766751302286359367580386674925917669,481944784253094960653264939527957595125423597501044201,421122322334928481372981568698992729592683121079235308740151404399490417418409972614392019253411331593719,6277850111194868746083527612241057566502663360899879785980,1361292982525174911953894348898700741989887]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 13637278860176712951948101045420776691822180666117007044071737488524676650486414772795235071264886353838985321769447339344693778836851563241052356955867237463104143155478011266841259138081859097458400245477574989661407077706378045633511321900364298261632454520785565392443589120736221405741054734052983970166934114949517601679073694222946248962946464651368707571660164907584642957495579704794141806607422907970865075079890206081502982356925271214688227432473766264723034338607577225108982768152417393751034506061088032330050827423370133205065867785390054809135426686424733157352480176492416764848287040900241092084727650714294722914210270878251451883284843044907077161029834613725121303801612514445426332895816701237368367572473524882526604171581300433212094759199689201500920759127983099102160731137145129853797202873622572295803796817418659615492779623694846841328583051111177492508676395598155287778784933955573168273096972585597741787218093659602551922263106735018606612989193144253045838468537591854351418948453714649748346069709343317162450977861229221949429301555134227182419438510238257471137800916845234908611949132869309014711808031412743413371858068709755505660147849958766966402407172304918161439964498573913731347400967485772945536125584948074081909213858136350229647011751630446722126550001669663381338183443479436646700123380430679715719312787715697054419187566242043554940806387192889981956224347151332900294798508261517033134763363641460424849652348088147812950501306432284676176713178728489967630361888344838623993702884728217293019168420079669733345779240716025133621852217734622727301011811319469700912645642189914576264798457354929034998868420412733537003700376518584901394710847762660056609110604065637773323786362154064032875208785672100108882663814688455617100732302256363170827617550399467208513586420788377563300180636936017461121634269786404892839175482008288180825421062134993456735555500479555836256916769964368446838227033166957659377412593011857109128747829408244893087128210945535340818046910342216692981310342905905014623087495978235844396747193698953876197095505895947189828065680745120494253138100637701549703587375153557217611781815156615874853711688871718281189495510243126085000482333179034237042154878781450397878209699056035585519381191665627658084830063566837746233682447672603565307562327812131967608424852729073029927088698887292598239549376799237661428809134637332146558458461822487084940327971323509009837769185411276619046990265993587492051025497262679599573281938472545396377439660226766927752733976168706806611737742989631594598213741234763515509807065912303656686809146449570588906804852875647945206988855200410465115003194817852973506031592309439280650863147856984419206294401806351289600121622860098872918574193138480446836603368831613108755038816339246063625554139545743198080)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309521021829408666232444505,170158709324407545182366215014141843036,261146277720231247856031373,15254885853956009137859212679921256947897882289,3109858921414632362678894286543,43390367968488855211014899051893288443801759119415983967721169,1631242988206558654677550305041167605077812158272434182344460325770964,309521022099644417903711959,11154516328548480210539883555430879326936398236612201215548590233774872336,2060182498991701489093278455569,91377576813221301733298242692799956728894195252050101550784183117034958247751,199028807865994293562696870991823284940636109311882637869131812938966557153161,79292128867899163831297513368501221634814604498833,101329232572008753674058852390742862689439559750248411960839476432289854019543,19148753894433774976580748304209893,46773717312050034802692569954274118933325556832233,143572607906006375960495949702813734891,143573175942160591869517693272168617964,26946089452044561142299779725178085871759118172786391394011851871114909687,3451228639342377202266887533109472326681313300870387022111351910193151]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 36011806060839198969887897716300129028413651264361708507614882861258069899933432651608932642706741392649690966148971011389285631419009434370971473580329270154462461374110972304163901254824082856942538473711760658403323730993829409275464729059786876172511774320942924330137964332969760543871825784060556667718860195801386448995244408839367292128625573402262425205766736733083348057063936373312503064791597915592825660674506513040469978759559824960542326386966932527909911854645955158728117612857141900088448341212933928287993659975079586219236229992411870386723939515779693337367742416705815033908666268994677323454587090257481058930022751441594507338771736247346068751467468216023048767700353004599463488308315410618689971879413261369907111714939579821305996107221761710310005889858206033134087535429225014383702016363363503460969532997647716839147208057287596819089271146944429147433888511201991193893514066786314674853756155295267666906345157198951772348782922543831663578649065288435622984264677789093112602637055148293553914760870281008390516400212595138178159358807208454854033559630924613543356418712612733569975163597094150062311936569786183619907380903782392715380947286340518818760419878667956039487534036962112743891871580934248473864249515205337288268189660671620139821117743565153457412851390826569770022816849527674755701946422754891404194442067166524577588674791892116677488998899330573101817529185106982556918167996992085128108054581713242391750552880632925211821732049475598440137281513116402271607687657117894760607065814047397742419852874236164515584437760332214104042076244737110801458717734419981592002811385669390421902697537024719766961095796726362142368282739627550816717684825242576453665546683043386836190296788172404260956745569959817567668884279752373315361350446227772373671875815283710299630790431605760802618162185127409861309111951186672006875692346631476667191110290812487764091883317043814105658188533058845407922630398013985670007629309312777455816000780931237359929095716003160395357121240468887277279362893557820082666103955200463061461455904232813767938407430767123643208983557576656462176385631084055994595442628122884107779276902780196248503927221203615170724154191595738174186002295095672170559797973964332767209721447856550299303388346713855642009379912152716121319605921913593984369667848340707348431243936643275350814488900834873477361481480111214181696251680866138296583923368755054964273821452960158555756618298144078257952885691105104510382638408808549740531655916750567165842868136872674011198088746851075189739935738081906054388007629446957992654730661027120054833715081793678649957992059520299034838193240515216456986049845980564904785309510839608404468528295739586598256070541829817299745947685474037608618116586611755448220850763672714683679483404958029209984204607984)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [166214843944947100195892276479949322764920708729547237691905693778,213351479155282400882130539420792576090,309521022117447692461955164,63663506528066112062424975086989316553364603984309861637942181662614809488012708688320613,696982701302320283691474797989647942178918,83086567284490264807868770145950029928,696982703006042657753380574843540115314797,837499767272462137647906408643216263681780263016362796848904007374916456854739061,309521021829217316310243447,22717170371062338806881139238262942,13363142559388128499118491367432797061815941254959304693166804593279129827,1393958758249473996462976438667876381645040,27747594198527414205355182656903491,11154516328548480210539882823966431367954902291003724644083594082637732197,1608234530534981390622711231216912114690412006340552956276982296984556438978451929,343771569777608037888307876060284844966086039788349602701572399729635705903582,933848736842289808649350481956460067330857890293217954539259110960183927743076861,4505229705502096705556705704433921381594978815]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 118696940803230211109708630092676857352913780174879472440863125475340173914238832834346353311000700554988969860668046325290450210726585876396474967915492186962733188780078313012576507592328265967289281195270291285561592386833230201144220545623010413073549169538603522211110974494703738592067350498875472874051702583266912106807015962969376090342975077151832647929634581328221141397819513292646540377513571114920647921916778196890210125256481513167427682041720353932423487482319896514896764523082108518851258484702649471498079765664079176561968830857440237036141735691330235350028463693101806400418074460114003245765963941426725081961467830032793863458192704437296938059978992456883018149386431328505214164109146398159550384303575098987675388485575893434173192915616653579455914017277176262373730523594381038425952752927373131094420468974376204606886855560187171800243550852790546533193849892779737679816558709084559488245615948381824023006224882260691107720423795975579767434121986010542521248152531912376823725915587950813664610427684270548579248320850946104606689203325332434828258086630251595641642602302085400078850349632101496954974088103430800676346545335157582164986567447822067666066470237194043371681307542112468993347626755190081364486658589430506034382888683442601808792273928541384409025397943864745096440078081993019527260877942085136669473454976431917961635145623812316494350823193990152424523799373880398195404626389470187047772522471881451634380966310602139889882709232726193437095854814698742688194030897025223408311417323882901027441433961182390773540401708761200606329055145890070553984474742318283477349548369058629434877009981264159783147426371174973090758430334505144449554132642342156847998594855991094409897798606444683088967846344098564966896940846489237123037785757485997236834393124546892135700478308715596307675628501673485311829515388163640900859045498828780619477056951964854154336240683563410722702330297663426137975851340100409133311549442611392190198815502277184755051249941589415025032002707507256055398477270324148816017036670335195860883580102163875346735181436580415636988752942898523164125536961807662729969601055407280379255051823442216322661606186873856898131991668944644019852665077803935339692445281889679954686725896409781978960672910326716051512475000634827413839780429980183284323700025939708342318828396438898569447145242306733286779239648781937739500786841072640719438223887051549294986922073814157687671923628574402537234662647916498122279350019507480864520432396181187359627199709884452632330371188841610570811527676311503917598412892183969219850836945539099740408222199234313370463384785095338203777280505720775434871651205980779432686406940544093292564350252493700910394298957837681316312215633654184629481630718058885232290415760690666107404828191997240076823122977672472289220948)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1361632001597006644804018733503589003569882320425099150347296162601484,1361632001597006644804018733574368400828043099833893762279391375809037,1361632001597006644804018733541701293603633007341409799965941627509263,1361632001597006644804018198285704238834926923567417740811463890721296,1523403201537956095498882155419329555941215814039016883480792072870417,2386233390602916848147580341874470913096003552871630519169249882298898,2386243263630260775383833271689566257199033449286824320648429973953043,2547881174889680407696228817999835047656867382088189831066636112779796,1361632001597006644804749528956412623928638430863166677418237352892949,1361632001597006644804749528923742192904062223202153394504972768533014,2547881174889680407696228817999839035746592061801039039818952920422938,2386139596843149539403177508631065144117219536927289405117039011584539,2547919022900741232643685458783373616365102196292920442962020856388127,2386121494886776568928226727477717263615044515552651104155248976091680,2547881174889680407696228817999843023430579416548657751240133761456673,14246889622657264517199602984119597231122250643603315882728484065146722850,14246889655568761906060932314250860831952199551237669457178687025373665827,14168612792238378768935,31879288692395890235945,37783165745836175874602,362053187211127299071184210268345636788693006236408341918164081195,220754732801520181580539622922621765935659613801888387562740723013810603055660,27156814112127991044653,31879504871771583699502,34241048387993196059183,362038523901473435784919889864253023679944991134090073933541956144,37783183533699854129713,454573966370951908428536371,454574557099107831360838196,454574852319145377717312053,178940503388830470720084534,295005646213127108222671415,265981981647278481251654205,302267466641313578116733502,297431761831604795537119807,1363726870896875225221328908369943783901386563558124323733677066663486789580380737,2816176700943394721235195959713907339184634000920095060009146659431509047294188098,3723985993964926137250409634371,30506893262559936794384235247721028,28558900489821458207910286819383878,30506893262559937262784988800768583,27747505070472248560534815502555720,25962752021863695295031503525567049,1257898213499540007081870252618,289494359231440717230570773705744401883400188043912452403528671944810187348555,23041728512206097356164621438442060,362043143848350680381962073005268504522427242467697199462943447634,3644646609242095470455102659155,1267801729533547841065360972372,28272869465347300000606246285869593649341478919398994865610236458734606933,236618567105802037540882517865114786390,30506893262560675132528142214421079,28559781940609966855596449542986328,28558890586301144014957681218443865,1040019230171691080839106987120461500537434,1524572014448781904819577396587118719556187,17525824365341722594201208133278303,28558890605644399886687116328983136,1039986664815961096131680979109585678391905,7589387860024026645423378199108126060461454198251152438316301281730666174879623174754,26043852017422370636793523790076515,10385831803402543199727897004530276,17525953113526168670173080490629733,249923746626636680276862799100389775974,5665020908974968165121436013098051984715045479,236627572248052661368698637317915695720,80427462394501091991190860925938227817,109424226581555162702977444824568583884320402362093535174459814707982698039899612346735210,5709671412660775662653551661583467309410605675,186099059679739055532524649743165217388,3723869934872273547238477421165,130083280787847176921644289845547976091977421314670,8385886066379031834405316965822379625117538927,1685162881540859934266884379816707232777430755472605332852131665959538,20289947003308916847417797686710631310256008255780330414430835,1363712396775184779361583338838682936056124411072355114496295319372787500768713348,295005646213179889881766538,343771569939379237829379935379711902138489220866689798891329718422221036345996,855424878402190,2967213710156208716717370340726448357617290902322465528478,111947930271,873017064446624,18664317323989897573515485406605792760034735691349864202463421830063610530,32765308862096431930020,139328702060627249271039131645209040055979047430957126287488317031066105961126,40979396928775554384333634159269820539224144811468081909095080,3109858921414614335079802821289,1238086335987229891461845375660,2535582907033158461037272193710,1198462580962231474401328519856,22798696191397717548096695399406258,20771366446786321243175550312143540,343771569939379237829379935379711902138489220866689798891329718422221036346037,83086161735366037685848232791871871671,1548238857139894034725120209182800256974425786657317983737349489854294230981574536672789551800,7771602015993960870409880846071216346956046950673503687180606468008091904855519681209,1203382021391119100291639982768276772772543,691518244768239767417667387265196460366677,295005056259649692946291543,128623027654649400329207783176744247154345100991325,1361632001597006644804018064475785870594284837436322372157696003693494,28558900509164714133658722028542903,15542959424811725372667624969702309833969939893776357219924615410023233609852776504255,67538609200273869375646269114576860289617928741583155813873448414082523360327929698444399827757456329,309521317301386068491066314,1808323262062347366125037514630195475690725220109763804126399293293760987036539851,7771609417639758600457962779552337452015906376300415605019548058839386529609325632500,130084529629554368532616076479283733368514079251448,19797771160851812178944893191085051,295005647204031172940553214,3773396000105287875334895361023]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 6441568678230836189996017808623244031856645284706623058648386563644640351521602361244161991836507085061093752935082748792450130097558248851786742540236791784240082234982549423039018891543374249429737780866923144465328129177589226060011949816999901362813384300358359022501192414626514603933410184524264575364725848866302920380636981122080306397723466273033517733451021995525325509202949831118574047439577892892223704856168282315007125004376696445945124136140604251919734830156880625783893761375375688115624170016870278771835310382131026529566842001631051377437114780118400424767735070296820229453248624019289006639063083899098350231077367644746987551177142055575118288840649405811879186146819258371140301173041543247516331838626585852628943480753084199428237378171830005610192822064222466703013049743235961939309052491607943711407031851127817626128422086635451538780405899714721720149498808284088883685127071256822056570359832315746516549323430920590936486735939569288298256563069330569177173094481082489972379710947019900685817881223005186043963309711347794283232035347939377356398159634741357569094791374846584092880152904765938206928960747437482130351931254537340174923915742758206213371074028169729252930466633968597681815881306727050922750250489926382467756766106399416030975947318963637454052323828657074097848889754172309580772169733186002674641702887005839554342583848134832056644749328279897407496404685053891742776492404978442000676586405073976674692412141516480448913449256710391108953878173406640219308215022729273530808797874796418817232298361682018904776081651864682220331598603078972478115458638871938444037576960971139449658901965566037656867361377438548793399806532436389564210465690012448098186956120904985920975575954322176009042481822547937870424006927088778392190478492915322079679634790231793793946200943827868592488957910480335037927254000330902922853739352012793592665220662878136553774060075860957185011861941800111863638489131089233102524287615351902232105619665330394819837184475730021842367778655392348938447389995028597655659286849365249770319325614494737690731453100535021950913062414778584798830151192572019239134119043564102125538076587620254679527266685968496996553634157258553115696921116294723270814147749491958831966834043406781624775320030069203804293721296974524069800809914464792815978280268482541955176542276168262909270227270375914714519408712158534349854322549290348567517495288086290312225139437458728286930528145399223855372762103024919770750205505376248238831889029281747000008433922937071231977356449560524261557636253446763194329019567618053370850772737793097885152513219459666486524700928146424290827103070952001441048393937678337777152413862295170731295615975782884063459931865641858673301635744832840853025029748644151328802073580997887674256704378973384583365608010669962357953765855882228133991928980001716189136318382754664220197701024626071183118157537524135900205222220972745732136954199924482953175150918366187389301282377848598180264632234028642337920501635580601493846197878281025939667962662914077642688183934421856720412904281147763571332584562508135485663182548066861001102965580074192400521762291263037733479056143301002503026381753566563371359803168)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [649561485105857106117210286757200852411047955365944392,112185955739738807019157125510340990487524601539903587699024993689393367768260,691514919101784928146647378371900915473680,101329232598980219475835151766157350250935513794503884233926329577311075196292,309517479477894426268163470,649561485373498732224505000256946228426523207235591620,521544377582099626561881553143973547455875754185332695470688693064004433823753991148546448842,10385792148212051807656015869828555,109472078648239208688917180549199778357117182176405662094232599557884109544913,294999743326995349807455700,2480512576424346825631590199908783001381774775000356198802737179286999,101329232598980219475835151765426153417366091722939211103202735100252989316601,766338028507847767236350480450696028746865900063088127]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1083240697723833101785316148259497928283418599497385487557590024419618389254733596462787999030193642151152463498486031725914258653512010775591612558196169854682274694282707209136557262423747864841815190218444126175553373562253163130411091440995983435724833744763044796049649987260696570662071863981249956667985982657899801677037372297369223602591815308317385599530820326193140414894552688539597965228692132697061702041726226914396223049304266583006803763047364301033063390911460359951207985297156447045523608771468123234967230527007197607792644279150325799360216762661575685595198670628700510674606504956895525584814530496960597191502475168205292839236637017380653278576901062942120350434085668906281846410023573298089467868640894464862409971455685726860491604696154818058986960935930131172880385696115183550743585115451487110288136678608991725171080717456918610958237945511509458574387610114178531540016360363063294670735618297300224685590709964118388929128698912056115502695161052477938672021737181662688648120593565054502528358063129215395872229556162179147441154479214330865608372251822601516870734205936624628184756608505931924793249372582628233579562011508648338925118133885430640632947092523106365145743957107046757520497824901244456698667182331169441327791147489412005108837124112395693644920522043258455275746622311639655250269827611439622256294210189260395917244686140216900177183965890845347218066615581289345690448138331697271238935468497977073983591103725221784529739106640588778824249468962485869066454237807066483172021715436219997561902773095697366153199875986080107452376705021969160178252581466910398563407701333724596052123340757911013687084092230480037312118138593676677798098029863206898109045223188571404322258795010424735020772180533500434351982167497697263711251572815135417313654243115089430866573416967935433103102153894282565726408967780924230477364924543785861079205610472114097133798499768901115466306276532335302786564399602116840813331209815366330925153227790228917894570294676605157309427713897336745340713899592852896270138776568494792586847831331961169419350517965219471586436022197867704855545889526687290922230252088665148663604083989424780088041077140004626666557310829570754373456618690733905668113719278407743925587392519446697968173469687218064375682247037315965886986399051138917773525669546269911085847422120385880734965305458356078040046395596341130474315784751357486104035560656325918475420855716767930463193253355685948253210816711619086689079029245861851608606788840955810757718803083184915553306309122307530444162591133040572643962436111897605517019065354707574662254483488432346916687921174563691824501883899325649567389629776858431683750501975802069938499129484687172145225563138935518565929742687145660312453648789515282166124823239488629897540928939900373650374701)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [151133585647605209122004554,1897251586154894438015743948721043413736306947351635017076122429067670659969211982,84416120086069619899548297712387513954,941271190687581661521692083050444116130223561150004982010149875913766498254085770,1509923228204380775601548647859482862867418395071277317477381280259857,49016220539518797602840351786659558313768736761280908133064481,2535528496811536139776366894919,93544490544573077712873454490797820759608010923869,27278087715277187696051206682467189113689703917416181880476051678255275984,28270914668455746279977564761415619995432646412234314409177833221134639072,11154516328548480210539883555430879324277212068390699400943570387086761976,13252714617839479478519536005100845281330301343046141369723404305003864058,85080734143377149040987331453010993151]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2907313495344420258794927383393395223133475636015592288924127327993147483714228976299269470251395694075343317080435239308893548197578973508127103014752482029112159686250626921733382718267006147649398122252582872175086843101972163959436267089311114991231327993189798902674098280355545225779597404872365549085963718158037488127359170162051692460353103944788108289740496297131896694183183803031094397003296800450661388030818052539345203795634401052101209633473356564009774916117208651658451354289299960797167534146264706637171070089108404276089097262866818549679952041870329361804283341031441083515926098271333777814403451290273880327894385609212865558947222940182396926282879329794257976922505738257417935821609913764394487753854854369529271035184711478274264818398876794577140229066150470669986461791349047818473017529679659437075800069949123215245689030963189513119013145789764684945445224859209682907702310220209468802421288971617236511081494275379479250287067291914487112463462412746564148616259555528544557979360845448194863180564982209838058177106430921323230870563370039898783427995130643956334104019679973824990647574436525872238720508453994671396355833439109888396952820913633379682475734380018626175759201962023297478060275613884861400692893286755036641702993905424050090686945663901810347704663261037853795980514538689665742615411768932213636906864303732759697316780232724099221929306373414795380759277976034445383853977710619710871631092033839864192670732853428968996440391281530306450739460680389450656635799610899573159635951447774856623112864767582895874227086641910544669507547526531068669989841241383825770321305113173891281082458970870044574059427797712117884064369126414257176793179433479018706358985927741152351095746321961446885592810929267039726321363383478850222424418112719423090043484580140258157250223215801935752473298173704484284170467920511174018025476343377335890722099403240099141906613159687292769230297226219345597706903840844785867412372459884873443700106904906591297759441051672747032190757319533074421626257969114497304686542651634324221949194294834689897174453718248470509272018629265815585262466645541089961640274531859187158609370395778917566844570932039832791206881581957247142787417872082526969254124293179172367914168745727168849816180376522338091211585999106275744081181922637553260882514543746242996315688572080503017473260349626887396192933729578180981031983703685231211672778976457197182771281920071263143624555866495605941551638350727073025559443867963050003636220883731151768749478426198171632609353063615651636509798479413162945141886277868935626138672041658165343567049057839956730246980359297559584175367806228784962610422069325396421556379119962104403549806580444227702136195398902589597044929618507766773731479936139408270362789031621024303023108559434299602094374734482675737434716600225842291326072213464508669)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [9813509478675635469787217878783928962962317564,696982703330561238008618091037303050887485,166214843944947100195802986383545143738307409005258535579106304378,309521022099574049157308796,14813806394896877039484704406481400711742902093138275228142342356627285178232965587326,1698642855276341413710835997026430453399517282358269067196743429546395,227305209928726561501766116,3451182553162074766638954694258846743978685754430047228202530141004263,1361635294012265650700669379325058511264308113817224047951350195184107,1361632001597006644804749528956412623928638430862871493484260981105136,573426060531164922132935207659415887888430754187863942333856428111099934323781455862493490098375466574329,28272033641188471046967603501552354538036357048154311881383323063909442042,2727295418270793447486762129201514206866885101252808169162260899260466122293666303]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1753824550432894224912529400958648174136938924853424202070469101855795659238006260955243893310356586956949107958340809173715549075420818506966228572904235145291000515644992008846689153046573907443969430721712649307460343944135232939638683642709063058329891918420199751298502934468017831609142699844583953834920589788655857575900998275755805163716268996807688470107023672872365487449290470541420381679201827901313828069672110167209553464003866610020244955257789725993954834337261754567347470908116766128529864848302190561945998441426886003841588015040460970000645466700156709735817784265136234895833000863353986563023750931839495149923529050572690809107984904621248017207435614457070462865345177264779122949793133149898628359959438800254118746595990463590214462165608082801940253913821411333558917882752106009628322293222601669232720268073935971559810311650992537381292816117153081337506884895701680698388013655280235349249085504417973007395831154651058873651668940131123891067607401513369080805021507333883372481560499303001332020777239508550159660807606206914026957903166783531270268163916234048609262258741344094975686334044500115267194893609726408135067405621851264488668762862735806151657658970741268541378959585052346067358197967624597423020675022425830501626586130390105118702287653176060382246065489551869382151258949454770892612581122373315856655420832606529029819858286330385188263066725390738028741959924608639053488448800859949224522964534995865115647944613099754242425722014520316052448507999202322823602233564938587167551823069794190092340965402500960862153939418882139854449589083096095231703187470233765766330596228048842273245983168130100248077082732368545028595067451615765306218323601874790360802353891841624363549898840219325507309231140455682529417497659192535929076619469908166801179604903845020548752145398912428908574779780733571832011851261895666056682390991084063809039600484208853653170390758117936865244288849278498418690885831149745935305715017744069696034309177178221280343667040054089962807165841271370808925110749142071218970530478898030634351585784471785847051092673916343415469815435749684138678351348380991308781393579962946254935985058129579339094264485136929538640471916109351180849020010641895037961775969840407445801625082083790492234795428060558292799808288812333472054407034144086785426756467269664822414635205173004246675986803887790773675088273958045125594426287427877334846077430713749616818180749164363914136894100913814375394022609781023680552815194079733955287246997967222903926697901829557180136588952720933673383810157023818230592521660307098594354979876014119818994339196628172310726706565273829543174645680475787006456208728438012535684484961149160366659381942149175380953289897411360365364909294465560683747723068164872095944498669998634732413996001331576144449774701123360)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [28558900518836120726646348651192850,227305210361142496621650601,36012007784290412421944,226183370381072074711345810226481508358329239195341789558641182627818383762338,166214843944947100195892276479948998157234158253305554934620644307,166464491421204711465165944247955075237230907130459415760539425427042171249659,2416724938223429251177288328188,373624438923110588259504659645220713048304462326731607441362673982369719018495]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 717226267773130960693168349867119710918540539126473300497324913323701919834502649789033234534595431273607665125349812611221725383694549075427721966095947245265138056355224302376741442111144950081537551426440692871951920025016598646267958764636306338403943076365406174705772824728703725151445470554980513662801798204111854879528977924091238017079338533696558183817670035961403885404135423964739719574029155261994818456926732255074676037405224949661312395754060197432650782227401207253312634308696089495009703035172637092566107156238450840961466897105293612761640637991853049971451444168105436168755499440093231222053813823054633898574629492686228610286051540805488239118864034994911790116949883887470806007658014014714448359325448464993053635288769217571260072048959194117363479504011069537167484435227888342483046360975131565837902766310755723201082764407031701741052908771561811475948843147957552561456437671485767576655409370464107560360453627685169049231718502396893058386804472310810438059463966482944440709705897563775644928957780108894743906508685302262793196099031983307630827378984570580020566403117267834201216193029482366185672272872136809599560944379745377685441913698453338399318097021519935785509000316213235753407360918878557935936705117522394299630381247588974773927674682976159733705755199872407203955222141769417345753322300845732408944894735548736219691729503412791925650548895629586090418545198471542839473849562717666913772280456381305013763894498636482564993183124749699378083064412418902295119709907351169625936734556656596846153139777556083105926054410799704055416323985335904157130710176393279070516257995632879759135873851933184171450653395439827490778139876043160958090011884866098182947058747961284570427001775376825689469893455960425620097609348035395843855969608248692887371330166497269514005630944541678386989256725308249317165744176572026117397338442594115523027898087616747694718059935319761638129216367235931215488182653706013871419302388539943307251747059752494005434066976506702500568696226392809701419035570403222229328642938125696219801851564235291897600235060949519413797694747307092989060968130218377899589353225531204156406322517094531716520190294166172887772120578267669518601927432761266027204065025907836412156621648100915540046924446582983673967281965859177171043861929564417483487637962997956379538019057113209927684948889815845667405072351966978328517416734869610943349352325292147581248774045961806117274183503095417751204460051389594000654340751868389148707975656948509089576051564234826190838484067197034672257511177284773132882044525825495457056816780230449900250358925160004123747911964611195418634138126309696896124203620944277780831667941498054201102022229260625121714176244890416815418588625424953340979373179057887266530436589484744408623035125344317741303785)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3179184777706134166669339157576,295012731402225464567686218,7771424136726820387526686509987199226683307336318382659338777806329155435403778614352,14814451179525083633296986425272350447125988476730246457195503125417124040352876094552,2416724952244666249195367851097,18600150104160302142755070527573319864303674480,27156273680172707112071,26945779369873163309898043097971263237680640050440790821123437128201692306,199126341333808429526068141571175683703465032345301485294526293314,20771604043019327310904456863999441,166215245851106646814046544193720960377183738655758773782032049656,166214843944947100195803068054637004929652599966221242580305339901,1023738061313164733215576845964355631157870824868570623]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 53899214034994336824185302153214836581697741384245989497880131164277824736435960697503221967645492632719181627103984560829494061064768726421251998038987305131686887153134205052322869173061076460975273600808375959860950842903317450124768428054336177487403633203063929734275704066726188298869966471225218737003409059675740158550289563429911717831674318729301897298492949334026439646377998035653683882784582120318796312640599396320826500288425532250498381587648038687793833217058153086797798098672240597574144142659368598918627457349127204154099006294597219912968393468891558256924029229061160595135182371753648756387571435184536481324533268724190884593472246729326393879923972865575677660925064977308056108692058666388653134532081579353226390967038152413904264917136443679569210638152870882246918251329996709438190164517002784627791398588033515618557604819073663522267534793921844242650140802543570262298273933341477314736034950609516444479634720871643433064199310835744251278404991507521361608867868331656882969061282948406051703993020877699728766022296376848736748569778468011046665562666416651613727959810050462352871765318451447756924439248368960680044987539988108666655511873465970331723574113375325762656118200168400846379295100842990760510406748958141023563343368035950943907905958813585635464295726560573787569598830402969864893290183849072551206582607121962881558533213345814062890533462658146174796570266160459634435299849513399442078198329224851217062630545582476649652933058294962853997490045124782305795012372413833780897883901645679228790875531030264735423490633733745853251189521800856586925048894389295900725135230609900185336112342266470291059883856740402695063805420087909228197159725915286663618810032411070225279470544983010381797377522170992852757536768383947604791805708064026252806205454476825240626096729738593983260205488535639959759758283906037281313101404823616055873339063206597123728621486007592098949539415374682554855164482358753292855138410261864242926629559789574858223997571168651640770519951106043734324292797786032836773287740394414014594948785382119709789968983524175530852256352466181043188228966636856008096425798039843501370561531618760241835804010386085333083895489006933722274782844167776742518013937038767548901519170636138011829476306778426747371897684897123505708887710041244523413873982631874758723116869499321978965000748439768904284740989901126346805018900434131594105217253463386058097762423180977155402959603870969620030096477023913538868757130762932171683758507843336427227909689319597627841416980979387668283834884631369327670203319251956300053917401389987206536431194472210257046428959340989008298665473918480590346465032138288167825439476209460250135201286065577666355358834791307362599025337112814444596955477459023738372111866121471530874015129333958112264490500870344367641625343654837715444198176543834141778758997885)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2534623713386514262205429842119596142683932323174774239156442576901445885186172424,15603867916418460091438825218663686114820616811009777306117458967874599342520819410456,28272033517762371077140969573568391952784266341078578244827186194553136683,2911881597733308768022474809365671480086563776525520055132982524143163,696982703006042657753380556822543730763332,30992779738739344375708780486059602,166214843944947100195802986383545143738306200079420906551422117587,461828554846790351815927512,1725602801541585893958884902447226709172180760272138915689699012143050,43592142542206116346223406221466250226896631642212061271517131,127327195203516857779855093808967093639504776625678857780529330515710052806506172431624149,1637879116066948040862412141152182397846838625957256145981437475119416965307983835,1617763014873032383618818111771212370531143173725702286111936073590749,107926913902937884400680539973573396824256577421805924730405596136854863852145589182687205,29612847104872755222759722183230949559116874061045055592116499688234827393189191145896870825447165829940368271342,109418883626990443099142743680955414662963917757169202867407235992553173118210729589237759]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2261374543016332949112959570967451707014074440090619706555645136857906381154130865780746871756175255673786784786646824177056165919879481752744212422026742941840285758110179075905968053759459589113519637429651701302532688951402294178689030238246899188069718301280376991321030537411491241768383471827870881558044878086209178776109469030878877194407783451168947173714102542194443752399242583396152305515351685036131038546105669375165376660095732076826455062357278123060258606165639752394055184673317668707802373694320587553353909460699540043760207944440258879672141246322906999213760534355647859791285999391632291386936749296428121112692524408254592228394858267954929176342385046361816608569209760798560785289499647383609308580686553549934470568225794892452488339112679548904047973698361525921329206676258791741823336012656830947723702564751156351722082931845221539976551499596667937593714927953178883098492917944666745357540568676350512303878323345287603098928804148006030860117052176946605882845477886263386126116164335861729310044085500891911797775368769795646890258144378172308461197634345439750253520741952904954939272592808335896301087564408583618666125016219668851297065951584979185909685921012633713704183057849536801411082640125373899778129426143465845260852236686205747229647028179406410539154338630023979188519724423132076051436116041776090865919857342949279671042524297416981046972744926770987207805849130686297382593399411776940134994668048543940215212707123066345590312591765112609425773570746973578323953624789997042338535860250372936845354107933516646854714195976075762362808909803696366063598491706313959367006200422658179496454736958179433403796782883470127596847523743140438090519758714912595560165940476451045902865533451906911825498872994677546658865181055253046932265016591722103830446393353951376586393700262640034431672852386375521051128065183474955493358400568422491975891958373304375995069233303351916786702694476920970596443479378306766120680517060748798901669610782288694973602328152667583045174233759546377326790073992352076713697589233974901858912751532334866060959150161871610640460085270713099884690703759192512373817242530866416332792400521838664389818480617387465342531344103136039404309502102611033591392044932627791773310282963924347944926904020596118453819572674702505442440295916753784071678624645331564950686989329566574295091423220476173868017780750031517790536334076273600624842879974695902708276646213721133858298962807766371999582486789781668074493270504306329739524210864461754464679007457199666556260876793914042320561867577299457358867601443906401726209290583430835951806445538903888315484960673672332939223404450736701419446883142303509364863253499789712365775929594753917715305041818342348709819798369931575507949521226706233658894603385649901567743656423620300124210990902716945231474102657694454618871191176418138006496679543048388100621572)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [20289897942498425316870481736272600553992456064369239668189518,20289897942498425316870481736272600553992160898449661805881679,20289897942498425316881381406243774189115497779594674460322128,24307414713599661807381364937887656702083133777152771428084049,20289947003308916847417791039272578171042936793566014651656530,20289897942498425316870491705888306265826733340253327737383251,25110883735729156945152345984058238003344235274044167845734895,49214954399614011078281777369175677041177280180786060375255537,1712142575668940865742544286413863911201338523521194027810314680166905,3451274702221391378270757880863522877958586924104864787848675661474303]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 42053274916542322436414825390292106927989222256439999634302631837236595801373473878858211614834248243287441278337813354037060174529305001181303763422766561453118642393526293181875972296836253054829610090021355164621430499707196966356631058220816271816939865942351801781974597055034816694740532591765621880015670617729570136769627110662847891804448929335665447651194368552154300574130983925202150105489738765743921993012805303332520910132734086015664186424726878568840432860390915484362432344057489602497956256636231145779223724768375770559657647497988222244308635669596242676102305141565581323831983854942430303716124561762008209315571784385869739672805418710887075999815368587419162658161018876793144339513987737596861385571112100249536325087834772846080625004059071485265717799361705433305392689427522103993360553189318113357300981149166915706744033940193653890851288515203038117633378132881347680720979276508735173499063244824706016907740241658944738100641709510918061819520193107819943449839065005469797922348234614836041095492576477931604593895871425466663537326443312568491214850212371858725927176653369662169982430314362672528201172781431013633932928411646127235096510539922935647299423262366936026356738028419708438205161399202132460116149988747873426612219946732084612925881914077945879022512999058056466071969478342234997195726692101866869986415370439452510377566818790267874250125715321746686726508637227968822314209251502241299592513257101215014215214249438476791555366192629309121939672865858727459489357412957189392079516507500440863207718056153167559261550073323088553299844229266511816890516212789935974775541480959116710728514723348828272391980545482888063867089173400011027141149570739053539530711270516118759165389753662494152794820168929670321494914261378122543457912586550107778651864269106011851559463244895460716407782182300181516552331740733846040522140455491830735474568817986623075076428546101339090010049525262129428016704523578204601838533822786112662741942571749791815268668437532108701464166316177166733089713751002943297441595714578663052166480716549828332576630030873221164851937493442552030916526361580804349553536449784300564898217818500976179432896601076351150313460372048983772456559449181570527013584392179906592115608166633397511837304529023304119462201372390035716277624863071884486302352274744819008638899131422160521995745185927364189499467350345605133313804531500066722525737800935303693469247109619009042553313292875252252679839908565503482726179412458508527953810756305238960194668673992918062877101460745848653481950360566612918576002753361636809927621739721531220737769374375515073491778462516608824586402849627950183140865036407337526634892650343726761605126446586939709764791717932660240559737501422604545600562658153938342781631700921)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2476794182433889809188291227572338934813496188029794151152]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 241 s45 27136 (Replay.Compact.unpack 241 27136 3310325936576033564198522108811288933355273609192957812381966344704554139770922008534635665405420402113883174351071115229737751001321901333935875409148622302364100841202784584923670444280854795265149256447063839034206979948222670994848533906576222107969661146702267076768351315759319488165971547255873005194661142021940884907607000014310064944980444036716629776289045308754679768511530765479724338616587769583772595836895675654261366398355134015484597399204709428138922165288700099067957842337036517303616706820353298213161291033554698417212303578727050724661766757445971954135626730079258954738514606274008412555321865560743417123655170744706417663279544364983391037366053149279407770242799415985086595749581368186346412989374681709005328252101786144242965377431157484707592791536716298511340948593434737116200450697504804231992981944149972208349322591750722884702718757565196317508825434621694728274777427056611941695319895573170437384404234469969355124070005149303970389837322154740201725785447859346797367631626738517079874830504348779136715336834088495798979694560724600171682828821170025809334318668437227355226079462463773785013351179951801862221961269040079312375349441882101945585924108984393627265516704552759236521089007069271140654069311963648960548530119506649369431672331219323455568160221766757221621)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2555282930870570959900242100240 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27376
  rw [show get s46 27376 = 2555282930870570959900242100240 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have bit4 : assign z 39 = true := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (2555282930870570959900242100240 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=79 ∨ i=84 ∨ i=87 ∨ i=94 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2555282930870570959900242100240 : Nat) < 2^k := lt_of_lt_of_le (show (2555282930870570959900242100240 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2555282930870570959900242100240 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=79 ∨ i.val=84 ∨ i.val=87 ∨ i.val=94 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
