import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [39464374273,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,464035519238168,2911758290802637288882579902489,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,389272487235617,406864673280034,371679226531875,406866820894756,389272486318117,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,120959970021426,406868431835187,420063108370484,406868430917685,543208410681398,420062570450999,24430219320,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089512510,178141555494976,239715280654401,239714206650434,239718501879875,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,208928955142222,244113327231055,208928418009168,244117085327441,459651433074770,490438295785555,525622667874388,490437758652501,525622130741334,455251237245015,525626425970776,490437756817497,208932176760922,208931637792859,490441517404252,552014168559709,486042931925086,552014705430623,490440978436192,244119770468449,230925093015650,226525972762723,525629111111780,543221297156197,512434433658982,508035313406055,525628573192296,543220759236713,244120844341354,239722258862187,244120305373292,235322064867437,525630184984686,521231601340527,521231599505520,525629647851633,525629646016626,516831405510771,31947657332,33021399157,31409672310,31408623735,33021464696,31946543225,31945494650,33020285051,33019236476,22281818237,3664450022650534889795930886270,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274910391472271,266113223659664,266113222611089,274909316681874,274909315633299,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113761120416,266113760596129,266113759547554,279307900653731,279307900129444,279307899080869,261711419117734,261707123101863,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220759761071,543216463745200,279309511921841,274910928015538,274910927491251,274910926442676,279308972953781,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,560818313597116,295011697808224143180173509,398064284766411,398065358508241,19797929666750622442888318721102037,305892473645230301950415064,468440545136862,454574999821002989960433888,468433028944102,3723878398533656513547049144551,27585315141255268490995351576252648,36011917996005155180780,345287726633202,111413072115,112484978932,696956778759917285346620280948422588240119,113558720760,468434102685950,111950074111,102285480192,3496097431895766654288593293569,32470161148251430588676,295005647095979992025796869,297431763849446150641553670,3723878398533872666546276143367,3723878398533872686337485443336,249909873983393047769216939650610630922,19797820673622551787526058064613643,2416739461273719718727813075212,101210689805,33207976841616005435664,2828570663971066129,112486027538,101211738387,28558900489821163078034899139006740,28558900489821163059899554081837333,110875087126,94768959767,3496085338062165424393195032856,696976719776319439693567222224401157886235,27747505070471363116819264557584669,3763492480381300689674971222302,16949764273098238051742470418896503136633884966,32470107067667943395624,3909597323735077161,3050483746679072898637832458538,3909592900726427948,111412285741,309521907741522755330183470,309521907741452369405120815,85080571636512317136627024050283909425,2972668251002507571,2468265072334999861,3855294611787321654,301055737060873274921718072,2828570663970148665,3109858921414632362678894268732,19797493850193754778274345730052416,2179001770663443881926211047746,295012731510465797989470531,295005647204097169408266567,20528185524821359583308699024494961,33207976830610420044148,3783299521305122741461758972278,567352831906170,39195906430,319167042423477278177628543,29517817253581004345728,29517817271173190390145,30107896891158669955458,30108185121534821667203,30108185147923100733828,39846372388271364215174,39846372423459494400392,3711313577287061898,3711348761659150732,3711348765417247118,336089347386791491111817615,336094070185633119124132240,26861305980577678692753,31584104822205959606674,31584104822205691007379,340930363327552033328271764,340930363831959589640278421,32173968282603196322198,32174472690159777059223,32174472690159508328856,353021097515452191935173017,26566410312165588341146,33649960036470056161691,33650104151658132017564,43388579648772437709214,4143711926126645664,43978947499132458471842,3351060798986621348,4215751927441756582,4215778315720823208,4215778316257694122,120960507810219,129756600832428,402469848453549,411265941475758,398071264022959,411266478346672,402469310534065,411265403556274,27452034198080779260339,391706724319651455163306420,31289353326164871090613,33650536567599693697462,33650680691583862575543,48110946184425621393849,3855534333513404859,4143764709665116605,4143782303461773759,48701314078768254816705,4215848693592887747,191337842971076,472847183614405,481643276636614,468448598135239,481643813507528,472846644646345,481642737668554,32174977212080062009803,52243088967314674127309,508035851194830,516831944217039,516832481087952,4215875087778288082,20771713134087215073809799312282069,4486062474086584790,30992789678531565876379095108882903,38223563444901229498842,295012731618618168333963739,295012141214655424519868892,295011255230437562432754141,899405343494622,27747505070471363116819277444059616,2416732202847186065095292228068,730407739898835038467831190429813006160428070138286578,101211410931,111411237364,102284431861,5709469936918560072515004891551619684361605622,5709469946223156062821293514314445933764678137,104429883898,609134273761788,101557443197612856434627069,2416686261453242154045200798207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 53931004206070107408579296596794189497666686073562593208666427671110675769269324344899110325380472325796301578095396010626607772281629692542952876260331113736881840112017167601518439761049086864257251689938932983531148440566158061726287197696467239009281807239188484304608279776394937091945041949722974221058805816802313634771160904090758002861321546210510986950591507145419496023193963199544212125059558309413040423723752648396371954295454447767857705481736428762416720723727567489655683537056821959821076921753004713625369652040069212682352920341963320219274551407571654396771468918462982069195064539012314471944851972217320215825269976716736721869671457535314602297102290422078928018159611753983310740551746199524854818276666011453353718247888697231918696560317754298572060193536805367930596853894113099269494194115092140524051413072788627136887799715547347681789743839291128217687621331429789877506273121258334388766835922537891474656930641110267259875925112820523314026934271169704792421715539099929689960946762187313783880219156808360473451304548872582342167585916675907372800108899062105208092586127688638193801778745923188221622085897333317508953531109340476570736241093884144053872845654753170595487034239592839366324471230169921480154624859890764214018669125814520916504003306621928556820654016357375855434134246735427415442239534928381131428189227457292236657941377433262152896851017226868493373639876570346337141217698089153827131296317501186544484925368492167506286781891633271964129143125179304882814110175904133509997245799606280510714208134676616594835183149153822730120736450342135991758069243425854788777784716520563810829759417699598192616248451393236075086936370001841533126325831965728594204960264520980837735116347714055289134594292931283422567458036369677969131500683962697923135533701855002704049886501909928778146550838581942322892550385608601495477096990536240898604628001036694387000857200393985635898854175215196214149714672204129596638913258201938103954811651095570747769908229096648359699748702645045853995568110124582186750583778449600991816473797627037934956770212932327018361313638813224521087313883257592075092058992856607057494554684215513168436241381798246468400837765293414948006986426962571074329543294362715612836430338407098635044558584288771983452883857604719531857891407687200285719030803180744008186894445515051071307320999409875283406094168276679529995549404804229595646139987659635881194523102358081467163354409806401785698278518456046679985820155160194611690445455285026506770363078675992692187417636468985242676208916522821632412667700746433157965580598960426947986715835733131396466458562401206584446170719440821732122235336273767438234383574049450572680160106376811640557729226351419560550076967270535228963055412909090764905232711356688092515595480320675589551171239723811617763906413827788081562179786072170976063142629931992068975654051520564671831806171685754625210270110756526485648349143881881776650723187915756735909508024744880363747911236520218015258636176027520778197892749893212496559280755755083328566394141991415065978763063381108878114092456965760492535626026100414550740107047382985527331174054506143575910497412993845099183397024189557533550902157353063167473806331068784076604896555274250104056555585454495413340176127476703595278600546907340219828056632601893602063689565227888361078642030254252776671161029794404401444687533699698684417533817552175078302170865311606190724938546869797612778313076851792954890692592112016611703646579544158128548583762349887630842221491704273556492108520516789267399561718348454511167677860348270548830019619913875535043845309032156072759324765295409510909604417737416783098227003109396508498382565813209621165309949621737170574852464790712846170379361785505020787084815476302843457251717527211194998335698225681804195999536103948774570154292679765727174852970193531278537359767349640625610069900164223358622357757853230463977386503831700987175259310826020666168808781128094966511932815059662282176514223105685883066258735436701529446929749996132407786472254174885454757339184902681466345475255828482)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4060585995976298829747195679259,19798018802064361204413032713818654,4035508973682332191,37635699906033354150433,92082573859,2466271571725857736330663039649,32027385062549857800871,2466271571725911845520245133992,3050424501049752422387882791666,301058541002038669656855285,459410703171527897864082167,3763492480381300654490598871800,393640733709091,547623098323786,3603196387286094668,3981650504696468316,275160580959274943604685319674409390942,295005647258146966304592772,251482546378110312668205957,2535609513437948295185249833862,113023685511,3496097431305398786334775841672,2416716486811801317281138250636,2416686261453242209024809800589,2846466286233031567,94766928784,36750256177291491480465,309522645467146318597034902,102821303191,3793203032468739777818262508440,696982703330798930958641621352487905661849,1709724840527343379986451813412339565073312,102823269282,101553901350693110162789301,3723878398533872666537954481078,4219006047621419924979259282359,3109856503562993133419739550648,297428516934245611226207163,295010370129103360006689725,3733781915305984529824146789310,309521907705489559727772608,110339331009,101210493890,110874170307,20690533973234595540424794495194052,4110115682525797128192438309829,2386957563523451315283724342215,2535609509748563508814213518280,86178108361,696979375635865440794415236090391373353930,890609250472908,102284235725,2337513710559841927693408277456,301054999245190919690523601,114634298322,309522350427347328759075795,20284846161032871924516318848422868,115168023509,101209379798,114632463319,4228957926297193634582754235352,309517775202462680950510553,2535609512109710710468713059291,37783526058004213339101,112486945758,3733781919438559667069225145312,3486308759976618446889656783841,3387146614605051960193750602722,20771693319789193640304440762831845,2535592584787088904005767173094,261155133526665655663465447,2535592583753909079911220319208,113021457385,102284039146,309522350427347328489657323,3783299521305122741461758972908,3783298311640982981925327016941,2416724951801295813707712205808,167502200840368185860295686196086313971,2900663432448316405,233964330687431858985564340726730331129,77831965416836973018696510740358208034293240370172,2466273990020326953752115188734,298635670749404501880968191]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3834588531104428785961424739662876971993819702076865526629127828276688495062305591952298579798137505657734498610481920493692147565024340635049391551877056343556195012610309259980085960444489103951787719481246532665715613835347615132706380652088470683042627005221847663670907794344602967894152726454260652631073511970855775086177271390310750483673144511379974733201370135207595796205292235246143623829570873640429224676187950753784693049739977031788827847549120478838639515900625590330698561412444166283379634376861754643301185209991666713001669785947398053623951285312546210873032985210205188459303836220597615810729439358840397900788726706977377067126790955322436922891657478338956218164024393018427538745149261183263540557623285826958849593017071970010491177487470307644015599240513490508889200386271042120853737918243403140715113327725240446878893565128323663935851991510747751165960201009225687211012312115205639501508006854737579471924547585997360867447392985830476556615284310209280111972714874097432662820902638564471609967662199604451319557263816357634885143373800985724075078736598200884410735655994606954957326410432907302314117322124007184249806677357775714848143454401603121214525302921564070380265010772758324694552760781763265608529731531646723927811087521513099308029141195487942993889435308607777535699313608542308178738629449559221629329316276869183176536346754612279429322507888935994153976764146895477713923081157718577455495869834753377069462843804349930584352211239938103257173530961274660651941347581208739495181798620401409975216894071659915663983349254989906311753742296944320758408940082235999264329686543569456064010523360857397153017761791899792523130041471844759038812166281387077194542948177343102656176146533392553055582829745851343652663862762152265509753883831823418115520339891874105190098157438421803500627810362196789494966641639630418833816954729330099797962908304830296758672340354372215672114233082106578201546373234076492505248392875282108643297587874516479574555079657270155803736563935257934602339240806857527261099925279361875769559309021505592698534651912084539097128581941009504524871569472780214744708907500350753966983892733177682511106566366819720756690887582922727477250489801133524072369612237098760388532735664224238554587597835930590049748956669529876204911645938705930896549889901866187684792747009997200416262696023327039145178799072353112940124061528438703336766794659478589711161566070697874200804404971202355124501285943566044725601143569287532101431683472360607834929987038575819925191059547290661698802734676763486058473363129175665969979947947042488066920244572776333085379592990985185321662206480423915294179434860919741280960972415945273116172190576803680325075712956901683213616050377549901926023220448779516150905169120969870810233700542323868374787918288183234997088211820148729653808104269037164486412556819893112537155951040958693883282435601491022209517460559000110899148068559564603394749532964310952427468303200934433397684873477286043862460117650427245726284697145515770682985032398790973478230646258165185494464965073247529793956714084625079660976717577326489060733494559261856)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20771653708129330552812377542398976,268413411711560619584590851,1916613864160979947011366254238125171446792,233956541588431926896805751359567565837,302259202013680962824377358,308312096280054001072411665,4575870552166601746,2139403405146746744934171710485,3289488712828334049208834997239720298369584904501136937258313312703518,15659872391154834393684226482410536,31732021037371931005994,36750112053307322602540,295011697808224134318658605,30506001942105612290022095569294382,110876398639,82955899952,631625222361371146222838969051248666743858,92084540476,113022506056,91545834569,309522645737434884141356125,3397062224620361095051585000542,3377211657200935615718815568991,3909566521305732196,91547014245,4159589762029295949455062078566,4149686241715012907255869084775,79295429557859628966097119335723319337217660687469,86177125574,3909566521306518727,13738353512688271525866665707454544426954265805,94768895182,309522350517476503427224783,3477185772704634064,4558164037853517009,2535607095586705378292838962386,353934872533978294441132592318209526731991,3397047716182198003410454320344,601682327697342531140574321470814820171656700036257006,4119943040070686553389336106223,86177912048,115169989873,91546621170,3060328025496574568637892531443,631622565933907760608991022519300987163892,353934872533978300488418363833534709896449,111948764434,101211346195,144237546432354804448836842632457622817,265995560126506514535552290,309521021829358088429114679,265995560072399538472228152,1593980960057448646214834577728790027671565235621200041375,2709777444828832029030260565108950610275306080823934090833436374078899,2139403403818473021456029717945,37164880838583079652306748933268352626583803806110924912596426,111946929611,2149306924869202491183758710233,3060299007143878265344639768026,3060266366442401038075685770717,353934872533978300488418363833534709896670,57051597453529971747167512186538551062875570247408789836142069,2812787166335804414872466626038,279293744178296237845059064,2505885650621626557101383456250,2505882025614262411804075496955,168167626293081769127302088390088332799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10224969889752138702810237210451138806990798416124227505221337839318649379880114919282371543127927695685461240885156290633799764324514662657193696211933686863602904808913069139818202579818675587422798077376574515312500161123390867110149577872733650953016741963473660031436212564572297845237419051231093720588219801887749014625216880956497474718527014765092629786645397222918618427337584236457939245865075925905740561834194230627388105339460877771116503304512891119610389452324040935814468591885441553761654099418075459492814639012472874451084401837806429947044520467638756202414211084555281245076506480489975738999778536071856409048572865051096208763070519723804875847650660798457010377887999849538058617488454701175531571817364654396832456094380216240595561119895398204158757533753354527785059456452686762309819523386993800700939668907592465657466195233207053615667386694847435471135935785355529539993909815374086700328992708641351050892286661416220556529185348596523000063712507090580070903724273148757533987865955215914518006450698974160272533624786269291144239896352644432990321672899191533269023390534220876895755289837990609066660374260521357522097666235903279444582978141208574710348836634926200689882510929329665791896689794985865615722594166146166501320074255577303626377371488016310573858249209419803594733529912041601092947698000947471851668799934300825667636706016603773262830488448359384342751551578139846232815497051653875431257571920871278552766688124299984110031405523996972282304114646790033988077059410581345595421247624952815737388682014801405481102228585773840238448459377241464762569369679223290069785077598672872158399142966873724861973147331344676095668492204843920339779344339523524652004647674046875955837691864652035875929449669250480952362026394125544450940898058564269111134257567238280947297955876617896105926986499698596442618189133207239879037559484191907594064577141841012842048259235390273973557017976637450363451899609670662179261694396509895737164506426475652116406108485523456882174734839834007487754684666834436953359394141360653207838634621904049679836189735907962754404466368032901053145948745777054160971316461136722279690989722755402447742349771419588952011745349716430961951508841473834275426698359082516898294240131886717455045399860598545919836672177292473814872398584729510965646219731697252850970078201059373920020622551104132919716220981858458379491633954817039271627229811372346881296606822900207108447161716162951187341144635458917674273724857344334845152941395321256800459517237850705805625024720445473392054586485281340933870123680851441136959015509553968006461674033367396852388855804125068654184925291875480525614614430565803249217050144001051338555809553224654234943390562595183447811128759134587612757507215917704446626244835360643004667700899413382461733732272837377595124705987742261558010330552042433237410212105393375568219689702001103449303725715623245379457480409586402594638)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [228895150258443864507496392881466963496005801168574624856339240262384207926803,5296846404433568493204323799737378996062195587129178199586,1875109070917104736530626497013139857095247848151874250524083540996494948993209895,111910842630242372570937746376079299104092535620091729525787376013456068741978593750816297,631607277945756658586032075470479326582322,111947716147,115708040756,116243076661,4288379048182891887775764715062,2505891695250724603868640056890,680641835962463888170527536750125757371964,3441099793833465406,543216461878847,268413411801764561581708864,268413411711560621195204161,305890702523649436389348930,305891440393412384771413571,413470488450011326327756358,149212271293341977568314059506178918932630845332743598894998529705230390311233559311291983,109623774223334560447381530038862949163115940812372,8252261282886287276507223184809800085038667354,3783299521305050677269577537115,538817878431324,2139417920077911419181570365023,2139414284149948771611616122464,680629206267975747251247172039073990055533,1911605516941763354196465292912,261159414072083252744459889,309522645665377284733539954,2912019825740554068706831653769828015890016069532215953535901232404089,12750254329280376557532885259028829480195490779424492028212616628848091323709700576924,301054999245184305975662237,538809288496798,680641836124752875560683749268301346641567,301056917436268435808065185,1377628528437742168822289988157660675053221,1845466298722999859836414514743790462398474026417606319892191251150471376541193910,2822658050524519784743469717177,696981374102783336583550101968687838140090,3367343204000553657863777162940,2179007815440115920856705537726,4053725690921359039,353934872533978300488418363833534709896897,101210298050,3060342537476908858991554860739,696978715159825763332973810843096483239620,80426164181598482944800659010314966726,4053699314453059271,2228553228355968312710704109258,3377255187533966189574521362124,1225163413347464398971616966073839002457813,2139419128709628192471013136088,3733769825604958437173826885337,3367337156567550485514051786466,2505891693922505007149987010276,2466237717226872897385677887227,642530211840993306454961979872010243282686,143573906237714960561152654918059431705,646595003361893743310037553986512477655511028644583196,246848183182987975326438401000446742263373498639149224580981364715,59062779095582918213487556561903693834094252318993894917676497103239111058874369482703634245773563903]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 273046906070638430716191051791563737997765817629039898661219123859905948720140883482625833712897727982814370085990074458823090972886239918992177204685462125285977414286360236071774162893234093202767574506378105564292442250103287216274383498160347087985373552222316147676325207609325692391622484836080893636269068034673958611989710167853206461671641021852327996304777131634118976583639929829790580187564394109964589713116596179040117654738835738446875733797138058564238890493545551997076057864276910287044953164868762563929334249601106794117051733985487264017902158637906778317239677017658140959391734554607554254398534455427623682603500162485496297205588189606616064609400300935617935131504850173093551757894430635118827491534536101789480297881800554298677723278320831939055847366221354087408934941494745359812685309227558879051292948093484152843593284409369377088699392256519015503318934026581877721676906585477626541528590880629989655615165556460637429364182059947999852000419347156829428126650390930895954034454817928096014474791034596067864014366958912700455391088807313334753534352513533667717641205353043718479138637852832720914326141066244724454692164568136891266830342692517296985154442314827231380174582895276161590852873476088730767585645271820792675490155960559746786828441996170120672367226815048414190639916378921655788664866247110673240911953472592698747604155319644265323592768183715505660830217064545714551230260777113321111630694482067735050045264501751546208082520762283784028941602016276758621870616268366320605528745937522024231708434371192401605993649626844849220552598043899998882116575023563938109878477737266774867558781680555246957807898032089599142700329651783427938110499568517391953317280695439543211456710799885075412824443570238437820785022109523285109401374990316926093796917208795341243650384289926202136746707627319258386838671500680680475776820521349993985549229157500383288842187526781706241783790516284471110134512609000200808616947824647814396987132994106484585943448045033459243130588583107654239739283623087552805940338638554607168434720293731564738543171155433677359594344947251304935764816805063763899081505316126946233687388494888816704718491814476638358786417906324537768450131748338805481854894232827532474800867354436441591293966374558010702047897490733388884472977722637686438484417087077598272331864004740598902776206437469672700181144123785827282759706611458308658423698498628686102960747753576324239257679390253809256307155489605020713543368571830314228402652991728848567258348525542466964870034073281428175570554335749491633109232371997638570492460825369166230795154311020884501061606422311664556367189860518260478406592377699050343466737251393167800379927716708971095927960812755169594882992660668008368046085932155317959912228425033818385856685272654761881975353261714904387633316400784315449268188975683572469949977412429922044103632128549217375889295017324117329840538)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [22499584807069003193023616844166515963118794112245078690011337,152878096391655033524834200723002759371,309522350517476507723241676,528174731574254470410785986085841357117651,2828601454055200980,2079929089491877701312470161623,2047364698541441415170121905175157940033753,16772011605798784251467474087245308204904224986,205375542995765538274715654144714741985,13738402495404286789200062148796603257789749474,26043881727981985266321210938628329,3060342529211794655077980969194,393664624466155,3367337155829644656380692011244,833110269578391772929954159675546270046456,528174731168527041710248818772874065484026,103776251332241759998686127121452082000767243131136,372358007887384040822151426,5296942208058281919599348197485288689828912557129212500230,5272242668160573834357374906145227497886296181971435788555,14685979973012611029743461213051151,411048357058066173695498513,541817028067575086579138669138916268945337995070150935,2047372673909416101696358834950747172673818,3387150240349438969606266394908,4630195248981481757,516220180421524912612186426,188757839645142328804581019277699979579,2525703573944166763373861181778,1578658706054136996029419895606106241883338130468261859936959711955656334612142447,42789262097150500119826791773051450573668925233111096250210677,2170527499036589814467901999703596968978680904408765010178634190035326,2822658046391944656296631867776,696962762638974782824964164994150900832641,1586033211203326549333522159871631890271333119655682128735676414973193884090538458,163756909531265591153424327509058336503617174432550576940075656054556110133756,3377211657200935615718815570431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 68457784676374698973645104612021052769864604987752877767422291006215747236333297947873197075256489881790257596491621529241362534892066068825882600889648445703060019462407805312341715629182683009445671118038035331605913857985709144092903946566374569334568384714515316989211508341715097247431400256584988824321618837626208980041744420087838698274582226403516655395386431558184221601904581480261126903808082020676674753478014963865935877795073845806294476724494616429937514177811841293504659428911707013409807051537551911065511736494929035310622506458413811011375881443475524618741468411540042661382149304446290225226563530601032153507416380365926981887897584742656092994770437560937763850313825478318110609317552173383349224562911109784020920228697059223470704789063050740962228358755386465540114180595256986863799222856428020679223072904035216887722453541211451300836056474967405812536661736664143039119940975623771609201962155625574489647756259320938992617156282685036517521259131687589173755735874165145092373123511165017052700136880655540908375900376911073844743700169557982595991592569596097876490590135689649916121064921393341259273930813772311448360631095735941099811250280296623704433983719501882279866453732051818945774757460388175187870426533175362947972185386670125963267254539819337772626235501095714786715451371768736308733218508483395188079961523242512037425769837225729075755015526656294366902117047535727588762421383082497323530686949896899600654898943039867621338474964021207047685453144365203696284194583796390618099184634162771421345442235105140110454997789157703474155888208552774771854287335355416782567737815480250747791512005434914381439032907860216402042227468341106444776367135986153631267184855290568063863816016367878259597864275005162053035524418329713721074734274115791051882961090223505167119136748576673625980586121344804783342966147406911973861584454800249259815340486159156611730932785330899907966546021312168735782093435179969700336891576842724265053818314400321046040564353250766455703461963677013962608181351320817959822019995772967672291958888527162520749077718265705219061276822746035583038679461821234437921733067382934827500042155095858044115384056825561592744028911046166580465106600781443623240960293540996084352595858223770768826696416674258975750827670038541762107126606863211522136642384798029342227125646043539318399492551585036464766703053365460568843634249450541875878170850816406199463142496477335746824877116861500271657894381883559230436606663509591733470946091395184497965500779310315489430474164069645908049187749362048707713928712413778759927947976364926374907674227374843305905866488310961117881042277700170723287996194645537144020235523621210894275394768469109814554121366062818771527935253222383587733754003783695743106664261102329583146152838122484515650870961630833795816290)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2812866946585407775224814246500,27585225974511820179247453560248933,9817835170175732827109433073605223,115170384488,44214617548532536998367958494418294905372731021939,3981650504697387637,3723869932510838033847187839607,43204940494870398008804077117526121083,15744968640374217482894302666854972003862583942,84567300743,116241898120,4053699299419363986,195422674570613210536868808888359857923061295336973417285954801392654553062051,110873254564,77050321573,511825890785323432706120571497694991096488,43391765781041312338456198232527255566855439065396048174914236,305885389230775280165591742,137396408299465830804906770114369660721789988543170,297872083170281622079989796100977014552342254978005014142578367196,3733781915305984538622387296989,5296942208059664631142525230886770244399592139269375761132,18554916981897254793004451798469615983517801197,18376511022304555741844574881851185563831671536,23855266412467221066725335581225770402451730353213777226279176359222057717,309521760131528172884663040,2466271568035752169513573980930,3377255183991795019451439520515,85078462236196931347891602451451222791,11285532906956231637428958987756595660571417356,251784696854951593452903308548118793857566793859362859162693442506,10973191800430587562507917664693492260855815117,673538885160910845210970912489533541127965465553017818,2386991418316611182935186611164,4159745713460026236618599177181,4149842193145743194419406183390,39881383658228796870685496806610443232,128624811605354984672544481781511967047814637558754,11106990824445363494671626174796391288413035501,33588541916203553834712629387074546,9655298583894582734454872869575669,547622561389558,305894982708713084797328375,85078462236202976420017857306657692664,1990840929468521906697839025146,43204940494870398008804077117526121468,11329437406008844000084920651572801145722772479]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13400157799405427988900964544110420644382473317372787670817052895422472901167119464481797614853395961166498886547012806969164754646655967286604187109908811387344946273169927924665905721807723447014603128314428758696192233472834148547043364057815370025570257864306157800240759472908993242215064258797741138704018088089632218093364166817096665398809441141381806048617216664355636559794431600685594216557282102334840634915195169175335112695278358551612128141793762890295494523880932082706810420426528451351513258482909974521400566402537299628179477849852698595206782326828089363283496956696105147307553588756319188559625959758281567674827278540430932314216900927331598394190779607206499422755168448415548732998668130435164252509930399823159907147163579485116396793655022470492659113965318464306932598631115566166021313711500344210473524666126830927703434663629907340869666412277646252251359777699879011731931315315608541209267961917725433881189535616743339878885865649380229581138458430219495082771113525291749528907576908036521173617473921612255412827025412277843712794214293633233299698498017254352009466824156825860652877558568357027969064734997988786479624625339284205412245988976596535716769912382398085157783653969893967780107963787245265767452617870676103409689952413995267015240224119255559259800393958813452231949217894172798377994940814932686007843406198853385184827542054805551380658332980837616006801738447215529160988140680806068589519220548871950710328210207627646735776150626119473176983102321593477791652008966478373595336284841913905652874011180330608961478717243736625406325441304556716518745024338312694567808203128401286831855864515981782186123929656510093180912349357837013862365496566342252945114485033690183049176192357771079788992064588386501508706756791991150064464173275477102844026703127736368758019640182978955404519979082646683503760648172175408662238083474582342534053757375401291699173672463169093888158893620519134145079314166149280235285473159480257303562833618280975646668137249001948505293711315652535829034317717886582520807099260934953555775687983934929009692681931567468320028038499809762536035033523108382565212501186651891745054904848719478046165867624078818995939452056535628761230301027072342128192221067307224176008160891837026878154084948367368022535356178168843178003596991296176434951637622821191892037479587304006646108901143668004277027361413415004087650540887722222199262811657612596319239169702036930224323645066238963423099265935528594080045136268920142666660241240616019107412725034646152486968764554902360574353528848803075039494572622492457683579227784055216178726853334921040896628166319738346829722810941006190104593722752521319520253622037650605745527152573890890164814861561576187074282399465081768861503249492465455950903338849735010277308158893314681438279523696710721195619444285343490334346231785893852689635763269)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24849198876511748559964139370089557074563813396057569424043364180115987462,409776839759383295147562892951980947859595489009585423777603394574,245199664832196066754181695159491762881184303370013496367290653724,30505942512520507606339600282033181,20203716492392019095966614821051426,355472175770160893738597717560395428358516398698006232947147545645,4053730104537193518,18256308063624138000538945099701297,388074043542374220093332533,82219102192493999659364072259911539739536486702147,9635081746327066922024047902713458559727836237,64474454488311732681366376610561137745,1990840929468521906697839025235,6106150742760051676470359891590722543124451744311033338965,916773624223379566569970769128086159859745200865175404205298612072098048753625592334681251006,3289468965166634491901171447592962405625600937380770193495984922041543,2525703575124884535462131932360,13600283149938443165700289700037708256871843376453925695859036654698986687977727859942,36601799413621196594408,5397308512775579376821839516798633331923754219,28162482013108698515685057685670631496924643889659468424120655506194275573,261159709220025824889740534,295009779743183624014011639,20203419385573664785086009856531704,102285090041,309522645737434879845342463,4659349222482405841878995555032263821485009273547380890889,116241767690,3377206820907361338047855205644,403192009143312752469834671657701283640490081079063312031265234219,13114608503522656593273227126945943159823629645715551228647245700614556464347915623843,308309292032646041167404453,5665048123586844494890238071919667468988718504,393664624663977,2079920626715974224237244030380,305885979526585640750292397,13660991552820497266566389552453694431179767975170279096287763998767990319093203213778,20771713123204816301605542233120211,1393962083753946938481796895512651570552276,78930678896126017466034423092688231272833969331689,17526111601279579430322238547598829,2139420336601042834547575660015,5709649615979126968417919646865414046215708144,5296933219092773737203436628598234398984812143809653251582,20203716526244156951693111412399615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 200552014878635134823295826088948681793673214753553695461686683912939137171625155003839643046910283248595498692200211540764692044469934796378210685790681587699518601441820160742131256659919207279191728051958685790870548674950671409725993475002854263943373301062558249949644855917600618363232336094601607206898200059801091238272275796697680949922168854477268855068558640631633367349824571426170285257235189178768314494805832446971236250458664515736327407748040772651010825521699925408566630383430639030938207021695557898248998897459536510783664197444075899156015506971551927096828169957307175020605663306739499721441054853705387123882601613672967910264214832608954249197645905819040237436592907541166853791110743887489353873087170351838296582783659998847646397176781065777544712943756301390606583319000841671900063033237454299481787136134194301380514765576604108121333968292357058384818315841627991901228412569186871688891129219640433847391451692452594923155462816346068193741818054408312162561199949910364678654808212356092845664693448786743000178214438015172662150026278773134219367388812266251566696216665004793440603465251148162672388956217575810501789427441650291462960643253499398328052642350872104214169520636845317244805029759553646367114274449125598706527901740437393987622501342730080940864666738223368375167796385228938381475090202115062655522155209896498975229367164771639337039961621556095411387992723224243582039498695332663214678133034662500589532635567865882432265458747111901190184049500783127329604984240901940757154929646342135063468045575361571165770913553230390343932136134862073105143913689502436485052625692227759464711466876217481703702737302136336663006756323365975268469002522311311020327898117588621360936468748990120799185986496332083800673817108543953217993956375761755395642940419702722479946406215004870324214781810944418413287791957380522424835684741054918386657775281816282605562083426716226735648148947877310512963385210260338200885659008902350199927955816772332202956162795890289272189803466250821102099004690132380459357132814200697391446639450236892335254170497524214444899243688483068291201942166263166359033510720517676857702633663014818672208465431097708329559321333197044425394262392711675859993242111911554305665810442288067964923268778336221973584851166432715380647336332752783453419476291984576702351476141863219521855314795053951252476384211946556989754383491854910446172693898462780955513984114823675473479528141601162339241020319010558490286890716239922091488951151240596491305601176919538654705721125908299861788162961997746657701445654982152634947951577153695224927400454202220515001905443739086590365734847678181987191528736641849310166793380080584205110238514461479304233260733292424172627375601384370674856581798258101207981308065450713713750995254166700550586648272464670529351973161592579367483159772401751809329327887941493697679204)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [880106478475841633842861689283420783571649771446742079777869828193349481903859765306139647899,85075865770822368599975559560033869724,85078462236198140273711217080625930141,195422894617645242031628464131637492428239720852756185487274196719163343544275,82219102192493996982076101057576760736300123955168,162182367724748708061852624391780835299,89160878097989621955873722949993244981464033009637,4110115690790947402684741459943,880106478475900927535397419730074991122905406445598245072982219451019626554142643690192379903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10588178622505127807429930257707707066908537942750619587711131025443144176332353595627551660959248803893085473945099232983255327119669673350806521127658049918901645467180233135242753574141602051970570398547543512611043610327469516660185620539659360015079736305977664473164005807571050177694261708969296695620650233794861522854863094839104526956892396869446234322950479098421076610374343982984624658995331712067230567323843984377076078096479879865388035229645711868178960982211280500284108240714798265058234117375913251565745767881233326487205930700222075458912048329955398209352915349137792415018211017091160400244636143478975744575244574781551267861054169078775742607589104669991471428498713046773813500207211254255773078210900475935644829402018938111915105991913708634377420273532730061663772781092607471287863013985103602780205877348970779343374793518248823094974901408768972685525919799504533539587820717779074100910747366562775306529830164514202116983827457011563785296495630060152239766223753609211694292119950461995127941250691904141356979328342085544163912012745150846559945766917410773597160499452760915854940654208448367528870954148280322417657056998645640803596343180842267693733652355122011118234329709857909645993386844909063422909524639005065365060763501384800120862168902749317764691996860019546849770407008297505485585638307766634766261766556219190491107799017438290164628761550058282941447299690630177220315572896418040925854954861543070328151906278168734855814512405883804960482504414682242993979523876368424313104875675720858728355057063570409649760263586623227814096398859773481502178381808286735693390091704032976470733880239842942404418456938108011633207561899732276629850843767490350210159337949682440645533401972053455293030792673936657968066612893087264749390318927149424990270860513882053997013642805975344079021810878795405433758630448807095847091235919675142518248990961008732751400245193973242415316557725993416653841093060655687684664022559147514104994254323005175854691992663465332533615026897112856249994483913325563744387421424312317143496695397327896112340946608207250122144394396791267232852894971549773625287113049425236199302551034518421763715072931625140189273888014427245954250005566442367362035665952933484880899757782124519496496497270457965222958156168406255566963452015089592751552751063160895571606403538992868712461794139130649204236002699689747494817710668103893808384453682437586702250155727484170427967595902870046560832802761710547510973443541921295893183745637530950312580522313916745469422685940986762310543560313304228165146663966131172613385131736277922127832957468180152553868810766084688584107662135254404369801458617602757534109726599636882407073926326524233184867745906277293204193214398312898762565)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [268405146561409287078223949,327668424646735,9991888167155748817361935656452318792168120405,556420265091158,85080409288095339661941498308821917783,2898441114901876765902030560255610744158335644009374003838210749407337,4053730089504809066,10385792148216774822712206363861103,15255065550300759433314986623613685945437200501,111409930362,80425352865410923026498103261363052669,102681597018764892668892988883378876855114051231889,83083808856980755362601536536185282706,82219102154352463607275593171070841758973279477913,309522350427347328490184858,1225160094902656701037130306925262658478240,305885979526554850129715361,203564637182889454096506513596184399856542192232543606862864616456636563071162,646599387956014178607503746195984622635181654176833724,730408836828167566109301967579933023911963176477008065,30505982130228542017157719531495620,3783299521305176830838654836933,673538884848477163268113016315054440083053513666076907,58492928645972421558100986090490568940,2535602259293131199588933607661,1667601506366074039126439433590794457009589840692591911224806725634492707013009673,13660976718762904012338095252104721123721243472048314436399980125095518726380306342261,455773889440793453876879734,309522350427347330101256567,3050424504443899282153278153080,658851136975565636971691910924628455465348,4486097655238762885,23043313114142156444537213973569929,116242686346,670522342837325863494088473302210593328801719765311889,2466237715898202841750119162259,4305947080325702038,1990840929468521919898424189339,478959669166098776241184054326944470945761191847666078,113020543391,13600283137272799981836441633371021784929440775371696424937250444331709498031396495843,195421348626461922471651724448322289069201185098368776560554494677488218022388,528176061775805916298839963185994873053691,646598292052804508826698988102559471742667272734777855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 842650244041688093554631498618451740498449056603382382705997153169466848930123175392225314243665390057779506217862369109514607998295250788647662180821608323876340521446092825730153543749923250623288283857509807184962059335219008685661042713142070588896184792261902571593455287644590512706281415822178722991795267743593952359820478120118202880866289731150700338674184836143249054627932592028281503745093261031470800049566775529678065502697838816770822751921699328037206180184158072818335140432858769341904255307957049382383761255642171875584862376192813012144545867824184108896379256434728605632468668251353939824980883605821917608234462430384521834762258451327358967467155499724693403595609429836054487422993485635482045649477459273887705897931603627190368207496280670704140052740129949396325207748586124775348533566444862135778273314642706035338454240123500718801437139453985706459859302771641691203292575628287843782650344499916455498130685837653043473789975141466003479067543050057941121604726180670116073465255308225287188839033183203097279540037606966993898938599574064914961076892287216817481037906450840856067505348996392274058654662045676503580609565168662269299482211025462714280158871193357065530718795108863686623924517330753432283891366617980706969589419753765181871528695168450697714352034338062750039113510119327459974326926641042359309447631499832709505313822844396640701128310931516884215421881558136188940941810273687887688173133784917162294798030108362014006175411626460813628188415480334314953869923873306476252011363815403734184680801038309369914517897853809453825323879390831994156020172789994504161865410274070847539492610212354251419889520880440539271279583504720295029776725069958959452045465342007905341110761735271696106997210825408779091326305522536540248983369203526632581433499354227289037514820051878924381786542921758518560712249718168491917376265395862248628745010592990920105470643360988775074615388851333575112835158714862681848637442215106607316575619375648893032516843452754174890894462926013734851738843768982443454098718596471786808604969050413513707375660353490893128966081079734564743631059833685921753444339723000840869736742474270083112931570735288520085845069353526281277056983081197858636457349998184875944644888426633605979376671651265846537299060176612788473720591499691464974284435591839218440956917594253112119450772145041253605445658945534783342586458782321265824041877961929860603598987476087501188875517065220930437795079551414059701001274016255529681178323905197561330480875599524863915320432765292623544532767852653907545114944472404205710414359964964023346535734979947996729162224199036646406496816191622396823752399275851565212032263631667133724852063149457841476373090691364393290518218965902155162971414803252184742514437759592628721251851341727782939669965023929274943741473724469904486326314793530662817874179692637986047137121689864989660925852874961206347376791874338636)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [23854538497196409382266475613644588495310318647704400361757329371697422958,2505892906979944852955986403951,81851094935836490208416775610438162247860232004208,15659604967093457588579049094685298,854888341061520011152530276493108466819704,528176061775805916302382170417901932782202,229719520333741153487626875,2505856629907692962595205685884,2178993308330280545306609066621,124235712914115832343592183207896148540692441473665,7003277990314707720658174286629980752826737297,3496049064678757844438171132562,64474616915991932551652431732943757985,628619994813569410913279474578122854447455074192597667,77050192548,2783002856490740222604595634853,166173702545806718897714114393339372211,308313424553731295431008949,18256308063624137442074996703797952,696978715159706898119611463301403809293000,61149356139072222536005628371969385161,35274264416836689208010,409775835177882398937414225710051823543652133237741787215038915289,165506411576917374084186690055894606557,2505891698054791874441326797534,115168158431,3763492480381408725488492258017,2535602259293131225977212674786,2466273990020489103136084239075,5517624559100597844890418671166643060465605483472284689129,13660880339036502206249502024980796007727182659644791663449815114561211481757690766135,13053796310215961871587170179098446349401430522440998063058623736517803892631063110561,696978715159736631650144885105955707691939,5397411966592114127473592854693651684113654692,2967264594893384875254834011742410495883514442369991156664,2783000438343953083767235945403,8277866534832960286672259315855013126523224336416122384862033899004781985402943251418233443066879]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 166262832116714346123056293099097681432954631539416201973557939120018476213824725890534982123036769546291195254471603375947416136701600723857928912425244808800794823734567652814540713879178184369936529303486830504810342079624367957334646748652591944046564430568148207900710703265267841103728991906747663721394984498924783879687547342264018166181720943578267868660458448852696294791826810532450694448457895462343081869518694790457837434227655554843620657141722233715259325733084122641855839101145054849318393390508959882743374517765986428694076447402350475647950558511679508741281811389906237749740256328240139719977641714356734110860869903194586606939874179585685199761654843506574938100205146528003127703095660610202448149236656153998020099423981826080606085101779234132384696156440094559350482252869954330334854919757333679583052291618196967179808890173056979524636649071575408494984856474114726501753634804902050173669084257775592667054702067584594317685997737017996927187608476597794358940062081655078031404292978455489901366315078566487074084786413405906849777216885595356606664000269577359024220815914308065912891815150891447391424764488773466820812545584056754044277362188967369435930417062180995368873716828394095471219235781105623533432558253351372571732730459970086947076954344949861852291531790843002358689512961950544260297226311516679145590106747831446147216198741225301042743045932753321738192230154631958904293967059622450286185786595234254301759085117760356798864922441439679059823128463530452832554367935849104166513014263507253244567095316072223816160134967943741317006384123739811647027214702977736181029529304619247762498667755148916892166205673940704856971478048244650190272681339152655481314096565239114029390999551718421639021772372582631227599466815005492790072883359799921716354920132668345525435721384080657132338101168781472931553649607638081816929418962376169455601618505601948924176051375845871014282381980876115003787019658387449060586566734407863245237906480404624661095274498096519221891199077656597663959772179253818359730271311565218825605835533335184255756111646775255193760510570878111974625421065307297499314374935375192138781803088329462080749055032616442661100912623831622600004249911262430671222175674744927960813741437902328689971754581647817026161852557960146099858631232754231198418558715061065170575455406582459316863296569481985801042689583720172476135578917005045993789740052233145599953730505986425019321787859977596283035315744322239771232556791170533086458241123469693171539619706499452921459556051230478212174082127860368909691564119741615945198940533804428852246721226128787981783378312867850867206724524922291024813800661641717355456436699775152561341517672577330485535664892622315464516909594375869413810285331265236518244420412317540264509663534315020512685416006353037098705014101510966910164435363286358841885985)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [224372021893881589261453677409097783870098304120039696964906095739931059692548,696978713618332922894503631139159767917583,295010370147111160102134813,1355834504271156998068271116059508834051107,1355848462382493110697730643467762588066856,2505891698350282099383929152553,50021243533829708996895459078256014497271934237011756953773131,35569466286038946718797,3773371812585659403318149391440,22499584807069003193023616844166595208206417425140070356264364,658849143133859179823835915022408790713776,12668217218895977696164887063205692574668301746,103778035609664949464366486875652743404317187646904,246855415556812377859345996966392757104676124563807045338611983834,2822658041669001642297349121499,5272233687963763423402454316694467913367372061165629089246,1838055605011838583270348152546302844438276974126055519365467968226105025167238642,28558900526089675608296515823445491,28558890615315806407566541582214644,5223298595843566909157872245292767410844890266669100180981,7356744934915212921593037902549055619119201060007484728831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 52956950857898344162106940432322638023865866360721270718750968816526068041751135923715794458296472006485661330304114576601942483432885269247923733653243135135502914355264676707623268979187159606228594255879002286293734345624914958935389848013852619226784694745388201236866520474076717570365693024443259594381110177496851544292745818974360576897181787652162339734802921047507511949841054985111674561341253470629123432023405803217021683801297954042935443168177683647065588673727362386544189912426371300568213634736135651638574834368393385749942748016803222901789004982594838349613465271139477969994080588383584887860882185981538071333811502331779043764572997626914463595115638528078782946190933399858392088082004947406319078623494083361399989366411204094326988016929140301316129185436308435657921607578711777466993787179273128815595643053904606021920984531677263035638501203743790645180098839525878898936861421781502331369271380747796339603545050365478891369084390969561996456568397627762014854639451448606485779347111021486280016092177217215080371986230275789565061379785325239824301088695633394674749168742075197546541714774955738071530695947012995347927667372967379066941001770497246520868498845329065304997659688294415161179105078764496809667914302836404250905356625964071438876949963377255632080658363857226878835952717748132712180435710319221579486203286389247552258977692917277435115508091836646478720491922575698738400324253820733536074541453019404370624052956499177461448124079801164074170835595777705786771073621980870226830477908220158542650126312517325149409863436005146370016201778061541521528509048511059534490395632434621723232324179094874642363644992119502426934751786343543101546814391349914123221671665793195385749876603247391993516392166232580262966519744746264516410946234392772981368136964517425417923723053395025883737821515394996669524584852976766896069621596694279246831088008450523133472275693061290408850380765767843183883100359424025866658620126230801027228504123132896641541663668304604070148858840447705787384489111595017037249791298463710620912709584772343285095608843570627182774467360803869691645719484628622910727205141980643985911704173356992643060283836429015610262145455573376508304650807725643588542006592080183060074201073134433860102159192810052081813308797354699695769708471486652284646312560052647592757861063888858451638890197408513191715180326865446057133313413691487756813179853949146498132872701747085885592966378192681341229355489755326548558908634357771610310551741974647851476415839755383597842332829894540475352311780201495721755139499855264505533678008716459449328958407353164962910800510906338078988632727548265380656293404034736557376645218130772464910494789243104092496877812777340931954010997913502581776360650255193135327944872108173287768132)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [153468778915926692635164436993195413394882715592201,2535573241236033216411201971722,2228558066273594718585722775051,4070614040667678711781740520974,37783417958417406109257,45198099753389030289984308064023094651805883592846432541222496,646599390632103571194320622234747802113519118306387560,696978715159825771800767841024046118479497,1203380024952541197647945583918601238226574,1148890979368570627246405889747279896258197,42186513199007738012716960768879830610330741637820003434243736,80426164181598483535150519161618835133,42185973751597887160077751101282834089289264968882945262233278,225275653739574183996221209437897664920928432164701919660378834625900554364621,3356868831231688735238457480320697163241145911187006631604207821137656,28927631328010344125184153552868974525478780648023265453975533,20771544739177414800245473228105712,45200429422023095082534395262064256747599554109297457183205375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 297842444466861592303704387850420339730721779646771382054914109281693127673758691891631658092060313417180601103619644399445292425509082870437591317556566455441461871193865825343838266661172800691902197954263381773869850018197056199417953932183348500320061149211281758354700474071075003751724651765669455500053940587627274892087958680732179350500238351025104018388192282419351294612797907854023636784988991525010029622507460768026194734575983017153379104874304857748350591491493286793952868505657068258200506270867108343022015824052781668033747821168732795112391488800266450198387862246799378803623734319359300343737859218668934088158250023294665459860216161527949113535799390142139362952772063380632141838484958224245451703195029170375756057149634023207584982184403289978924386319872094973272292641799808123638447363900041963008054150221735290772958307230391431145011864514166370602758510358201066197221451891836512998992410361218553409164352833272447150195279417058736616583558064741706833877582220213095313802062491858759806897197380048627271921390457280741823295507547889685195720761711695783112846089326512904142004998175456836750376843541862572316103687297629210998533408041677662383674510509981110011326159944326677807789472340262910276079569559845060890674866573204985036079705105629162973097992556352160451971177422507027387420427272701397642210054362986239531719236396303657347430882606202983678307245374532153595769261824223144025897931079861477594136622660291130160414427055413392924753141006670478259464176297456918499639222619674518449996182609960573574413431160927603859596195510198579218678191565121444739842021675450865600589012069289886133347292140737672947141343999640369673266825910360485305811061780995072319586767562433036952947145453034123925959714126484390667014104478943170348137879414458968998125817423482526373617488448102950025175357476764800008817847720740087672974426571984825037330079391150794629586489212806943643437689337321993105917559645566740366765081497768072471963440224452624072605955685440461466453824872438342285096569134545084175143095029092166295910543695027712638796808849836521670081985164732332522992060088134743151840172706633764175572644920197253798919288245581865099041930371961519454144231752366242484630244219118072530542258031779017207451719196734919033597398290800734003974897526615067590275665643872854674521008599907365578287452035574620833420029490370928261584537517049834520856161408368829968791706560328501521310587385538213692179279676470752279661167890704804827823974843953973852405867472081252304734258497553729354096422873992379386014615245672878629948768561674007034075384816264359462465425359978678808044408289455748889698782521959293617008011432124925514237105623346908742336354400663644227689951086282090364292429227597787664116454454309793273817672108359460)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [7847227307572777156875972429367208156514688460437712152578,2466248598445738116050577991684,4630248034129553413,2466248599036051936410014197766,20431339713999105425174209945233851235573410199279953342708675198300071944,3855518929074497547,1176158104351267937225403544191090550908954,101209516059,61523636462724291399048676950074767680685030525205632023645711747391364441204576306458816569976170555,107434569318802482839145308342963117006419727966989349620315545383466403577207383367493705,11106778446367742500895771396593903706864756811,43392476921829632833875131566439075205292442763277118508509262,409775835202420286524904670726090240152731905670543562418062633049,43391079190109909200448365144219631495850685183772228564953192,140245480879952466342168472090707634281,5517346150706395695378388786807257365204095881446802466922,4125695326173931627,50021243390157886799173428704618992546269777805203960433617012,3367302095947641991225313732725,2466237713389445674113899210871,2466248598445702087253022091385,4100212171067032228439365920890,370281917996879651430370842960261426566619325737771203353735997580,128285431239443295781565647435125500064,18256308055159443653868521228511395,9220516915199102320636307003103454759391935595938707187888,3723878398533872664338930378929,22717170371062338806881139238250674,4017683700299802854,2139420337929748923379275770089,3260977809439729900,78433863750121253229365445259921336557,80427868003075456252084547428352141550,658865094681134689895133317838673648691441,54446333413431761558496597556983573950013584845049,2139420337929586730020476233978,309521760131561166825892127,3138904102412898656251250532858979309158784762307140004128,115708176673,2822658050524411645567264467234,261158970269176840963729699,170161387157154585189711884206973069604,2278068411781136887206225062183,409775834343965333179997508055831266021909879668640411374290610499,1355828523638107132124878572594401634298181,2060181287704392399250813888840,23855145099294862578356314638480933167309463190738747312901573979977066945,3763492480381354750471275686338,2535573240645719407059767667139,2535607091896852215377641351620,18256308055154573695497837899459014,696982703573930343793219520547930279127496,2466273987216133617577186830794,696959437215928667055878524734971201333707,18012919148380612995316553119017420,2228553230421985696149980948944,696981374102783336584288512231770889923026,1838055605011879023190549721235615542563305152546551202405415004597970416540723695,90988513468014586241860721302754697158867238791673,2466248599036051936410013805051,414709334418695520510212311754886481073055416661046535519812069887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 447145358800456382606608613605394792639488733388008672514799408773004296707324783001083316543562229793905572443251604110938216513893693124253137842165599187783368711890810067571908262518455877778808301007078398715226936650958068574240042265066160887114739500680334881331267191642741291299462342560169544206875820247582335376946207928362560913680777727697838092214577878040979239105947866021913616741394890022521690377675156142277535068684856272899917371952497388779341627637003098263713885173255221142235657203243564583860174605069922821868428548332799304727053053275708652464550636815034750483293838995927748357257031879420678019971973819584518681566124445051273977849640247626228172130591508031382427621889680623867943980093069027305843692251258221732037922010657447999339245397046428800908769397145873089567740841273515608542948130021017170235725040442950518689245812223155571622676129439049257121363282710545971234369483005066350427841807555911115870326909565443072554688143003058140085345292277941920815675385793418651427621606490973925959207431348872451399142534952159300472242755383643123891970524427168459044869870506167168161527618937473113846127276590857410961990457911472559233441167240008800597404155453095534711905499371977224621108111176311197332901433362208871186489223727159939163584666800854834007163288645085408888161859452478973273275221763568772732539544207641721201955961864413203557176621839026053399028501132819766665230160040537007972110625754976817549215528212961282866759882220001601227929871718588392746673840796052676119817502722507778855559686910022630851340062236321111780518149878413702718224003108731123866016611728560683822695726733417345329328224036131270388370355931502837042392096863861915698947133087629498373463847812206484626249348367248070853163001370919938429387098862197602182635937598590970904783939719876584505414038746738232245337306974458788157759544357042722419168814004865571845677631817525619445942184527901254716987266755226052330430404318173487986220435548718552380388401800645360128638901378858239890798106972050649941603098045859664333396252043192150366308126798571523060928737421668085503980228503021825409380489151169850027232881994062068764666898217400068554620280782170256174927852357674089441960660430079441143270614588918886345464109571160032463452046885439941120610867048043498243433137733977223394292501188929375393898508880533165826080486641983908021631122702300475763724110682812202697587924703342417898765333840926112301185028953320165820213167020295543358270038567618623702933609120392207985078314561984566965046741295130258772160606763257023628819954516799240771519749328070263788678923732663009732697369064278381939130432722609924056367715194389400140581236065473763321315152402644800274677144657062445841304184315710824067073800015139558508974851044853530247598997610087857299789078446107684356735841896288890268784459714763135451928471005318782518814545727982357011311991042973038214428810370368080)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3724005336778040008708385942039,2466248598445701970702373595676,203564637007569168826786387330734454053169380077112977598928220956369497664356,5296933206669608390130338323956056114736908967441739426662,64474454488345583047091487192010599287,2060143812922481758209747200888,76513323897,538817876077434,111413519564295726523817749885969133668050146634467351874224558837700855413915221196483524,43391177266832100416575048054430074455416295674158314074811342,628620725876609398846064231455205559959739484718377939,2466237717670549634832265259990,4305911890047118295,64474616915991933142380636037341391836,4630261234711538653,3405119383649790942,14686049306118177408229581032958944,3050432971794649077610860653537,1660190814091042171452276358936266348060069298485606271797377985500889668886342653,2912028053665810876457991655429815897527593161263862749775191754550271]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 109653862909256355590350749439910795543078812904003218498010916759561020221193630237755019997560782037817434923573835366803340025194926141687066650847784985284263049850858580997248233313661101678234037461889215557421980255625159165983872526499940861131883280462784783107879597139505967601826706384361288003531411375112054793186264772846733854293052313126838313448945824739119059274808163739849683568872354698813510006184586875190923266306981302347755129919934011904532211475210364205364319411517521732183187125809976364958212211129012171472790030981619613046806242639005271698920507049640555033491650194191674839415754155826240063179432155118316464883792817732547136079394511553896961155985384113768020490900853341301275897974535134949349836523814825986232948431028291798733090937806255409161348140021811959026678903326981852355091854942546410150369299571000504776678892027289503348914954830157001475414323373577540661865875425516853316094604168796469984629948569366285123961113888175791945986901354958967813618039412834912084924627888428253717915825148997171396846010593450465587196194190464598813287538249509391478436192665613183788493422915134261751074235439949348878604348200286952488890512865951339924839313767663529721178416519051334345486487054663906802964266417660333747266594451253901215012332641911872527392339777731929793249961321337962292288028095006866601624769811837244117874471185367858540641160766813407131422576276226992219127984683203752554048843797668482392827137109849723191553081354871282830700474281193214232392973121766733622624512194535005301916808709474374864808284365208895958013233866423960387879876179278332521969829300652597156891284874614440924976002605600939688904511272095687126080804714728569990429006437867332457692298386782523037820143639367417873689428475307989157643359392556757273086800398017744238296529595294875152996663914699909161883077010321643823186932750105112509752512917953722369020026074389788292392494692313637358429186008591635036509029500212154774152189621490175446577824686876132639974848181717816195998757208879283625290735137350670578981510344484072047194920765711527088764060176872699352170618410381729889083145680592022593385990048567259020721508139295673807610158502284950701174181061089042599801057418660048592109260289495687080419971960559729379813709084724980632328366781706703429656874811766849887535726190106633838828825579569817620095419811274337367114829106912465383824233673831179785490271904513913450077848906657469346006304113284015741602813643025811302377807751561790493698753437247708891754265236926789433010978885348681367398863087521499669001031256770293874718197531423712246742505360208462216912996956576376455344272060786229096433530723433153890299643529313760989137300958797647111345645398055445062563401145931163523884351955106005524087718206677140884345783080254278965060345325428368)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [13114141580963763209153923126739790149806294735181393259425286293079492333098999393529,2912003371699979220277898213713566413901303291155186623383516897127814,23855145105877683467409824579406006776407164700595432560030522220057112058,195422784324518245299703267621153419218164854086011002478104994864272710970879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 175134907473590699295553028738648878980340672055286226520188824558640677757307372664410438470634014542456761205808497218506513269666755542163035442413283058580000589580200905841694517170741670447914133816282188762346211222947281236188810646982229943168940193161188178362608047055258305325392119087583198348824378719058228321645719527958235732783078450625047229412117466812218523161817281069580585620960533566316448211255320679400597663157843182029252493149339099052977476661186914373303941456206587148550930543524709706699745682053927500439639192564665268986815761914608448105035816061489001807632325146521981548369273232442556691321771489018763371650342922730522800232950461381466932514178819687192983913544255804025277274873034433891752659586003658277960783950428616444626414561835500299159818985982305389396675225592887456428206743994638270080493416133698935985115384271877177282690641620902194404004937581691471693530457740290152663202061877972374990991172523233379507129389584061116785904491260215634390884710079798534133068157958983834826774428793485761320088907304562076520568404346386962132663807069816666179167487561070409627255272289508100089764841795982903876657489732436948264806020344173543408948668689434043073701795758624865069679647099851217451162158362838440490900985848003620703090571731830055308400469235439065088464852738560823702510117428720729909475399731946584612752589151915518646172704323774863368843918315639661912515939053805195455454899978497007274162720933692064390424361172777612990055621521035722068204922086542479310411887256707045119167702136749112614606309904673667631174450656404130700417127158776490929367789515137341360483374331711182844747868860699365354557625340954566077106764865578876757159431138131827242943953959821456323873335956335364516697434874593406523566136716211504461156921332139453728084357868689732111909443565621021988091399507212082535900318407638659469551633528742589836834409753526912929594573599820567566207195198056293945204573061043089502497393293314102888486362435561297988865368407408719317996826232450637753378635375696621868475330870956114748411693679291106009926295739676333415715984819230696433678829334994399810147527818517348537828161815371598260103511628321483703777820164346852211701148689260628340947735909677934811815701429361235062292116639693613364234535726159429192825022833959230408086884543343577000535465962764314883557171058960593401238930577997551122105737869424492902782352665879358813081264194827253946630900001615640424919737738477237861117769179409071959922173706794594438244400623730384034075005711552893678182355434498913725986753506212095275203773373996105448417784045398677277569371366433657091725032566281561900928117822306921058376434041021237325434832962097564893206908)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [43390073726341256605061812383939437948178607592068400971689500,696978712888096815043700384670390925536883,4486062470865825433,551988664086171,40377064893355649838420633460799758068449476978725664405499702,309522350535479910310227768,305886717450398385488670522,9679356526429921723877484075679481488378048337,649587793562745516518713588897086735110165346843504507,20771713123205406849617474164928382,9220166701406193881372265095791792052451241024975831576460,3405132584231776141,884173089365989082325385052329191631558827226398744933721046908415842149686508821980018683868,20164396170651976201209078049434529783554607676330458741010058613910989204861356786617838767338771475311525586394539490586623]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 744921218422274551924589249011389952567110103903955342307713156494909557262498076358866464621869107205697625988491450110258547626557083607618184589673858524963041557708992283446765191212431102293843332150073162206794731324488892520131895318478906879733480364579360600505782483191659937891495470961557387358846696438679357205848243552089489919077717353662266520830176876833473500563255739461258553272459723748481564251440230626015092794542164120946117367142316755624017370569978323604518751283036340168747314365324921259604213113249491973281483850557441304850532439075340490670308200564678972774818240754326381871056886901182027560964931908632680392309890954768916947120896051982659643213659480921969495019017035927810603209620023424322345990503389522948874503407226834776957666281305884396197559892084000964869466838141462992744294555457636587133107494331520779803556204786865194791246741080296917538367920302317357949360810452869772379609544943371139640249371309359836719349081269253400551219303159866731064398587978772087126359710388082288697518743311779742490280330054759612761697363754041059248124910492591501817047243197648831723990502942288165473312294072620931170179007117646566166578741180140796740620712240799447600334696982721330885618266444932243645593159107702522497682488695164042302845407407984452356247373017692968253791047399837085958895443085779281551462296069496258060693818248310847879807754115937807817208431129978795221639425967208204174773813391332350975907985067702297088766510253864982326080130743115493937407996351493190727593952037983491406645846106154698872438290278568330610297478603256204180255068893655647572517762294959088793400588259036575410894849738449313994072480725692634110646257565461939004635772331171210199868270283005012493907602239039236776884603216724147089395592491109928336999419639797804890657590985643158666768718716270332863895805939683746648099615815390837466645129853203136192324253816609522852816803824852585737872767104644294089639558495864653551672375110030764815251188692697738331066845667798474502213138974911687936767869097275218267291777461710078575914182675045681733519983439745656898928262985115935745138502718010563173386650642239057576463414862398738685711268595913399187600724925037235628883027893532556156280545910700147548716537300433671939641391358354281068775057703252089070766702615723281159592330095370232224124524369334077422099404562294170856841123116024354408769677344209385891549010018252377877206066031325026007646776290192764177598813656683870906287882337945867768163253145342651355572729756979339063720162060929293666417460262815523429285181829369198084044139062259098124424745521208260902799988892333380999521664676882212555462448845391305989443787849553538933933282473838933763520792955047521800413034026646037250184828745155680)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2746531348519165428835890728047680079126759932994418552897,272040189260608449105834050,272040189170404508719329347,301054408372735060392063057,2047364698541441415170712255066095569481811,205376111140952779020607747143664021593,43391079190109909200622589716083151989143932982757500532207720,35274390528624593088617,2535609512109908829257280139373,85080409565408419409273415886410100846,3723878398533872664343494799471,85080409565408419114035370538346459248,3763604910925408868345191477380,4129922732009773215860739911815,3773395996563116707419159277704,276875892503038181134446730,261149819783343572013723793,1600884451273642078566576993584330863791926213774299973412251792998700842460819732,85080409585204574687299987454724550949,85080409585204574687299987454724550954,298640689741153570307322219,272040188053505202720518512,76512670066,500940842727612975655387475453718418338164,13660991496727519538253160889300454683435548174593149930978664407365256553857366012407,261158970233148043407831544,61149356139072222536005628373580263930,85080409377237906365162722457415201275,46772379251003239800386591148146404136132414714367]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 144005703195081134577030795038127225064559430807375264629399261764112818535996076292626472376896205872749474274762920583458639299053661594330345317538382490996596748277399765955209233165100988754627555165938592188290116948654347291285966861196928759606470082933103069706149702191844249488681529842909460091833560070805228648963248580007350750576470618413018822624448534723020537644697113747817646168307547511153754137721864845661134253180514425165353817627254903216496457753704001177850355909796749292713317430239880961807624715316839403609381444534807930776281068832567107563223033385802357622407917717693994934384269000150619592141083247339108712477364063372374228344735834358507023023992963753601216668724290706560150716715018617089164936427788454917371506416076115752461191690122436018645210621154980110773894970347616982043183577158466401031263909486876161231876365195463952916603084442185194756312953469766149538805758909653132375434685450986790445801368984004924542212794841547510899103278991295328337915661251803137030468606824127662939087154742913735542629938429698328274155255975111917974505676812322021275950240606575297860065160584613502685088700415841534320684451226601903588743597493411771816152917120275470889394590653093043652406891876996192244425067773537863460961936745489056412123414316150889553001570813881619656133111264375706847761032613151528790988551012450159859418177977005329739420781691172315366716911483866565837994971248631681720979608934306266220389499472807565731496468490930841782817348847357386251651841476097091467207834733604634540383133023754417612877457370886367853228610794788933635295297984709136885035379470558441676497864807430491100760076597314348914406341115028736915905796415136921617363006710012175320478361677071764247064289241202382016185559174286106992005163570023349415055266149910419047169647806184506198330693255248198732668807098341448621775165971004503196336836347095830009674678658192480823316398719765267263823048668455799327086149873042791375005497577290341006903449763898583628278337525240433064932740974820614057859167752505272115379100062086209039031072397261345182261012236629053678384891309652319479586150507019892040222428711199574472830299023211091821754510971643323622739255578112685955372427945290506954659946621248422810742981176573553830271234677439941383801163162216427520043099843626156287816624453956963815565379055660258538549088262905805130081924924508881854356985697376867159760870104847471441051306449512886571014283603478314460825175679618832641814072110863278089205168117791111050955839350168813023591837312565653854941586416129091257010792603078909993122604679227285779642297176657814750803649913060919107947606335211999186628513190105555972917289287049066661347899484617187814976954422386613215820491048343733977803127585327466072293790903878974246898744721687172)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [464033369698822,3405119387944759962,4129922732009881355036944904860,23855333891324536746637619201542240848542141438633270001314406052238078630,32470161110855148253863,27585275527173273471049207911166632,3367343204000643734258934493865,195416048017823284996869735597974236764330206854423419640991707936160208827219,12369277602182127679980933209002698280222442370543633442362271351538103167,3783299521305050677263940039552,1600891688279219396016838759175934118643035977519997386240796151110377819636675502,305894982708768070848754607,830088167831175974675143431479969021454597824600186991457214093466924894977700788,253902021222753659859350453,253902021312825652406760374,3763492480380868238557358764984,17931789507548154728430298143437754,2466253434147467120774536541121,464033369764802,261150115777978264850510788,1600848265914471577797607858259687579288293779558094540365102799868573689470694390,5608231720754060481818538434156362915860104968355341449277749760111615]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17281954357684045627043395553277603748973131197824384621310786147004364890473172619704883109390113198881907574041746982422351981745580612072754107033533542446593018581438718922804391703173117011995608408508182837853710677581463266358785110995802495982540001144611283167584747768341067742849666437011224540472868739925343835395021927863644637847252594227764515309810782802402662895143490304786497341132108640357050084290611591133722195710728376813400206751833904897672560689896909811501255423100141496398637073643565212590018465370407051805852561884535818876232115571587353195121068819836505305149783424853081829692095880090167306493748292463311663198793197476698198690463212922568773271094055105341929189676070771845121097466065316156623421787862868997444318140593313104605938729502842585016683230650995575994339668711102522777654874548600454477234340654051059894282667139755172924874103549618199371250600953376082991949587611790384302980293454135419499125820100308270280180234452020182512338457165587840110486559609071566890213994023779617899170188063687267216632994158331082038345377814453952580530717060469209557141746279613546274426948136580666371221230166043504140722700045090597911642236520066661286337797904789086927816739279811381050768240997595524688973160473353330660745568600000610874368173491573283097047854255064169475428412312071732815905296925399433894456036391296396395853922933661668635890931800797196285151286821469504589770591931197833728502959515262101201539327396218690256016203930729643810442512864794932780005230280526769547518938234777595717551977009691500201867188709267435112336195880658897138862425269278596475227214667782940724237633084006906867451680242972207159516011763762248728152792504553586870093677750640123159284472098861334801250556775417237948318966853757841843189539430959115946159906390999583080598726689543057218074792858070041204302204516229206827287956066075132675816322177024885490956868130393163302045344496337759566393686721948865362967122566040624327952524685545449653825738702706730864746624560148587049715997139518768603500089575875484640101265137617983410845479930681382717596656593346272673146179647982932080013426024131305770958905249685054651748820216405388266814049433636546421739416088668943183650853637292840351156294831722998727086754124635044059721644894523199272501718147506349526909877916173049671957867150561602668607079177947115485193473403675553695744543372129698128241373367971293989346484245665933284502517509335207669510099032712213488099326289669285630764314162078968774719060937457083570463788287069531211736046516105687857045183857777160008157925426094606561679688723254729233748972064778868758459591740424359571414776569733723029118368120200459092312843553160978025027777662551410853674098138717327068656923948349283399131032687795683551912191345599628)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [227301668694507496554771466,16949922188047217948074878024024687517584208974,252578308395567444243251493329087116368,23854498049048885869700753402347112053077555667078924992134588359199864033,2228558066273594718585722778862,305890112173789270858413305,253902021276796855387796730,224371027395294873457455180302935306186316668089036379382558010363453127177604,1225160094983875471135156084039174276527498,631625224633317973171051548812345892025742,5174273840196140618331341941049137205503997333,25962742186043669686324902279263638,124970522762387449692937007843742891854949435848088,137391190420602982218669181688418738300354840769948,1838047456422767922988711025386748295560720187502399688231572354252972286640567752,2228553227175755047148752352714,27586166881482539519958691055547861,20528215254728656816774550814504410,1875112693064150273497473662490781716487517925901168202607308190151505965052474848,261159413819881673613489634,66718790814594283846954682865785091975930474676899821631548289190205828271863298910222466913833203199]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 316733472520513304475045109941185357986203336839995642417748542343103358847362393951230525739525881284345717129518317550164592529342633982564939784314801103138308067258876400232189167522563900083446518368894868480614558458945249532527696534945043907602181934862727846822439297105435635246990921002971035899872218551395924658668622725863269622714567826557351575068976889203801420078608476925130228748111204750586442053646673199486417026900391787944531168869371845115216823233999603988256209138897025502450275978471145829105601769698932492828463265602423598688263644379726875230194648501454215621097963797663205630531516691669739374828622637545276625648493595910691195164962950647057051530298269649429748416434080974493087973886812050841158570436240465111501722060048838529646211496352145629999628442381625609909097205543182220224365355464381028927003132128919819462901487206529633730252582148044777611503771109370650556515863241692696314667095186284565562279652400518954109108362009813258915953348093140802270866318635770432177080275570326081500188983126862413579607353758719158015625721405238891975116754732832574844486681613810931732219550089535027249716983938626268863532892468154778596380921345712687424793302256055670787381952678862743516352550146436490600208655279243768662445261904734507459749006861112177954700411093212589076138614173494851384236393629127171371269307400886375668984621854724669744683531176112364494610078822453778594932572600975973816680610614355836278945902752966938047748319715688744355151557093324049745305981304679755998076094303990598752239017749869887679542591814298056375136173778557607997405778080978728644702744553527616644302852088516553445304583524007664133931431058266333380104310020332642693588303727754700065443960316917120552959376269359074653701207618772159882773877837303534094725689056327309068751961207034892825984602588012766687802881497095564907103069411008475407532843424973341596763818220030470775633924064782010006560054815702378310274913941162469252274682690852002515974026435945450619488496433852121681321133278009141588004271012705709597915017788372260364715908787194610882156669389841180083505113263181282947336265741632134194898292862999667150218635633720617346823217130835971795514025641407971744543160597976354490053519385937083431531189867793234314341330672507796562773004786084969115855203978190026981499531632731456399562288240511337948759579954041643853419265845273207028726976493097663959237103701368658416749591348095720436682998728409909525361199736511758510592012912562182340506859397494120972588180968170990321740609627481861849526270143290699312253449606244412802506528769390629441214970245418100554237978454900723810173206551357210555579629652150072037075702382265986925927121988267963183150735089400154276978068167173152736416592694371957809460334927808828)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2047288275071379202564536148503400390866625,1667601507360518648347811434186339981862300512586621459943953918040463703859541725,168165922382542031209002784850960856801,2268139497825436967144715761516,213350911158652800849216742856032139125,224371027395357405041825090237945943423676459597870585430769371503007631587263,92083500993,631625224633317973171051116414000811096003,195422343098022861381593272901297704043681088181851576369276588154995498956756,34424203708979916298248579927251856557818680740461431743354234651003942891153916984114078402917290805427310311417,14814547525789169647995104732922967253239631548209498245981033845589808193613590837247]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 245227204123625977119993382738660612466059797062481603302931118885636143671810055849069417758363221996404475352509770900775155030664183091426864868260484206602399109315824982194913990613735126050452822395716310801149462193380071137595777434914282836907711320691871621747447006068968899843780233144308072024750388847566418767138557195399702730890104025184661608904988692491375292128087792999714614450516098458387343313805656013768295731498542975051599754624929699259767000907431294605183732148287006052984097755863996404672870314929160910656474313213323640848343239345696594765332611388390180707005456799107782742397147278858222429380685877776428745958387830601930764608693956699597718042045764009366370836523966201347380317662592754380614008437215635814509959593824181975240715907092753232810401391509813613322970136590801439404450657586136287700327618052910559046922263632266646240160210145554431314364435202207155260455472088116815892135999215167543035424468719640795937850629056600353857994291910725327222146782148010401580040981709342517461196123296684209269167789384266254219590810230871088188954201101664033608247333683118976268686486968785889623374757060328332610687725590808011701818730982224259691371069595391044728578008217518698118057898748154088730898238355937177441824853184936366952052320965774978509813410885526382881580672426906701453028634489627340988328993910795433235391983891477115424469068195181704806508374442664576118934493736443211182167680204970992394244060152433124113004806144744396468408662697236626794265038569468577068980615024515213897376724746270474685009516747539517324618320061635805279418466960227544056754738285137879464935897421453424363974246815506731480102166686480717304973455213149857559560589555262818475068591034349860993295926106309769134799154608040389032065290023270794265055263718772548065033387742478601557208548194403212242750340508526705111280679511173762406319164593697511054454910683960634396319947982226598926293372751541070084168708372909616785811481514167846003183867252538216362679975979178626683508067879668232534213825096506823210360656636407846035900734909076444562720302552983408627249647271116157089848065885661295612550720085082483382417519335875222105626190179029228772601239908680254233474476993896298952428567561979880457197093035840057767431820711590572732608926087997639377933025114484250874342577324136064945963777798966307394958922591302641147620010387745972447455852767300135435457035013761807408306020107831569688976802237261071964590652201758890416292045028024455012079402865505961442751688960651299121563865340875275114193096980636438505270195291075913474867790568005402230972086548559536337828986089634275309144546310684948653546861341644894345204835302936248817704455694203154242703612844922222288380685653715329024432341701378676)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4630248007016659095,165506411458017094789034281427580106989,30992789678532008598214867193673966,29517763210385475909985,2911926024749124049417490532706668231546669169266010594698312261220768,301050276302176912354687394,80427705743796209186721612236208454051,3179184782133857213492353776036,45803153812212018874504323989431710922491909462046297550895536,696981373615767782922593417164850370853299,2139417918750340433185952905654,696976719776339251570046730901849897646519,43392550538493218947354931942516819017819666312726199799265779,5419550830796021552959839837841738820487604361680977541630,4630230441943579135]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 29565645709874249673705130874977145600538795839512506331772860992879233400233771171660448748804078975488344444901292538396792935952997744884645997124080075788902783958225291167085741605138856249155091293540078409701532391961987802008906464923686489815350155145440523149870696780401499619232761880265406139690605786851439426932767845373219127416181335117597095207486584414173281698378333784205494056935694629388789555222302401779451778780299525749584434252072150451687150035891994163929499210422234768127343156149997818877816877190959409986505276835299624283380591982964791687521090632191291913374019957205175645930154976542611840590369710013115056876465393504948871067956119394243864516273161290114899865545531732006542781750670541145698436834964343153489508118663483963553996934459844805834411801461615615246931284206789064092533188075301538074054839352969655263817750486974557377644039835963024974095668516283859091633442704668741865044405648918819856438824965948551209102632554439156582132747125388755508316078736787689072070111292064382514243343015510473306869327960965471403310658738422380630473619089168656161884663714748317923491020533523270515949327293960634865754825615698061698679236985422015622110302223430453746960711492635250748927017897159016015922789106099813981822431011391306219641313675323027382882128424553192113585641600320345612120140275930035293526593718229730582348710019215377669991893118870268828593287818574360684507276171427320821000589213643993124830462183902234236113002920894773809267365697236633666493918701382234072299472094190448325079054039653887098024812395171698259231679673531656715389819955469856384080312917495322059650690669552196423838438049180874526080479963916855158486643424765841814929813555670980724049945993619529678795582680885140332058280080322918970934109006188719815503627342230269699903136235600493620096473774677617640154981205221072074727942649005827843975690925156008006449264315712323109675178354677830905762803400110435403187272168225163068182639376160031298799996706784851597944447160322929645591236239747228330256917410975306714388318704081984223635260853752356345275163285376266296730830372562494556781447552248128010791192339305866728346286823214141633623246678857040517649471944528380114630209424346744319564803154899098440815513060843668093009433605792841327133798141891603599167362508119126865316622689629110080687120612786686485600154942757954282427659062756283832029049387588055754887291397787485730645080393356509760892845500864920158784019176210245166314999291744991252735192043622379752687533989408456093633957568614475500015397463322945052486959826656141102409913533164674827385681900053045023708413193885246517694818898673758997519537184110660099765510373096872924274655052123064307735686352655542563430157)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4120019202840080170389483829760,3763492480381300654496773192193,15745023091536398202709564798879574753651931656,46773628223418737879296611076523108576694528326153,23854538502134731153873790483999473438675591699487629578821851760222714386,2525669720921750189614031714838,1600891688279286810695458843370380574323884595548257976973637685640508177444420145,9858089164411542059226198778671796567923636834,3981527350535797347,146892432085930503468685570847589284462,3733781910583041524623104555633,268414002115584923433712272,94768249506,696962762638974782829834699979537490393764,5709649634588562268607797672161985380414732986,7209771138712642921410826533574977656219693349064998704308947951511136973141902311410904846220119,7209775226212565844113141463001306924354838032830369243700829951512074512117658740141177253837756,646587696255136853871001181412882331510687149251902409,492802905757774145671260477681948747464439393967648421561105253279365280010352347870243971504047974431739,1148890979368570627245668020015121062181887]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 10438246322413757254482911535862217375238464804422455069075582623681445300387388956669851983287739962835735101280080805070290713772737619103531311722038477312989984593495916656416636033129716392964784473233614008396340313508141142492083717603416826382544188880067939776585069044569891661443798241489992261302579461894814954666625183662539812511121527315702446774315556733639675222037107950752809243518980305477123099619700773002029193209770971145176017517646162105522677339698666416047837474229297618520252592294838577320540985848280859710457502511740908919811255593433254550205509097904415739459332819061239112940836506679610073787539573144195999800302078431707217883482515081216834362798924677824952420684301634176969753572811495519920836885563285938938762662709758749902945734758336721650791315921127923250860714331631508585786097308400282560674180222923990781846612789770440184023315112808669480945422877291230390400744146018589803279302507032555262815126492038061525732383731359864820641477553708725695684813242812533124345914802072811428875359042272796640805746990073613179809433658954061753657565011211167846042036908002050189858897238346113323869125228460889095728694163015020971517175414413115010084442996682917362121652219014467454177324196473630471822941629373809374655798060208650213024748229725477891607708907451347348036665215725426836572645568329710049425341514142120201726630675109829749746928575892853959626169200823778546192315149300403962114254303997883997298313815132166412842356768166932043613197371433516589676187565162093541602302760818826619417692354025686700038533941532041564666974827610480575572072760618116664930267257394345027395215784756039082138177868647857424022659137774762794953062674733157389121429621365288845000502845311891811696004304721985718696433236902109415031337808714623072963910003411279289690115906139746865523366765138644320459415978881600241371768813740184708783408372201615903962355408720526220580511297493337728358829721070625020161477137388965465156567723093715643346784244934715292017493244590245926745749358846556233204142265923071553614147287430112563625866998032029420456317474582357945792970245195964226699495834412906578635523476609864661379571044815548529684158764584978808079095656003235427725036431498689430655793278358031530987771980044037931658882476456141673684902765284005848507356695734762110273902618780713830329208092485197008185359915260144972574376145709826328988380075764771187238034801793292921314035598778043371599406718867814310589753819960582987074797788094378957837821313019727840148819287404350726160603676880858575360288320866788997512374919359684386704588159183952798635861639995224291769372755337244782931167320358280279003615524886548876869581739330758602670486349195054312516939753702708749497801429381709456505605604187529283805156313287650837594)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [102823148645,168167706273830821572112055185643945067,80757600544266084901756893431337685036722810928243,745374613549556815955937731243241080635645791698959535,696982703330798930958641621352485758188770,85080734143377154207030551772196125952,355459719818008306813658512293294461858724263826417304523476483475,305894244658814945802501528,3377240671421092814961251073436,5174273838200919420804549104320636114019171741,276875892503018377040215455,2069121502376488532259658396730630276267424,189425375231147869802389764286326652326,3774576850000393107730978278307609510082714717408571456977923626679720,3723878398533908695342758247849,308313424697861878548544938,309522645521213707139399084,2525689066391177048127170461116,2535607095586705494855033208254,766340952224806180379652658038812118550896138417913304,231612340956645498943448270201068879607690880973808688465408606789771910462970,766338759883147197249221300057960710431370000523574783]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 18971869315395633623690403733256707634701279009092297792370111132109307825992986607286209199135000534185936803082873706600435722224739168853149954779074959395143693930167736308434373604534713370404176975332696927817102801625281328642522296210870371522160421497082074155613807257169659176887986782001835828843296963736817465529608188948413483400100953424869408780831819094019995652063937125443729901195608967537590025566190508143369404132606987394844684817194735621053636225000774937535516304583803784264952248113489025045592048190309932585114917884719425163382230899742765577864961449691003327287433396425400383042036705359795791467198475503429999167546599218905127955672532633983397278430181095673256741266763124935442754273786037918362660134814366247885259144326104661998526857642609514463955853949942444936524015276012197516543594532090374506434990172181920292680682793887840977509301794615868286612397956298865677680396185715672259098528861084471835662910790532981518920073630511018110600518431684474487704357095815148882043304256921367295218211789468348218712008985391333923384690623500401856094500378336698620727769216714979722979659592526926662615655018906107694970561743520368004146881659641473567618940392736194709164450390529428167431252406818500000006823310858359994398844368528600439371815432501258229134879592539593544013831641172484565778507856698109012529901059297073467224064099333958981388999454984050147309612900688021707573562293134284450370891369265662416769621535702837048587274837698407479104190226835509742819688394198942307155796650620620368795264786393679203000912943206782393044587489844631877363979990841665182607342180892158160915427127087755136465753264357951726800492339463614212054972663478075872656594734892198585481369664513891448981798946983323558183782828571868970832119516963216669787763808610641892710924823677746483634203721121041405350745238415321507336314505166541462015985262065475614483756977459491610348033759216734952254683273025065507363240910281509232869786789865927076973375257237389243577241150347441980677355392649640646961117324768911435683801171387998461648134581971312547708779632070023910252730462773653058565096412672366079495185532023641222481284062839563412352803596422964917847095105094331713107326332046527988303180702991718655713670942128591446364297242547489241081177591244772375081685043616577004460928173332491832453790182118333866086246735440203224320909949905154192926187569707519876477648672462151257478532633655609064093534283665212715750222596488486220447288389445544468970535988973886471024677778548610178830610253193156905819269191692059819974559308204962606323162446062648293828079946876310585180789198084862966532973622626456848693072153265212601766237366299137679976998785935737675684096632203989346407672589124668309433039324420)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93181479509729049178355099539196687392293470092820,309521317409670403855236629,2069142770024421090913625362110526580735510,275160580959274943605189786606227832344,3367456857047807555323187478047,85080734133502650473727616095751126562,27666474501114692461457323891506730,3369037809536089643,20528274693987530789730627412213295,295011108088938316237159985,309518217924320462598323763,170161711527160271948743985524848082486,3909592909584809527,4125765703511391800,3733781910583041524623104556601,85080409446555291025315261403993488954,24989127030200700483504968248901180,32470161148255189777982,37783490024808610938432,4053593749522497089,4053593714894323266,4486128434318425668,3763492480381300687475947519558,30830500685096632955806379701878344,295011108088938300935814734,25475914766627096899847910121717327,208709485307637860243042913880676154964,33798488866542830009946,33798524890939925085787,696981374021683408729886701797839614033504,30992789678531565876357098164436577,2387020436816935488611519839843,257530865419563517665394288,291385068013400438760291953,680645826567217257420647813165535294668407,2535609509748473419240485961337,3367337155829698741366789127802,2535609509748473419229479878268,37635573774458804387454,162184477164676966329528653120705019520,251480184870609704674934401,37635663831053085720194,227318677565578017557153854616320654981,4558172851126025862,301058541002001273374523015,3179184777706134175467579653768,82955779722,58490900147502390790198005455852813964,23041728506161468258095874416721549,696975387951878086046353748768245974449806,102822362767,696982703330798934589699265315005591994001,128159419940173977735020178,3367308141019678125708655869587,2436534410725430145578361470612,28558890615315806407443396011277973,105503637142,864220971417239,3729330174547213976,472846642593433,225993748123297664182642430146966601372,4558164054496525981,4486062439458422430,2476109802223759482598521224863,500954137036049498684588010755248139681446,22717170354137377332263135310560935,186110175648617515027247293419416600235,1524614557614944906539621125509312399687341,1393964741804221002479084519859043618012851,115706871480,3387157494051966750919270121145,691534195341860557127450378257168260021948,302259497341747719458078397,58441194949686898081471,46773717415497865997893809079955547247503487942345,472846644166346,163513948826715592325604758328233836238,2535609513438380744113234329298,35274372424054317792979,28558900526089675608296530587434709,4594223630059454167,4288379048182891878979671703256,2535607095586705378276464017113,27747218134252147850971,265991427100954327112662749,308311653612226236653715166,16771385552043762138272065226210347490375122664,355451483966187574108666367049231875671483991163754328107354603241,3723995678507222218809292898031,2079954478262363281442927656688,3723877190198438995841274101489,261155133526670056931213042,2535609513438380717723344649971,25475914766627096899854507191484149,538817877655286,2228558065830872860816693542647,5397411971243194900738650048891019547103510275,1012763410524046875134710785729531489566469,2525689064472805861821340204810,2864621454982070027,2535609509748563508813944897292,105019397459156566454308576113694752525,1388501613280131897312077593726989168688912,538817877655313,85080409327713050205361769213288136468,2535609513438380735317409578776,631625222361430574600788342190643834666779,93182014901860987682717686802622395479384479416207,3837508939080613816,265995560126508718927527866,20690563683795981453724519863500736,10036386238300503480278954457618937983026511817,658844488645086475197946986103024988766154,295012731618618159744040907,11374757663827588398099084179436227498572005325,20771713134086034446171294494179281,19473341764272217500552294321602514,278086736225526344729149395,1393966071762393449945506189550689575059412,2535609513881156660471224090584,2505862679702257599573681913823,3451289531248860724388861755418178402721209607717070463754166637838315,3451292827882945163524283763788027386495362411379624348400959299272703]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 743435365557012645496291604303187918518957860236606018940311569125386448903651710266913635074035091995024111690425172483560596889651659677420716908858616022868132878873678831849212564897252167490850141683629381679199525814893060914452021784227203672039681035710146671199439339594567317980353315709316153317424148193612697077313894700611784369018605480034959743795025016664665703231475756422541030692940746146129339549903296329076927558772628637674854168173677740607806440174659036145811806612375253017960762517304962903075351326818579763860483274736421458276007981348920290483879135418979876703094013104462005196658719391510912044167533983766798871269637758573068966925543170181294178112574170575805174262064495267680973233446016199052099315358215356888431212477825216447180576504175963697505704144181515994244005198144036392249543843600854401868764190471613736682362584363954239587133271526820157911642547722101633807903253976360798773727023061216717273641237904726100932110223796032360969778283318643003520796719801346088822412956364895617175855447529818993404823666628190248401553403469031738765886505617813879092855116240382402714935249185708266779819380925084841884817999694789024552267818345938190789896733202304989399179040778595658750342781626072876449506729980126200525026117242408014472070060851298331038164527469199736897761091106340474210455917559965434757980469819356077576252604765959984524373589693570789957683963808732056779902983374589766427044563707544759405394318475539578151654540106770081181017702431518744458975464551602845469424174297682852909531522759178917220013065975135356202351313322488290559597257029401910262736779914748601959974491868514162307481240983476105405011058038247728164472842831394768184670969775297330425043699501146638930325658724716963048889930880797873824662574081769554080252140531523146080209911256984046492619079986943163632767865714269774058505455646611487144331498718551215583298199418963272368060873856681527324914617536639785803591301296127170061699220143374170108781251792782948827165277862884809043516707781359638607939976951886554848245921637802031222840752902392227856195682523309619874450404162449357787117938607608865756573162172461212911182208505719547373553985529625137330101012136495191875152859998151025520509700888912366021628438625424626518164370863191048733969835825757249034624418364325879771968180443630522299724835892463301930921367672824439465373023942356779682366159784176897276824433005756750004222676979260138658809281586063690510629187250738887098662648299238459967398981098963526299987139459909453668117728644989261171376713443376167958590262304732124295932521748619392097254536500988077291307147418861027796641157857791265195276788963351244328018221513012733782822140977620713779024852073666105086666310842777815993546921021013132647554657491277346924411061909534920533841471572908255138251872678102758955924887959377645778842043374774427809022606114706737838320762503130005160764820346207741500692540234670032065944931078129561580864731697757151941719686947052114712735421509204884335011981551612852011971003025779357402739755036401091924368400965929851213463865260234843507470932910557528519167934296606638186998679733770835870216)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2416730996873926539914798481529,3723878398533872664346716029050,309520579431803472500277372,3179141250915274771736566317181,37635916076618324099209,169497097677846010301360746454853238940,37635916048028336603308,93182014782075604157227697598236795637672194752865,3260969004756779362,37635663806857926164836,37635807867068273148261,2228553225847157128276899807590,295005647204103766479618407,261158970827684766871896426,25475914766627096899847910121718123,2228553225847193157073919132013,573444380758737684479091283858703777074887566745145030124991738837666752195990822142653244584724196114900,127330230972053134337127763022468890844537563398669254337857207619196067410579565125714431]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1449629534651111033281965848726450764408737233125529736254746823711666894971803008044054859095359711047846895274458217947957250777954930884106185133893778390827427373550490921851406986326499401670048923283895704606871717762069985537668567564893176498796309233496133250801414278949650569910754591940726899917391220373718134190423714727259992948582122653947925078410254035870103111978049375079007771615224982856006338267157657073072228380945102336410011212381291999839850935592055925534815413188711112551196806775193322699397505171314307748734495770252966206025406340511980097163854170496397912395436366708096817462010621249046740732847672678836805013059365776450100997054733022397235886012380426059890678872660017277933887108022540846154614060607431735033602940306489427745545836508266291310232334742384055339575180330041991644573666071741389745016138254614942059314058510493829384245809299445391381359584757118566261464529262313170757045925978165448258398698102632478763172834528541048164185842931211296354736369694237548196983474558441037914436154456409090870532383560554494152382597221674108317178645298081806955602185701475329462538054881635322578084173610697406887908439389859830972075205113392913649286366809785624862375635489451445284776428770608307650750110599515058276387785728236412897102432427261610573969735148747515612932683006532765968327496733836043598271753945724055363741678693574886982443356951094323434442302561897323895807832351344166607954600328341860013079920471241927456370344022023004335255796068847728740404845691975828013916450283523967888259449718072691886373667632031979567715907556029423478865977852990566850455293656193247247963660667844107317802301294940815165900990317448367074458134670094621617267801454640475166872064764373403095467868138878261288487602351361360128181928211091832860331189160521845322423367452251046227937514105326657318030758345271588462516075708550263136374517169558454643881486469816956621042617174314239090600797915207630820625163020320319192120528036626671644426905378791589918867747864749168270854579225811544008655242603267810774027011379131984887639227930292731316718618520993691297559160169981579658178275925961179371396024584353048244547009599537339254368577001519134194847009827208976795958383824154711923070014563240289818236984174933131727773714341490189075229242236090368509656702846496393848217511874973687648787669949160081840869012686352124330127185924092106486111428267237366477469922686782358175663456330880821086808078379748131625387858479714281738360328628727262351733916932292635588973451788642818081339884041113707213497453706860077125643888604116609532403531003514619545446864735421273469366096816521797847296214101431192079823460941461491316548889164988960110197652659963347875500102534716439251865603570645226907451336123238322736724644885035590964250735439724144592737157740)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [261154690570570116933534215,252570844993723508733944868938359685644,1388501613280131897320932553352704697352723,421294367250794282669137838688920636194596345311697214410597614133,2535592584787088904004961878582,419648862546350497296186986994734285895796698450174913949160849980,83086567334034467470276515978724131391,1529994602086104729265390968916284338389578,33751167666805282563036248387109452,49017127980445708872144521994391019110596091805842719438881359,14719695173834183784169249530232242006584410791,3733781910583041524623104557738,231612340889211071657769647369776375435059389521481699024719700920505131745970,275160580959274943604685319674408878848,137392573279148135108542838493700581355850187948813,419648862668953123124522999932482638865948022627274234527425643285,231612340889211071657205602205943569885757984081308995332607371030389372371957,4053699314453070838,680645159032284983361312499260959136596983,82216648772911536799330888125423724338214654198777,20771713103860527412232169717482494,170161874004345984280327524872944108543]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 41757351814628399517988816188005675050678957577290345607636613278735033525262198400171991644626183358527379179503948364837444049054486992499001340315249398041168196665312342488291759743067813310124605222690759351269910074384450419093540041685330043847610021625029159986163730171812916862658042430240675784445294410846221392950845041860895233512453080478460388876512476118132558146667520199471287902171363449379069245286017925386321824776894053661941508192297573719195888082406161155256474647989397480189008755507476867846298053061209661895958024684150944802916147550041411549643970529938630106484148456409532094433639512594914929416430275237814708201912717926790031271444210898082292424880062027647301971707080091354693253264941281459667594931374455821171021699628596590906155840510040657348823853999996282151041703779054360528405156635654116346265031944570138467452389531182108130282933881047317553430542971434023610357213075613960738062627854660582449913595755086799209553385384754158845794086228971423578557948431747720304083997589167176717465083321828809404284525250018083130186932315033192878307320681389433831940141696968040192404956077620491054034976399486921031051176865705598473226830670344702725383974845628821741021088421276201438491746902261916234867546328172764078603516955673552860090571383670851882594035994278737143545053997207292292397443113833724962852678916927900412356846735843909617290985655926325071722997961108715687633071113882522594715849530617498304940121148052594587093424737711479135995154494511953950736051905120135876402338605908329621477591194269985421467249238508011381376483516728899183669407580568521473655581911551982713935805054160592727178875489209008422007423395989963856132433638313399554658210378627303447979845671989167650313351226900070095589816233786869948944846024581297184037193391613025124341658198047610279219215504078017822162209858086281605774372495888810057054389389493270739258286794877518963018862651971273327245909653640635965200555640856653898989468687208071661060366084330439787269632207892360232831709045334041024093079429695502161197669226943015881466665390545122835211798745605328846771741739589110493196178217200832473475884557904486722838759484442553115355105600568149280503481442371276683491944537855661321163246326030246356498827663977655890952822479457143452116815471507130890271312907031838629067475888076039691943389964286456163413592546572119887974686657114436141014910833961866004809762362060693497005295758974530831465731536801376231355571677216358041281048117256912092117462755210726656079548746658841746537345875614754204043450896751129481381296730012275975104823736093198508150631468748837264011729776819105968546829724278521210289466916064516623602732171084146165979252477814918150817604123819991361889973929385728693029076302331693646796448554963690766149280138653)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2525686645587860659281306338416,2525686645587860679074663122033,3693384937730360448,1393966071437825365387176421834016080839894,308311358410295443220350169,170161873994446093104884662605880509662,696981374102783336584288512231770889929952,35569538438201992594664,3333000207026242907,2535609513290770745133011092850,295011697790203145453454709,170161873934985070762307389257678898553,4100212171066924124447533024642,20771713134085296324112199046677904,4594197233455875492,20771713134087657903736380098135478,309522645683371894986720742,1524614555018073516660421154983380152698346,231612340889211071657205386694372961685788612765453001750681396135387338262013,170161873954802994823870372335948973567]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 108252011533814009320043413590194828924913496263349976631768406758079659852391500374358001577267778400457055255612520434077623010289563309685104412497581728558138524134559919713190199670142405591120481170941137025355843228828999612846923078000869554144171830763145735735026988667478918523107070332446668171733517751433636012309929367851512421708236620889826193728412087141547964760222667519295892617411705043038024264085025015930502264658145665611968718013909865492269360450850689933724088041903411149013175529251071717857460960079177173531895445719396343897559271508951720867454725946497143789611516013247183374306645527769404862623259825340069615336157996928818599390658461013121166030236965248413490444530659583409184841315785519149538186974712286466003335057298128293026091467601375301818660530623670552375079810895398430381534070601405199229750401708523977609079728813326907968980267401561294926643830671527287893437812098626846867620981171279671166030148004624360737740682971767005176331310864080208376038896845278529475122606482718437096795566794453966350475446547030332027148052082340506430840985388074575282919299109971375571396690471341308770493854653244068073096698103482406774619835236408525380171851616351462843366332102484640143393826713759772346350901825169914989435815317320922927113336517717438749609728849710789087810870234434083669937560485130012047517148619348576108564638096309781877085304010181088526321932090212737289338971560738482893339397975752646712695352116782732498199248776255638929798666399590682534089678658743122237350074916313232036735621419273406338952484207465423015993427283537574601429971040906884164660024963381242794049879560574420202775965683365250769051755777822345596527465622642615740160937574175005987090629614940293662081218518226640538054937703031419340940985269900122685964214517299637542013612023190230780329403522191498607124382219808652956186405362871195859037858866439664649676169100232932564818570864091664575268369089992172820378470216846933763765237277970331006248600281798307518206257054956236710507186335206001727764766024849207941083611428922261356861060794184104201960194623532483718104196655566805620646598301357260508505069491814280435741181644515201894395467360753748239902783175279305726164996739014779117756169102815906562967890388705701703645914383868907692045992131420558805167220735532395300957671496304742653868601980979972112855717167345199159660441274754416072852544678545255283555523034231139322305924579252180102219650832092686834171000030825864282727241883894545676290643727481491191482982575387248499939417445977444596333353524796256803542470040145025299964252148298788922077464622504699158935663709692035582174962269536572997239055875727441127917160532510947305201952738536578166422874380875281608237961778731643078476708816418501306417895688914764539539221797440289795505409927420333)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11419370059213399892184681947863272733923821066,295011108016880720856892944,2476175089826243235139169109533,295010370147117771401086550,2535609512847940792173610354265,250569863037253999955964889059222505067,3773381483992360453135567308456,231612340889211071657205590233322156871001278156722845720816874008989980313369,93547479530520688407931705631957871549893430003515,1361274370817997264504687130654354963318606,231612340889211073063864893165495388336097831987424290489625580456050390616036,170161873717110042143558576968635271145,170161873717110042143486514976281905139,3405132584229160948,295010370147117757172434937,9545415926345128358242815662636544350143432699,288967216986728905360721919]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 253785626141820171927086607777284422537503516008025233442816002184928486802313741644574609435649145651447462503321416061318736485213969298629307275195780390805573356518585141713916172263460212918290904077595835278705212144850972298045030421463514426232490897153299855882864025123317446896906122730201585400259530823490222774814082367649839029427504265450844523725575853978896511918992114796118184164658779860450446783338643142178451437089484554003350412612399092817473226187234885500198873850653499329192914403543448324147552362880325427461134370667062498063212987648411219584899084373277390792938073506498154315150903472513234500117384489108186311549412234087415298376686246165474027886591687380926552173317368120669681774033547221267763765667561163308194917592955341797720298872716416752255151690975112178375789649176649791858302754699364887381526845026212627065057472406112766128918145121373828885600289313024095429127783380801657008987410383127281689643740717275106628877827818496098750104357382777640445165118406820566407609554125307711875749939615940396866598987962043618196944721503778964442121571327439310347118783379011740488119467143010767885962501695130295657620146605628070625957129795216036431935635755329214862681405955033994362120351397554355796574707497644039602006549733217132317392135332347631968132974155901148720771974177411298384970135873372797028725578969428959207344911662322551911714473636817026285303523808359545870455535733730106065801712567449446442979307993746943977757979654706137914887507595534566988945497509321476450079933688251418396793602317825385046339025974555149621239696068071175664006339072109409574754748205162048295062168028908614165300333768258335125832027848042998168909366193143315305860590887596954568079991270334721285325081064411714116980039539011056213097676894933706081051692797346502492353311517263424247226465492253206865984019973456238873095376068690034690731279996844741088887164744397436973158807257420124408153646306439255471363023959204397096467996960452142700969152330300034923062290097210382213920417822542353252588987597582753325907971207428855081677721067847492702520266007766446996001820331129226411806484748761230337568366028913775719611902696551939864215226705188446476633312945475377566038970630049395539032750690499751651403324151809927298004475864482911599322172476781947276638371771278616232915361507618386079458657878685820259821306364564821985718252741637665618495787133832430710026625352030702211271890323951293308019322040110402254466032267067355886091774501834864732531613080926622325985694167463914760542833644972846282143437545981239420631520019588700589460049687796323273932073976455094409176990914681191409924336744615188990049140605450610840232925590411415073959661417350932330235887836306672082930649283574745646188262275682532)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3333061792829818942,37635699906023689308327,4090336455013078189851198179497,120899075936034172304509119,22717160465124173262914251029006556,309521760077484973330581729,3451292822257828175358215790848796889773799706475328540069611358800105,149556000185673378618320566381085608177,2525669720331399946787579742453,294999742732520198994544889,673538885071468251790473197211598111345277230868154619,295012141214655439283833084,295012731618552189046376701,21842746550680366237959,3621195402294610184,327668424526090,261151591571659518334748939,538787542878479,20690543876752105810274801710057745,3050424501049752422387882281235,299847991454552811915331860,265987294813891301225679125,85080734133488141592878647091749603607,34831632655246777534746,3405101791461591323,332092512815388,2525669720921750205012561250594,37192617700917553023268,272040188702045547884988709,10385792154261403776670171677903143,419648862546281640837859710284163548245220390135262488349246900521,295011698258590702987823402,1889930461542349889505201771225128622627624115183928827253789176863363533984123205,208709485307637860243042913879870851401,33208084960996975364440,1889944935995297201709731318728342457200498159313884459513757463473077554346609015,35569466310229545765240,20771713130459698934467073844201851,1889930460990169685881742831596685905251931919924000594787499943710057644152998343,1889930460990169735246879551232867169901007396644515744269575912717453544611269095,28162158455896463532662615466871456420346087313244315513965817822800595440,93179338507477693733739493084697039094679954541041,93547479465171850584591822789207160786547175770615,1137492581091446198672692399586526298497395559803800061,83567056166545561821853746235033182664073211060581300579355135]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 6422085027765870200976501854207549924561183413251598835625841772874579800045427706395536042736746698822486536516194934704544542423372810841544276636600085843606492448452577694436046676294064672234449459104342320565981699697769310589825037826927731710306819515113733235492927412593730556522498940590176625207704021586923280029968109578552965878329942016222061928039786358373522259114328438423034795562542726936279488154941887948138417599330784074659408147048720958259234682023001940420579016489061185360916231069786724521508767282278141937456655168552865038211195606081523465526132464328250045666980062865947062276410280263648677535081349101509386765947101307649487330156587308774480444804413852199583342996119748204588644166039839236351895943769879112281086745709907238344038946064636887755617823104015487154397741872121732516415284605384370006076145896171082595938510422787359243396560538514963674752495566208473103665485892338412918764795360483863600641987970145572354521994937834841113630816216456965950807985315083653001360797262402690388233606950732531623522065043699795671560308020393968076052238067641124615337232182262985253934786424237684083041061980290052804745134820104593548354665036887415508652336288296009518866516330639032061133846793895159014879855354030756259068799179342584238434815458671336549851797882565598263275053514583708851547337504196083415803525081402624572413147951453038731845688331255795047072487861003778874165576232141953092024054604716539943131684070576402624183311711789218457967144616294205577982636212372697318040563781622635883002586607260185029967884876033304731189148433341585599601167945972029390005718934048267720133266319210645207363280267561898534113755923495941036355734983792512882490885062782727333566456627507431194417248519399123197337466722589021812809449450978593832082988317531543103497026399481426122949958167794343888585843297799859466882170509696129488809233688318254016802311900967121862935413653835364129850604119563114195544934205491915381739778687873481079087503198536703188520468615989833695316705923930033993763331351966659821823491578007056552696396773661551674223664370698606721156393168730661923101441977203235608135220581218822508703323508402275834026118075119273206984769207666330342808257745903477991109449418209298616844060775076948080038238751059394640599741748398416324789411969508828546896717280410911513867850268835579951345656052853091798653581297719993338937472663125020777853461171009646221240782368408659921055664361467374807405784943164151523771325987137598769592364341654861689016219309852685172851491485166255680674323714606361109027604534235388889992884383768944213165337233184998069880046175703738477120447097469582211513767282311389819499652665345135124661925406659640089131613019280914582920201525221274205807471079417896464852222781818692025794043770210980449325579868776105619632340144543290735032728767506969867992427220721944117360)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3437763481979654147188261930567970269219316353900515856819813133732692,3119749143249679667988829719381,1388480343036021127503721462058792428129115,253323357365080137438922435228275665390014526910066305520557073226673758292854,464029343239031,464016995142520,36011575443127452584827,295006827147071980487461757,3909313615108524928,3909335605877951363,3909313611885726598,295010368921859365391846281,3909388382436477836,3909388382434511759,3909388385120897938,481642735684499,3909335605878344598,4017487970317323160,4017421996933467035,2720464469087767454,543190959213472,3909313615106952098,3909335605876378533,4017688096197528486,3549128999011896232,3693384937729837993,3549129003306863531,30108635455094245346221,3549129003307256751,3693384928871467953,327677014592435,48599925352684612813221320449504857250810387057590,538792912636856,538787543927738,464029343173563,538793987558332,4197618765568035775,2416732202847744535641564793794,4197618765567118277,3332927621004282822,3333035391398333384,3909388381899213769,3909388382436084683,3909388378676415437,32469800785501563276238,295010370038993982719675343,295010370147111172987046864,261158675986180504375544785,309521317409705596817263570,538793986902996,3549056431244463063,4269685152475925466,538792913161180,4269929250501577694,4269685155698985953,4197601170159848420,19797929617176841428231210399321063,4197618762345892842,253900693057180352771148779,3404994012745976814,3404994012746501105,551988125060083,309521021829217316309453814,309521021829358071515532279,393660598143992,2792522055609633786,2792522055609699325,3404848873453014015]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 4576094477058992653522795629326897287154247233783824067311269218063512315939509163577733143500587785352220483707739448159891742107212443467279017866700346768874650755557962453857160259553977515032949864774417609589553818349851381751538633437711632103517091614139090588432817781071601099531964107015179544683508091484672486522058660587503864672794650325075146363631890233246810716021932654472020299310926526643182448105970606387735191919970179062076758962384381062928733042961403540796418845812851466054112294316060482390445792038470120854333952104186734847485066413090199113031272871310216596535164366203912539775754813119782824340632453659444956919364964992842148928408436813142234774538641220793389730658519154586893270139470883695992053320186633086196398755542924181583584605008664433340831544619432961634330754558719005392668499141158603865466050886295866355749239312666645893001697813703745125586722650762154477044153907576705642931787062069055162749004719390904032844806468384549308010905522933361907006711445150415228436053471197627680272992702311995456612757644685707918138531960643089873679885927921646948105412399536776798517751555971984808687113675325607316863885277455751030861988348543526230322209186791427451217849640083140006468196381786876805790689174570170459557781615087949903088375667998247722130243874275765887727209552107622466513895363755013396740296106595120789451042527779712905982342434681779750894380235113087031556546314948948221307690568189438578967199835127540252358091426314170068287402756055137060920688951417634850255092450465571883953512282544874784033184444466411659008487605418541604241094611302901940237135979792545317381908691065412456687366582068226666397685037320309654254398998099321208529268679362806836564410665488815572711742135419852333789942886681754360952566085364566357514404026868225352349838533268031521970834551140530612973267544125089975714068944336322154875673274885307040753250015444853902414446058528652863092887812997260898543762545475799697605907770161914688864270072058044026373412122537918267887803080951380076935726779862329305912336174042544984712744938257009997901944661590207288831205983769367132491825942017338425097086398628681489650057027797144127689070574162569648048431709945366495223353627328904678735648624252887950343405665597395898472870007057575612276057321977553489905548099547910123139459311475100393093735686643844091666574123902365185701373568814788023492327712683322453883729320531403147266398475764933426004672223741895921688135041944382227131269001891699765901297626763589716305448001157837634946538196350756008551768535623721372700663310400946117736632524521646702965031242450585003458225854668672807190008818315617176982526169033670455821768374820510592469413891935782946495674709325148496569187332054877824204369743249908807005300927824581722438227162912985490206831881477989878394388763700023689848698012187078436203107922603795097822093548985462745640343714364254477053435253044639568364)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3404848875600497666,3404994012746763268,26861179837974454258695,26861179837989486644235,340889142709260,3296967015183109134,2720464469087964176,2720363298985626643,280499716879306876570192919,297428516934245598341319704,2900529274313133083,2900384138241264670,2900529274313002017,4017487970315488292,2792522048093441063,4017551756753849384,2720464454055382059,3296967015181274157,2792359320372530224,3441027207811517489,4629977527156755508,4629977527157017654,4629977526083013689,4629977526082489404,4629977527156231231,4629977523935005761,4017487967631133763,543192569826372,543192570940485,551988661931079,543220756859976,222465965343991384744152137,261155133346521670568660042,261155133526670053709990987,295005647204031185825713228,27747218096864454397005,295005056800169633320160334,37783111678449780804687,309521317409705588227329104,20771604159083880686265386021047379,309517479982482315373726804,309521907705524752689810517,309521907705524744099875926,309517775202462693835426903,309517775202445088764480600,309517775130387494726552665,37783219778036588039258,309521907741557939702287451,20771663611648759644268030440983645,309521907741557948292222046,3404994008987880545,4269898481625091170,3981597723841154147,4630186451814730852,3404994011135364198,3404994011135888488,228505427822304283288063085,3404835679313480816,3404848875601022066,3441165776610741363,3441165772315774068,265987294922175630145375349,265991427100947726281362550,265991427100947728428846199,251482546378114711788473464,268409573888073368427515001,262354761052225871796817022,34831632582670418070655,19797929663126354065530604550769793,267204780931709796950396036,552017923558533,552013628591238,552013628656775,552017923624072,285334240503034159461452937,4269929250501971082,4269929250499742860,4269929247280352398,516831403199631,4305958048057805969,295012584026615990945008786,4269658764196859029,4630221644776754326,4269863279804304536,4269685155697151130,4269845698623720603,4269863276582685853,4269863276580850847,4269911669321387168,4269924866682539169,4269788517574790306,4269775323435256995,4305962459794525348,3188794838594636967,2540322667446684840,3765255598414253227,3765220414042164397,1584734938414475596268090969264,2900529273775869106,2900529274312740021,3765255604856704184,2139341748600321390945778551996,3693261764239576254,2900384138241002689,24794892297952102763715,24794892297952102501573,24795396701105000205511,223678138114639618760297674,223678138114762767283834061,223678138114762767284751568,280502669871779273676967121,309520136601859309996362962,251482546053851139497544915,20284846138062690803795623184714964,280502669871783671723478229,2540322671742045398,3693261792426216663,3693261768534936793,20810305314711457549533,30107626648766975495391,3981522957050465504,2540126954376940771,30107626648766975102181,26861179736819384503528,27303361114260523240684,280502669871783687829605613,268413411711666180753935598,297427631382417280946883823,297428516934219210062253296,297428516826132819005361393,481642737192178,3981663682461060340,3981663689977646326,3981663682459225336,3981663689977253114,3981663679237999868,3981663689975418110,3945494130235165952,3945494157615648002,3945494157615582468,481642735619333,3945494137751358727,3945494157616565513,4017692487531318539,4017692479478254861,4017692487533153551,4017692476793900305,2535564777426914143719394921746,268409573888082166668021011,302259497161586142177217812,227304030166014491901709589,4143764709392567574,4143764709393026327,214005550966101865803599130,3134881389465750812,230931693140413786476236063,230931693140550127529610530,4215751927169666339,3711403721937440037,269622632606906276981493032,269622632606972250363514155,269622632606972247679159598,309520136673969689182358831,309520136673916904034290992,302267762383909433500454193,3711348761386601778,2576369085911158067,3152834207538498869,3729294959841922358,1709724839472539217797954163137189877009720,2416686261009979831313793174842,2416695927988831702742238645563,267204780931709796948561214,228505427822304281140055363,228496573277049315358854472,194651372802356177241951565,2416732202846951884514156236111,262351219097215336421576020,538793986379093,3981454772028722519,3981632903649840473,4629973128036502876,3981454775249947997,3981454775251783008,538793985330529,262354761052225875019615590,32174922995128408395113,262354760872077488655486318,538792911588720,538783247912305,327677015379315,327677014461813,327661982076279,340888605838712,464033908149625,3981632903651675515,3981393199377567101,3981632892912422271,3981659301863247232,3981632903652068738,3981632896133647748,4017696910007618949,3981632896135482759,3981659311526530440,3981659315284626825,3909309213839216012,32025871844267962453389,3909584115639274894,3909335605341080977,3909388385120832916,3909388385120439703,3909388381897641370,464035518762395,233961733657485314798940380381366472093,3981659314748149150,4629964329795472801,4629973125888495012,4629973128035978661,3909335605339508135,3909335602118282665,3909388385118866860,4630177648204598701,3765255604858539440,4017688098882211249,3765460118317059507,32173914188804359441846,26861684241140236864953,4197792511221321146,4197726519855435196,4197862859297279422,4197862857149402560,4197862859296886210,4197726517707558340,4197854075283459525,4197832090420268486,4630212836872179143,4197726519854124489,4630212839019924938,4269924875272474059,4197788104585792972,4305953663701503437,543207871761870,543207871958479,543220755549648,194651372802360576362466773,194651372802360576362204634,310712679785004508343487967,28188912916191249419749,3909531332636331494,4630177654647836135,3909531339078782440,3332995813542219241,3333017807532871146,3333035391397416428,3333066177723911662,3405128181887946223,3909531336394427888,265991427100934532141829617,265991426992848141084937714,285334240394947768404561395,3333017803774774772,2900529273776131573,2900379739120750072,2900529272702127611,2900384137167261182,232137519618984994136968703]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 5475605229428916422760914248743381544500509776572994401587700331113313566047740294657611058373663438741167994490651129899023787473094014369948241094184758679517897658743837318065949069209959184548837065678380658702635051674931548897875003559682344379850057505407031750912001721132178598311123467331761930625122833641723263403520302357690620296410294261101889456768891410164298101943346680989322880942007901153262907798438897974004140084005071806466424403552561482653908975777009191014860799249427601558913229965004582308366967415828101934944106416163265663241559931826055684776308107519441588993265167375409603545376797497137049693390000147894939191325681931007493867079963011608645104504911520306652962872250028457217145613471220019588236338401524929658951576624641392983765082526592224381571562396307608193809396666854366046971083742843933731484324005728636884899656052966565206852134850883170369723156963011685165143439524200583924958444883513177135086652542560870566749701292503569962662966571960466158254771732095733734372757243712698331025521017610470809281650154454782867760752880030118856990129377935898859348557746169263709458442505885386463600978953057561081885641064398864113591710438899688679152226452032399739294133835587186202098069453797373946097680181516870239637427125789818238899390159711800767459957012198803408329650759084114830427380182534299465262869398184618984937878759387699881665427089392601100544294872775959315120911843108335440647058380149680155176897967441545012693876738946511782344662713230476577023133939519462132166951984457639511544636964091664786605704197214281377275980416047074522470381400170224335088656493776568963057845267446128883500374194902913438624760162174592855258641350648608435493975577915662706946389683017934403943010113181757610527145119550633724017911311465598104457566627218645244863716637049908708623898744713772668661215345727573494431264894824469379300341475520387543313874057044376292665469277079001098784198015263373704779090642223011191553832622865370193362199177506619912707317058452472543874571198915903940297947464584545035822800326757253362017866732551381363180088928486614467476914932645311743094885928930487956520828337300346226705380665193751622704101991711100712211329882299563891651455921119925482092530769032383223523910668853427077660640121496820732994114116337025514040922475547970721965704874395543508815687112090150616098298987891326351498801291541766404813956944625851540380035302187341535217650249096846230719178235738667103969566498350612797376838562988065076436435626576351692662225239824614856603097577718735184692471610362620035008589795153180326720644686167725157549258873239161667903652844800406493153424948170408356804434661644187726925627245443611064320901406990900996273609246976034061019151426234094085252102050951358336355469922397316462442142876378657161213737219306524526961830712735625453668792907217775568023142724865795689831749171837349256525154146518974463175306953741105915519888920595168539201908213916621756929938608038470182619228578254040523231622582711714000859365497678790787020711761982151095690062758379003283379641694358166743229546162088432108875004739283771881731640949292311658489087383839667282384457288984714048525079143767943839389313324311075988998740181081917638575061993332299472212881044577922831176722700619525276172957003536676245920098523783693139421411475252004563498439560061460749824414028857788768179506018918121769367060086068195218313935366283615016389642249441315866997444230829787370480352628348358148410820136689370200011796958742337470667058927565102412087868159698099867357443334274275398190201365113460135694937416026975792723480779233123618165285774260833819227153864750475208148456597758528628809095682240619140123948911896951812435264643226487022098137705961288865982355506500964921383422)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [194651372802360575288462851,4017564950893383172,3441104198589959685,3909478559836294662,3296967015181078024,2468265085220179465,2468130931916426764,3333066177722994190,3909456565845642767,3693384924576108049,393660597947922,402469310058003,402469307436564,402469307633173,309520136673969680592424470,287759176700890805498826263,309519841453954130643537432,4089701713528901145,508035310177818,3765460118314438172,302267467199971058545217053,37783183744840985628190,3188911412866338335,2972668238117621280,3044796200899726881,2972668251002785315,3044796213784890917,2972595670350188071,4215745300034670121,2337513710559445538330243386923,4215751927169207852,3333066159469383214,3333035373143805487,3044734633616625201,3188920201173814835,3188920201174732341,3188920182920203831,3765464516362784313,3765464516363570747,3765464516360949309,4269872090124406334,4305953672291438143,4305962468384460352,4017666091199188546,4017666091201023556,4017630921591049797,4017648513778929222,4017666099254087240,4017666099254414922,4017666088514833996,4017666099252252238,4017630922664791631,4522139652303310416,4450082058265382481,3585298547746295378,3188933395314265684,3188933395313348182,3441152570391613016,3441152570390695514,3441152552137084508,3729418120178454110,35274102256442300452447,4305931677227503200,3441126189897174625,3441134978205568611,3441134959951040101,4233768524702371430,4305949251964784232,4305958061211143785,4305826106662473322,3729365358919306859,4305896475406650989,2139414284150363155545570823791,2079920626715704056644019048049,2079920626715704008259601813106,2436561007091750084027724615286,33945288105411482242680,309521021829217316309978747,227302258882196275537268350,279293744088092273029697152,2476175084216973736292715482754,253896560878381844193496709,253896560878381844193562248,295012731402221048802201227,309521022027578026697707149,297429992673582371053260432,143569605772624238988365413941470875284,166828499292906827820227497280958910101,2139339328387931393361793928858,24352170440183073263260,2060181287704068120257170525854,261158970233207414619786913,2139414284445529079530338078370,19797810703602904683453160223723172,227305210361248067991785127,261149820359863701973782187,261156904197888751336836782,2535596211121753634608466644657,538787543928498,295009779653006064391704244,78926708878853448152851172768070107417067492101815,90257583720652679400652267683348649555886763331258,6277724370165843471061116714369653680199899152738939457237,2139310312545325496947902664408,32470161141624292921050,295010370038774063212285661,261158969818808070590877406,1393942805972002060325963785051956774325990,28041321078955369516778,162183503628755323419111549355014147824,287757109908769475543453427,2535603468218824695829374127860,4610297368436098816438074305198659919035186990594776452859,295010368723722972020100862,32468071220708540960514,170161468177813165923924059079623659270,288967954964510066754932487,1393954106114065040293544507804626042179339,2367204931050850553443844574988,35273904049691459276557,295010370146974803480039183,3723985993964836054261940637457,2139382852079269301783479734037,8519587092394474101463377368810169852863926041,2476109802223452991498623012636,309517774391616823043772191,2079954477524385385892320923426,2535603467922793871796862078755,34536322565486465273637,34536232504485276045095,297429992673586770173775658,4269685155698986796,261147459050506075830669102,3050356800613450082207563697968,1524572014448781902403053922931165847310129,4522067079435603762,34684058707055683260214,2535552680641041085551484882746,2179035627816958242905461051198,309520136169463166354870079,227316080436573298571631918611824430913,265991427100947724402315074,19960030464274294592935722260123464,2535567196014765604528758214476,4449939106989625165,265990098719082874792464210,16771358268306999891059846030299222730137816916,309521021757291681923485525,2535603467923100116571523141464,35124870803259837337436,163513948826649093879038051512514006879,309521907543375366842175328,309517479982480116350472033,35273453658931121901411,309516888839801699788672870,421292557091270019856131125634931804526651044406573052778582003561,646562482809313896656202408595595536692116874603351916,281707020430324315832635247,32617572777710674956146,261155133094205713235595125,43390417041273064459014900250075251070662804376607761338093432,355454296402108944049097507501043785248863452540634593925861363690,77099207280637219718193174687472376134101071646699,332092513112044,340888606003181,661562240603796441632314197667851838949224422409293812,195412955644525884199087731663486746274991900378850675114473689961342123266041,1203321534052393691629639895145936031731711]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 801304266095056527883981599724871426876462881134498988373549030560470567867174537857355582173570640098833331191305568032867555118130293735538444967307870471553795127178535103500413956267243125435320747708095730986839036258787701460648409727486893527403254468612273483793639057021274475096624525762356177645998939996592724611941028551516332077975163264599950505950651485987955867370858835946375596455730835736053640323876298677365594746606835002030596054037103047140663402355296391082143223244695732383447758239425425961253034740760409121137992584918612942346363211722314100791136681629126359398344054341902582393578272110256297570782953046153856949976022707112951420295014614920008053908849971268405399070845883850485265784547268867285986511852630247174529641954232107500935578553284352044817238841436829847937514923391280257360198811808683994910676507821289429527487949493788931876444946511289829027378017347209918350107101044505984313198422309709677470003841423828280327260237783253845066520549612809031493800459998377748909524773756249145942623276903481979010222718471478021766079375997803516885267122201029262231516136861902061885923258475625332702649302752680772039008984864000236382636091471560968062847471010631263330955200091342437355578270362176768671037294008747797007845450947723585029789181491484709667638836273576370554550862962740102675775028203475407485439501706115143817990130808479200676247040607565869957391896437319682401075676998815949319688197627758953326523451146972527813604115076431010449565322490315300887255393545084274487234804106610303482186888514125420556151332104244508191491957112754947393625144007686390259326273580240741174123575269264140519990883826897883556986248465320037909950280801197730495561612872042233733848597035389919251567041025627246234641239427333673342978393113315298431934101230383369569677109656164159144373652783628427066490113804578489069261829044419027835607237048573384181448509020780605166224801200789820627188982153958088452062728905554267076676307098121118626204727001197079115911203753502439899599445668787913019265220246117857392785858380242666830836775692766497843154348976253022368328510344715261062745526526568716914766366589997143476896458285764673872601240039986576523081030283489900495660367302758904210137005360624068477956046005730112603068132244658187814148145125904614402554681523253165534787928910941450562412913695934233010760814418219041345582455821900703899833454419406442036772980639440790988658776061612613750179158361855697943880013837505115114144475432759787164849191204331667601834060949479360543598839927284119420754111980091806581879214945178988655459779445050387253946539856918993518342373132001221605115057879047174877023663968941671243382600292942306883173062753769116435102600767611249600714470587739883352788996336555006976091772446468229173353924888598521782220330698239237135490353472752716429385206229190425103278335255509057396582655038132032245797754466593480469398994429071805394396282358110877662496651842455869478428396928579872429358849332171515524641191004956361547777859051575254974366005902063918356396354979989474883965102981605052268285351332477159254132928360477496742004001620444151510420597433393704848511601182246051917574308312938978381828254775787514042883324338380315961500049870604152897095600550688262164198719675198826626894915556639467221830831221427908905484710727315995238288)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [10385831768338971542009828029911057,3723878399419406515654096605236,24407338781228873671405863412918449331429719198871308026126372627984830535,3367337155829680722555200917577,36454964027177931067478,15542981678607078416725902154422618813593123794595295394981723046073283012614341153057,30254461931863394767140,3783433712218764044866278084901,28558900489821163078004112812986662,4090301387899555467252321833256,28558900489821163078004112812986665,309517479045548845933941035,3723878398829110705291095986476,3783299521305050677263940309293,2793932858240028345604613745954177331415759508528730789094435619391210151779651889,309521022117588448206278962,253307564484224780812388314333525732356281670376517842716977897689218608943413,20771663611646397596335467165929782,215211524946524076824809784,140244263905665686298733594293140705662,217232315640460635864892539064522234413853766140549223254411760075,255079724001442266201484199436411852959142156556766957581638717909,2265004514635143648297930482963120938242525,65654438808107831277668863960172165972350456239225159577783413933170222761974813728068095]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 79030515297987172828810710832783511030294071716679819505564508112903618479184451955844455034489800342481777865722272169281655425085596550969195471670261877779146904942712797675991277405120484877318540914603049413347453207639060056162958035239528116899666061092201363353106424893288335863535627925491921103764129696038045687441715408469007709006940105634141986627870017462054036285517629096880984206093467835585431715461803425379081968043215589664481506624730797566584452369005313634175307187489350632148905318761075821340587125422849076412750244593702959892225902842067091269461258479515103447703427666472035678608543299158875982560463937269460596216771383766351724021123168453352564713065500013556315653933401586696763228684065102804484344308418817316654145411384288868590839707993574788397508924557892621031027909657259162300391529306449144570468481416753200994497496733261367448713633645310783708845674755565894289319664589844707691141712851676465399462598449688972275584520621879762238632038203889446091744867045133647702152886651389239847901725943293523164350538062452702066449030420180057081018725901721443428115136973103479959414683145894679447049367833282480739512754863619229736337160940760566069655571809824282928860298005744126355429521738541379295139032460694929921345055460924696423837844032244924652711466800925711353340527768430616705807024514986723607669687843593951144048050255378327085312112322524887301053429104143485964588074828221967267112398942559091676546176663994304425478838911526364230201916132476683705493666936146432145190076399864398170514985824265014074295026296551158447754935219775710690730177139858909366440882644687814713180224728390185292297409078414698799139141606499314812115081552514827321295359342926525353616224211101401343641470266249569129381775852650243419901522475488508659449947395475609217207347097121176294572110493920321976391223157197791511224763001330691712610543413616793099951972203995956290155555583160069249524365837830034366871883624903251488492102046871566859754619746802214948222069564181823824420239797822403069693644347484646138507737915056315708594761858677344410468960066700806042441097617319648236399677493391386344942830629152090364286994376124932342227961054837132999923102127994437619608089102385951322274929683433141308458272561027464047346632807740339853760716530793476419056268227399773642366244818257744643226397672009232728414975545261479743869756173633601724743280954562441178324741677283760621823486330321149530734973213859864637505231055081474532250927848050670303698720801439492288166980573003788159405773363943207460567595357211978360028511880695395498091262154719921911084939058623000716312708212814055715907641305827190678120835374484054648720831913689925967562829499108624265111608516965416387026876713881224557205658877319234193197177224961014336401776202996327047153822062136464145516906429215020560855337670432)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [696981374183962498648047078115521352323644,178940502614072778361295469,122302606976210525231227183333777134230,215211524946524076824613528,62868275123024976572207772,3763492480381300654490599150237,227304324917462142935257759,4305947072536498848,23192240448983223952952221629822459090911738765581455570737616512544152978576181187235,20771663611646398244932978344481481,19797493790952847463940204717822770,85080896402660028639841881043818795874,20771663611648758941677901268865891,113022587748,297427631382437072156185446,2079918205322091903617055216488,1214212565989171578701367990889923564491640,22499584807069003193023619502784905490499619063011448512205704,143571390723706983691033610798794298262,199935973769816866100916766211205135755284189727061485679669173177617536668641,309521907561303985727099874,227296650639625908884231142,20365975771641299059039754670265331,170160980676984584779034500592588051447,2535598632218290407782499505145,295012731618618142563161082,127329988153280181652634176347051366710300509289028683355152187702235218597503897359373309,16877015012392039891871966809314303]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2796706154956405389154142304599010788166066303976347003898298765773474835468675746114305530878281532206962253498118278200927586642140677485344006849824002901172706349710499530645604968779674050030425176346179280989368322204759837763215051429711255637552911434295173656119916244410008587020095027482525496530393357119260887224241816586542379169312774528561389044558049386123014360504507078156415309811231774842740234293813993513182246992980581087324600238603996792476576148744671359836988990024385854269738428817656145537374941384584562873685670376363953646752897529547921714719978868703082827284014462695092517656265407039633550515151361291175002715708055188969333505437905551961203760803838461789188716043698336089222598591637558380527491512947818496859046847384396642260620756612744125429854256287516438321865418668817638314001264834474901429293189913170082682403334504236376209778419512090227746373885569927965241344261964615384473600789136144530387413602038481232494236031177423105045614357998014884371489554158808120229678207061891522170025423381889599302805837741148009626530938106565588513940299133018628225249627494675868347379168891694710811484581694128751512290560109149328785900038932398409121867600336074915683510918186644916305715455042452527515165551194583451366974985995467342816963182254553094755087331209084923809119372929664270719887868067304280117497073406705465006243527091062058347671992314285933494833492565045512549003881401860211411051027338563721111986361095324143215965901032090439022104764107036107921811239886687449185719520977600912867480638041132589958377307261965769961081581588176556556853825140401907096305366511968105440370554965502864443632817567211241911299603779055311951746131010568887409279211213314336860572116629595907567170849206624501518980785494045291869728583471873383983515577390075178108614275554797662277806602217990963857172036182229716363000038217235399057075361555620782704597948017662168669730720843625534286838801855444973408430164893450542509302662280474223409135990360653030074558284663929572324669781431013286557990232084674471479961295350409149176266627516592606374944127840377022001227511077221541248672785308336007948201682367025876304639178437270117754048038734199165718232657120081539492196033708780240136843585138744275150209388806196682660895076821985251421299144467289009049048534420122737091154947087525497943493063601305765719763369920674243824549549643963291851292854072117930981456639184611800527092336494901026947763913321111091005319014228313501763017026692051315930796109941879114556485697185677329263147499084739625519555973289352901204965996905843258910452678091937642626006489166032762372278371671864797823120797322931152165516551090282846144136533529898988196394205285951342098357424040988021976377068139446195120490737904627097459321686208639975176929763471937538578478140529145657800937358224836031518677553537818980706316019245733851958)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309521906696472113339323483,6277850114117960733676976444286584720769455871323066618975,302263924560206647998698593,2416724941175538743136236754038,204065064692636618230409202253955629252691208485947678782541681787,263307447483625409515562017151270925590300996638157193550630573189,1465880602580131108274844882056,101555229588330609163981961,1685195795247935755956533771660251761624400797931271709083689963574437,506845536587908310839338866718551956894842219551380531748966847660,335269941387546921162805383650097995459030485574440162,199128551020673000103944294706283577737743000889046939192495854918,207357681039667206011596179946885655450471573893903269281244009799,295009779274655323624330603,309516889110017677432477036,222460947289092198444586350,1725620903296380456132846304284982042663988043726489894059117809915355,696982703574168036743981461126198185711068,212295199244103834563557756691754531629419601458647814610421700064,696981371668389068341547113952125843428837,3783299521305122719464814532070,926445281351467156091145935777548003891706737174798459653993634572691802046223871]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 66528556699281736074551767621220654218830487140395118717955688514953707146824726466903223300766271688807200139295216412922663813134133034266809929065132410872921328409330514351267289060807868057022227897412180608193175866345510936130560248739863570613144751735721513839177885219264381502089951381809083644372883938271800962491131798560768121047060802369824180131099475666812914485612328344597258303867845347249693018379878807740126642373673487692912100692633766272114732275521689687961904162571846821610181557168761268841403036973362084615945978943378365761720667237361751767857161909124808023539388409385729623349558060237468589736115705171125461976003518303398310663197954650791518197057486050488601730583010431887618104911006249785690062901833348994360791638892092783259499838036592995982306467858756187054528244151736208241204694179970763048320676534901146764453267953937749801575931818605455086201213393353476961202368541540445322428257208735542306196031329392027243578325307493402375074167759656381238418172327958086736368596821182960603361004028662032850803782797351512354103891709353911767832465173183325839412266902302918811189386821112286166926767510659229596448002260640929087521430011755092982904782939874567964475787084642247742130149951399260847879954032784043298437040487439411589490064782968814707922074190264065101808151192048588528678638278657151961175436614111378703500486433409595947638860621919695916609084248343647606739100158025169470983879426797674218838472372268096766886837638021195941879372190743594474090097882397988033507981727096373255233344968498025419719055929844627197397949673025333125699268583189730101279745867457945645168749911821811127407908145898480032187314422866284016713589182515623412983199615780755045357471721686365956257079098840988506285380694987370193550924133489033570160245963430929006563867870794121066879888748707947353461649006645178966788358210143607307796163504923152601671680220227155090165926278307410802656471309844780419055038098345084369616366822562447670261082463258299430900668119660422381591246388234142264661953130701450020820421645207139912190629090828268327933769684626722022425699035024994777663942037250454357021948885037909008313523101261751252590001179403894199232918985729112254575866108972549240927361388647813250812886524039070745058015452311481729481082445586043845438321648637286215605525287964416983691668850223728081580797376291477990884773166611897381402893959770254602211500816848031636783092006542684032909493610263945305771768806175364858105742028215680001748508507140932106247696872911402125673809983808787239402190579051904772106681975119589303837570388241238299708527032143545546185992868699636465974700823495964740898423550811188743644018626568965808097411924699400359521247108675573656157136011258067255906962141502240845887784422410324952067144563392439262709059371508891202444)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [28558900489821163060016102583031315,27155877354625513444887,696981373615767788967665741560503438693912,233955243335930953367348563517127808540,22499584807069003193023616844166634831961147383775727314163269,14136461699210370953269738905969298649686956748654237977658047839443768908,33913100087572523981766689873876558,85080733846266708632088552369308718679,22068054018656829022738511508690520,27747218061667197408858,309521317247553995839919708,1393963412008169172878099115097922611336800,2535596206102581891103826204264,20771663597138697861373962836727406,34536322565486463112816,103975590020780489202357877,2535598632220308038011507201656,3387157494051966757516339893881,265987294922151439010518651,295012731618341065364526716,2476148492572930182280358286973,2535567196015630330859840886398,24989077542822864854470064651556480,3549146580727158403,4129915477421837873158001612421,866419994678918,79291638120817755065834043360287882895715547534991,284130922385447976535479954,34388009956583444469396,10142403245063541571758180453602966,2535598628086219735279078102682,265995560072326957819909787,28558900489821162807697973338232476,2911884887135191076137484585749963005285316164410922874186497746589360,17526081796417994928203347501471411,5709671412660775642841675329738924394325792436,253901430926938898808395446,23964885522705764887638856791652933088854902420722893413944060597989103291,1257898213499503969488221263549,2535569614457565370476894115518,362212724250218872731434212020020608641095198034187971,359219568896959735714012341004912564763603289193928388,281710119789571284071143109,3367337155829680722554127013574,2535598632220019807639113586375,295012731672595384574826184,34388009956585592346314,30992789678530975202189394372974284,2367161403964789185943174797005,253900692949054346811397840,696981374021416008849682349984063517513426,28558900489821163078034899139024595,1822441188097977417226865104596,3921945176271007095977030375126,2416724952245134518003498768087,19797771170528532677318195191371481,19797771156016109621097509833823963,17525824338735171113240961443452651,17526081856871222749514195301324524,696981374021416008845697781199944704382704,11151712112845340789462122867077162191831750387,19797771156017880778713777266513652,85080409327713050205361769213288437493,261155132445660990427256568,295005647204031174551426809,261158970233154638063097595,3486291835015143842081210914556,1137492579976027754698009832174031612296468997478995712,309521021180690184077530882,2139382853850444818098602661637,84416119897896688413538573676711008009,2535598632220019807642335729418,2139382852079053137811956061966,3763491271455481050865130690319,3549230175824271120,696982703006072400959157512361247574578962,4103816282623949518489261861678327824063551252,26947248841655000087922401547243012416820540082073918112876337636812674859,19481311094466365249325,27747505077725803496247982564267822,36454045292853947488048,19797969265108021131307258585831220,20771534832029731627527569276622646,170161468306633891232992272972762732343,309521021829408666232444728,2416697142818636353835506489145,20771534851374907582130056791611200,11419310148911515955226479741719239709822768966,170160413363811540364402269794306053959,309521022099644417903318857,17525824338742845138919611322619723,25475964284228668315065503156459340,646566867849465552201174915108612580059612151710046030,309521022099644417903712080,170160981271278016495393566037111691094,2060182498991701489093278455639,3496039392091609289092491401050,33503214829785167583067,162184964378315538614845519551117317980,34536322565478410049373,9679204061322215352506456779446945222878877550,5709649618637826517262840260381927740719912869,2416721324433108794108999129004,454574999820965605759801262,5321186730610616329632443462384731979501878483147308193775,14442541524448822082642351305316338,213351479155282400882130539420792575994,5321198706520943268046517170824630983798530735081857538046,2535603467923658562910820128767]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 885686479021444310297531880286697500979609835828230790931793156025200706933306160378300772576448404365483887007849282119511884406332216942362071887421335488927904343752765979490443795534501731257374071412609988763473685754744823118375201975621992690528148592899982086745080724740229672554932246559227179800399792705462065358221462176464777984332920024897922357249241721791761498463331036769874938869326915572411922661791429420544159618520132420338490754663302161873022727136575940042691504385117210187039271737396201266332672571146202671383757721801950858602784663544413274859879831865963389233164879305360659438003360195200087236664215449490251033212678252675697298635545918108665349910375194140517143957023280145064117941930059660157880785913813059571402878692694722965638897546338931917616231663155790438155240746732790340942343272059711250520370871897815705097012892436173382737349448017265889130917290470498965464728874874212966941146045591656317015768558754980198487478234703542412059757310741927058568976208770650339590076335653710664398193735436046972690253870205024085490766089059322938221055171854980834189490923067183507953209143705073692289472111558645366174945846501114102180732073563757678846609044354220484171874151096971953858276545402556216839414280603902662122499075039230013720721118825635531098643294460014535531570047190773682552907893010454468678630800224095541313249872425692308709178981950466416688292452026681150757321333383043656074704544925645416930341227779457412030987475695966287844316330330426429297986066014083746768990952047455557748798236200583768257820633988142565836672890342697181766120951547923706425773615157487546888929898459604009999750397471208843255476937339447862573385351859750526980855885861862412800329744184480683391577301941189702555921807749360604527458857455858965242914773119173456025071179177680258621057686185605714771858826195720929974893563761273965987772666975681365644640427371533488329987797825636991336069656793342871894650718694216120946691766727230650441788822955016807560478039274660509192160756777261888397699250253784655309754746156506161012648920167487392943748684231282013967119589847149994573259442748479339573353909716967941962304580488718250669319682831838074748637310933856248954498951974942126150583278642733209218228221807781823392342586366846354456288243837621214666880297123479954891506500829864474309908851547404646376080149844187996219132790430272283396203502264801495246699564072274043893083535229331756025025251149074129313488752337642569722033567209582083561860086398091175616262884869168295163993657703052149680587242540607194744103009804278432687987386804527829452518073340097181730690471768691629630422835949868139172862543111890116684451127489287246334327812725647065643209773435496415507830250031879058619651254903325231828130139579846021602614771981885571340771930355858509414189890862206392429386995406047608853145898867918048198438702298722521979306027275353623472862384015660995161174382342405854708918082486836280854734821586692087728694918211865267056471179502016886140888086604897675608840291174290880055905067321218598623351210791314161148320499336290537698295084497073386879790579229764408960188112896808675052644)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [309521022117447692461955072,5709518937579396687653743617495089857641732110,1709696924710913595497599189044768573184018,85080896155065975563353873184518592561,280501931785632422989289634,93547256446837478030520227552928802510721870944428,3783299521305050712448312400045,680645159194544260190525862652537146759420,170160981429739171913475427244425795839,51427436697703077058458224817725162247951180806854071853013278,696978713618273499355357021874203723979039,2925353341936865090721475081236336211667377816366855462197730933627218,83083890006446762336782765420888611158,2367151726802740031521340152154,23964373237639938488434645862922795265307543178445552580974234354894395797,3451278015328577124729833974908073543244349108219800777257956309227929,696982703006042657753380574843540115315134,9679204045371154884533808173094492894248196548,14317775380219136732754224898269296107404810704,23964373237637528081368257377509482322169031434541769276483560165641443821,2925364862075998727339833622834742609413082672694888051954188789897727]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 44522801019232244469725145245220361989226678319773440655727884134976409362011105876026754691290702249173116237489747812849099816413620015198268097424151121403637192082304777366588638050085237811729184110048578387446890398293334391507322336456679066215584892694366225437446668235224605091349352188880650371600079696458299347165888561559077334088775512068031337139389172328392424773077916301538467769834235712399172522517460324324842838564753402099351339249313222922093327835484325592656539279495530316569340704528749599790188721173410060942324342097289268183640244860065580881345686793329634983509261693811157792488090757219412842900048437192752550087214022820734176956479513361311826488703576206810071408046342058325445318986353211829067048012654307101790596745568186752882458481045895985609887700171595366281273893662268853946762163586968116225380409041637914635784695047441615337115914683964527885027395418616645392044608392462345350061922168361557406934170016299454119024417116781232074304463330932861995247474068010876793843437419693034477412545644314092925976152568205062839905108242826977225907382268694917149847586409907794016810989877326184308718471808355880856651126070170762655604264719709623313443502002266872360215115146092693790602384887450573595799325428624996568617815154615390191602254213875432847110292927793075232766742870504569609932914465352324693276452249587235323806932156451306060045539165373096807626143622240383600487716617611140378729369466012690311408859464439269557221223354948080280862854994690911158434845711879795693146764082599325051075045245423512239281141230693869425555771475816222252196721227916732487320784785306985539935212224444714801407922202004555266803029366093455247356045127372942996021126152546557497491767280522219962862200193614372244446325216609726682497200328693788603672834119773868735338941977928728645438883540334531297866126149741909824629218658023914076944447106325769710765026409382647226977891242351825711607155203077459043069793875375662102262907280101433876447192572963246549707168529992265514192454137859418298193020320791180791789233128464673788370064980151587400061724309172675500909319890725233746480117727116664159903439645886360024536712149064204033609097454173363709051887149004009631858516350322603797503563651248366913193057280304233860347462133847261828903841175203681450049087626983920918601100697178421230954123753202628515092669360141079474560871557924235660184815491558322850863740828070820534163499879619279629831442122063946624264262784815582268559300246245895343821221399547649837746507484171512336627399498628265651120198719632412238972645831680939265677537067796421140877900618299551968256825231930448840947503418182818234663700221702446976840844094776045471620802479182617545151456065122691753554127609493373834534851179015366046734617733533673009100)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2535603468218554270909085997605,2535603468216824822681478060582,3733781910583005487027845094000,261146278386880553826671217,265995560090341356329392890,261146278008532001342774013,309521021829217316310244103,2535562346144171509243148294923,9087618921352024595151562152762154,1339494962966751908276563427338598570974007,2297877862733449157974850951993,2139339323665582940298316536669,1709696924710913595502174413925013500418910,261146278368855160199469991,17525230079161642781551471453068203,22499584807069003193023616844166644735481461684834524039896022,357115469022278294633307348584670234242197993581524553391842057191,85080409565402373894641550811883789289,141256799390437966772808241483001503738955184663347241708315310783803579575835126328089587,288960574339203587943062517,170161468306616960515737064056525118454,11419342834629717435670828586998769538481216507,3387128480717757740762035608572,25914941290027889975611791570249239972670582912033409556962301,2972677039846906878,434435702717626417315793116398579936323651012707769014349151394815]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 37644892359284835738497674583110935876851230220404617311956532406461024258186447000564741238499005047344998912395834375924474155675536385741984725607894237211553646558460863722123431400508272452425368024051891614218429182945499137618307487499128247238440549032838111383454494148540776576888083274465897490896278669926600112017136741459771672730612479544410111864535833733220504360853352233532973617128790712385410344169231054912042696559253586447212007348675652580225564291778663111418392131469259636748030597446399156102748175455525384877813962479442073650922783562975134107411428567924926860714202583608171344981719967863558560394276533943230602949581009371451560266536061753234759777080006069386476224865633587647013036691515907849749703561825065066897319269137002207287050889100569779556308322948626608985712337933221735315864100368326784383896761015887851766603159489225592751866989164957542950858552204574717747233711336152391578397974448110697347912333752004045639698297623480814547925262551296504395874957245447790342115731146893023260522078570655416970217340345615020057610782139118638209000174389736749884752188929533701703395017273527829089641744580631888409975048049828327203859464644695182360462894790255215573297010806747301836920929484323464524707550879510246201956817458803898378265025353236632568387866432172796007263231534455295626809968714334879578390651585345895176063836903875428455536694540369178630838474531282485666802132823339242750102328015680039302761968027216245484810872897002411202585031469901691321876735873080609689130120655702451154558707094128004733964964140009892335835931087770864373998868409884981594790066871158517017345341791751606747670143510344567797157931210940023215766136250803747682994713478636503576764321062803971820123583803727933108194270182289496944164833503515363945046231369164790490154688945916008910796337883196102350127977357292714574305459980527777029806416675690432679890631094773389981596552087292799170150562081736476245449504075400019545498183980654618020365971238269949693221268413547059680888234375436783898424567155676085859446600676127636983037667440037115446433915811481217368447803636619514533415412117067962876632887547672560506838094321105842753937575084416964525372688045598429396642574732185443013827211728491815746668820412090686434832762662869163988767841729491289941603116783222514734197637479983006883221294290830520511925003945718418676883481661287046042200462370815278920533668501525627720065375162751174377518144185827462306337680344626492456261539953756638107460157280774651047597396924596164400107404756468511158372811853393220319895472814765067138654066993632143895858160705969604035375298005880042921122204111200247614656195226981391553086182858094484879895730700866734374678390606821530520609149153841048919195991158975713201955927687407346971015418256079301088123534437541390277058)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [31879288692395890236417,37783165745836175875074,265994672646913230212193283,28927161102461859159044,32469494366986883980293,261147016094469927641078792,34241048387993196059657,265983899748374183834049546,36012007788691680156689,34682941583427567246354,37783183533699854130195,37782895303323702418452,295006827147074182463675413,295010368921936332549577751,261158970233192013135502360,3723874771755891354516119673881,454574852319145377717312538,273246162682239038474312731,302267466641313578116733980,297431761831604795537120285,261150114426746624975330334,261158970269229623964294175,261149819783396355015105568,413471373767621662277950497,309521315283707463119887394,222464193916022786269404195,3387146615047755792576671964196,2436527156283483226676721900581,3763488853161210035821708500006,2139310312397661472357356461095,2139414281789306021509197716520,28559781940611000341638938524408873,23123214749892437849155330336513066,26043812374326155910078478030625835,28558890586300848794992708804434988,27748544975167638985794910595898413,20771386279225018552927245278469168,26043852017422370636793523790076977,85080409565396324542186070927821397042,5665020908972615375894433034490618513646574643,249922448552422044208484159472370605108,696981373615817339213923635121848692038709,9679046146374939158731400520604048405415124022,2750126855449574725080372543394863697557860962240489076982222766365751,335269941387546925815346777624424883391845369385671736,207356073807371826899902869096027464979647994854907004489933675577,2416686253778369719493290155070,34536322565486464949312,855424878402626,59621714433636843150403,4278468282136083506145896520772,114094038085,111947930694,873017064447047,881813157469257,59769360522993985805387,31878153758902320127052,265982719535091023790267470,32765308862096431930448,37780733498543997508690,5296933198995118884567218261621958774376030260889066757206,303472260372298475667938392,261155133040171328833477722,3050387024349236269296121994331,222456519457936985014426717,222464193483615634893593695,286547592640418585009413217,24407338781228270947039623022294012426977329041350607201862285733348662371,2535582907033158461037272194149,1267796893830773849479407361127,20771366446786321243175550312143977,680641836936118580722468741052016205257834,199040292803337036341325325079275786402038148068229351084078365814849198775404,19229903342308632714966078421949549,10385792160306032874743317551570031,61151384498883296907039192653349936241,357104622165917704849487331910635690154272619033522675643495046259,1203382021391119100291639982768276772772985,2535598632218290407786259176570,84413848218498642003787157114675289211,295005056259649692946291837,27666464563740175296339029747850366,1339513579948089040129841248959328083926152,297428516934245581159390345,295010369642650810051091597,155538499742175933069696183466681719954,4288379048182891887777912216788,2139311517338515957516159868194,184316599499692913671646645041907711843200425446956048696656420197,84416120086069619604328332739973504418,33832327020620519832999479015529893,205710569250014695320491444293225989889499562756282564929191828931,3451057489994487290616155399849895776916323655230568489518910704868811,2535596196657632726182868180428,3451072301946302623588529802706075722813424054704487025826737909292502,2416744296533159259623604248023,13738587661522563188406989747369434147491306969,3451080529469089229618740577551988509565948968383815193726054652337662,1393960089748465822012478529258962765536767]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1448424484803711323966670426351126555781647826957040706513613186423319626988580484834919717846388576602261595281874614824371344443373752409929707775416543975090589455136371496329086487371563890641889404528491537530017949769386518862111569265117148855040136762506633478615061068311765204678362858252649918075440150552808259922389648157541046204482863355580372483944370164478522828934448389533851759882902293166825704091911496557517182264478275672151761179745554247261854350494737259481853499843503993925670685216531988261542645066415242011100862501892347692208712381624996133508565201529158095137769727739478562721622361281080527778921898003589023523566050915121772007705664590352713584351502454084553577119994226962702862895907270813032118727658181209021421101206044878121447855193922117579087015552408284777842598264202809810525893986336036044262809586049538248671413081132892017082159059004682223415782667941859388780512475008452472148812218224781458425058694791776491890747634618944304843057040447225333821398066193371753035532881586293777044100537322814487099000477185484531107048514240174044822822701191438817687722403508555268024283734176912284790941476180171938446644684726720791837475149496613273257328730768334316818240599443990973264980800591434549113831128757377835388316954093785861844115337414993387947774537195308005712442759755637141177509025026093312404033577735362764388365176329813555788118616656809106282700559411347403868332753533955702386990327472590057378069621046407770826718429682090404360735581571632730675950318837152156076761240542197401091049751042758888550539882079647770134890637919557311031815528121046402353160318839389444142215058880899547380899058213992457593350501468823687753101312426188437660012358859799371489956477606211214196179567261476813309817194298986621331930378021940092754954991763147274052810378330407183853495464447564960654376065462928362292079438968854908683086267707845154676169152123747309550066671178491302476508980661642734132611714003714686546433528131406411550042931689157532721567652286565291809681094820569784109586465573592233591655282136334140879328530372753800709191685780080222385429692678908699389036523392775358352207872833021451294511208114490261376621516252908256867895766712760959439583452516782217258378332528459021757464924774700860818932246368242423291792440709526563772977225229964851992111300003917546298963994364786699326456267481981617789859776075343419567645862431267957403643073850025191233138578661603524963335081367754974037467580238770547155818927391461593609272715461545033783632362405727735354263943701823045673100412911462592225573718909514786212527716353938848369432052043194822297070885501631086516477457471486911338360215887659387587923127523057632884673721343582276808394659339114945208993370977165462741604103713010203027349858301329959739273826707039757092462148620695541470835214760331062017986166288722872895434048363824107898809842289891140100020215672610914618685552466355956994076098103066835033084573944122755526234717288084819432815018409908628875658373149167576517583905581566512200271170625205741006437073192634125164093615873769885156990757803865110413490552632310930226583008590676936666353955276187240398043540272838267301528674995840267756994333717412071183826840326142)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [295010370146974807775403567,696975387951878086046796524675807601909300,696982703330491886769607320324698272685622,525619979148856,20771663611648759716404789316116025,34536322565475725696571,10304702164987346168193954175966780,3763491271455138766296455208511,302259497341694917129952835,23123214749892438353622262155468360,295010369642523277441130078,2746531348519165428835890728047680079126958119967741337368,696981372074324498775601407787229225443098,207356073807371826169152050430576005877805578496765494661967404827,2535528496811518125377856495390,28558900518836120690606541751967519,10142403245063246333712832389963552,2198811229291168968606778941217,295005056475738919154769699,10304702164988674459927425531797285,36012007784290412420903,295010368435477202705604400,199128551020765795958377204517789253352891899168597606340340637503,45677323475105487156698777694794961845349824159572,680645160006068428930598648413901045030742,101557443125555262396718935,261158969836807070031830874,18012919142334065363773543466426203,1685195795247935729017403994113731294506502119084373383632517197094750,2436534405707068896059181260660,3179184777706134166669339156347,295012731402225464567684989,93547256446830831565884090349000608301585867431810,19797771156017879625717491373465490,1808404685000768845348984140481353224140623919206099893234028717385169865737133978,2416724952244666249195367849883,7771505657071851833452508378562498956481277032373587411622185655986388872807007543196,994165071455467363484034197216481713322641668676811870815469595223190126930967505185666392063]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 9061701990697035681620835380996583599720173473503835365543875798742922282535788855575981959333851968732357958570131013957285322434228365134584814611679021312989287462366619939996773464419320142439639557867823424144400771502755272407858870980781366194910852588264158278627026199852435514933771515760770120144887366010353763094163939706571666803747575082088376402049772982698905936714534203813024880266635267882905142646151106292484768726957605660422701042891412125779007371475782953312186074397615849807862196236705288678311178684903316280492249300532003430557940021958278612085253501495023317678592853731918593063022138142397038096890976443402768658058005382511421961993741575925969909760860152646723367364960928082333453954618180977831702701077661632173988441808353378065874619339252891192502307626824436898208974660314762178058686659307717001653141872643786955680353247205752073260216274478273106023434486388356170573244775718054545060518377216774928079822142501574266016930183913683484322059301129470162347084183851293425264409488356119124521488035290454791167237636335087953660488354392221437195620164859452734004656191817141421139638574944749701060297633353418692040663140361542968530674659878497176108932312239758726898873789059301399183946205040170795184806096115921892843221646796672835262620591497914562009737221248684552149650774149833539818023538942641154708435711978184047820187619208767034144732052793398556940580962918951513361223552480997181850490217801049205220854364381301409624059837252282912510910081222882143398108927818284678405244672780022068791312275020762805709107574354716725261819597390068049179540572629883166852843672396738199486380680333944138763326026251122086288302012685677024340769319858456820663384406013665649041757779541223701421855254707273712059301436510062959703354183246296220201768863679322397293841663510258753943206646068887593862820090255010768585160068144365495545891072008070772503058186117410840393945089419575778988525815679299933012404757287119839321029501225466528116428614045693430659838537138965796473297679733905899148121400682076384635835140576783769192652064743911288196420433323419595761991368825218081365840912582631503197958730547779361601059107674807891341991565959525761363944729712855262088494698509217706188737739429597800257701350087609784004202260849112788734146848167191798472235187209753709481435705196373350698844479226118112601694623106011606492905317281106533775942635641051798056259797886822249690571051495372273331747424327508474282408371937977790483724486447728951042208749686533035145829629354822933089280820513179477496866457420228315782962576671658376546504109830545735692918494063907333158969570052325414171054541632180124887445489270122103416189715969627655355955629153408678311853012911926365612180038430625601207521658142751874876532032175826731739157995168323807778458809545683402261443108871872478203233678052794788996549425456059800801018988215030949797822817716121786051465182050563288446221173268)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2198845085706867772596064837641,295010368525626168585642040,253896265442083553451728953,5419281415388241115437862807958967240685005804701123371067,1214212566070271444894649358318239615049809,302797146231552684445863923287764772773741071227176076231886397529,2198847497065253061516075753562,1608234531528981154142056992451089888807424674422444584930273710434514511270928641,25475914766627096899830317935681828,5709682307679584487682053929564520142815027502,302797146231552688830368835280473527384795569376025135199684026751,302797949921290095535935283466142361837875021006394544044649111940,696959437215928667054697933114255400657285,10225780077765292870779139164777660688560818872898835079567,302797146231552685541990151285941961426504695764388340973835805079,22728766788543378645431,11171279990797127312252366358023931766577996744728010254292525877197279719925716771285,550794666224308183444664307953827847016167638477857240,1363682544127299621641707868053769774452768410275080704668851281890848420848361958,1822429098544362923278727668199,696962762476675882247957647502127163007465,11171279989891507601829176061915066858474173945252030867866196896379942973891762610684,696962762476675882247957647502127163007487]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 125751052718943867009257054837986200008714834329651713396192335429701019661257172892092962507922317294977382950430935920943107220902088392853555255427546155922333690597276239008194642536441326976267663770639346155439087983798220911658456912513572303059606290394830215097614938336099631669111029756264177234248180187450689487869178968759825956591798553917549631004598184216629263060574187509129778600377194994514901167604385739416326761865132449934142071630486277381826202289157952163095148919114037881666416610564843068006552895775101633269115850399225291130720503871144208292754867561633180282765139886834386351152676719909589330172168082293830023280514239275097281033950800918101113501400346397015170236382361283196722025764951957586095951949366619084329835884341238839152942169150525291017250040990120959842405871997307515585730267968922944579871755387673418355924085693704345011909514273035837159025139891882625400404113276651332308651872039225973070436348958711872816372113437387377352073875892470848301173079017880396779250392521581596591485845897003228130664564637075326926481736962534947811842303322507545377122273325961697491747263778769690669198801146526344967486289359378498887948676971460055172800706993612653598012676600721435745503980943345553014988079921341615882210565553388766568813812051558160060796443561283305487870183876972241321385096934395038723696304773205136296314840049393021357463838616179387803137323148170818828737233887566088893384334758828179594885672381797013831702299245728363478184805192282947895698221570098116604638910486005363786961153201425458649166552687913457544735007046383706352604865072128028946137392361309918363646369483842584206997025545325630790007275215414752481285588627692556949498159102141240133425371668559428232162547365688175360958559203751132912068740288890768559100385431011088617941455224332634363613453436702524259578983515509862144049848000523789422049657874082495801140574397818435834375778167035531473675672175056057086861255926727734611731843505889121968691620796944492744593728749379868922644211745180956550068040774986310622716786549654010323214036436084348807203536544809848978565951322859025369963387396244851211084220079183533839007905526487452871053093901369838216827913433918536080499908304341889325894146402793119753112029852233538980816478985453730160690331618585335212029540788429972259076413927073641519605003242645688098450498239529902980182001618647091227550095733882268808749099789664682570123404147961909129591727593122227763160461613321336145754938010443475276179848639831568198783185019797245809163947286013596956388291260111981157011140447882399091184833909476526293813185245385281634204452776062674459154843098555177926510912065034515389575701965566606091246433130931741492410095521653974167816049419481696579151356804381992560322442648184623891873782397369765713585031268791827887011947029417795509741262400617725)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [36962542264593832703075846020884995245222976894997285665399471,295010368525626168585642737,3289297809991902294737772538177723298129154778409724816673935009932114,1685180983296341084376534287874297506707641431111838401803647795487644,294996200885657632695411622,17039175239502735727575826860630975,3289297809991902294732657282447065137915441881495217826105139246031824,16770857368008890353983563540348237605952578517,1725635715248661619858792909863965305308785639745073458859712644015099,1600825647510952956535290679421612719853708001744768371205966695499138909105185791]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1892000544980198354154044799394180488317317368768054576088180680559901056701835517852145413140022361893717325055201057589828676164699301584513115679162679805198580780203274931936221428375388082555066177194337987707795489023881557083478514240381390652490482926306228556279520452701611269114966994147967922417230306030644456071054796242373179694552283846008253947426206769928747809180823988231583868169652400426789942144439044467380679445065308765189293537675444686911016440805035697400640044315526912423933281156659645936664916952818548624485678248144517073924602368107501409183452443332710844336199236496090051161612131570178470947514872856839140320591497585300737596763135604981494709645133602511775071007411050499831291055680572685010854767552432102237867748452885999587329125335381017252473717125991101135319052287603015181846915681214050291898193154739085782950468672536529749742893341470609382270712578960216916266450863064209284735726868427230150022549227590780173446033787260800740778564641023791332674455586596890570031486887638182457241066485045202705752687864961040831757193980897664320025772041400245218433904531136898760497600727491285725648423576288030175995744847490489712854210083683133859837702975859424354155288114359288839216504821548544008378659750098746493574220719435672157306258038158857508495331647251785712773707977459982474253956550375110414260935649777784417681817351913872388879224701631080451554993318531118904328895462622103555242763049754560914910554125449127135127926396133137037751314002245275979879569350324690076574386332316102541199476199994272193863164991624818719049634900193758795257411896808924392574774811902441750321212434503920132534308312330440880209050784550774610521113414188191464924690041112753917579711372708663431173724627580597418467143649524939556064004069858440904109805237621267266641516593761193734357549042350323146410703490528672371067770940138041309848891752893783946796739394543092577004158548173437785119175102498436171898438468991041353132387369715613094709768542743659375814039405597449590163848543410643013474090705827149780692533714464436611810438243062766171992425489665605590062728801266990057207618202286569708952093293616911171281991149418168683271175989864474716472333251392084923093545099628941347596265288273541967116499004001985237219653549572376672490613674652932342352670294110484276523825922511934204296030667299556393384261865419321557056783192823962588066528986414105523038836297320958132845468052979946283416426970340915829256258893972747080592132566958697689626969675364311957181348503395162053316329129240275276022799725516242988439147653089798500339368918790537586010681810297601558605806913508249013365736670668287128202984172691673841802712445827248892386218638312138304937542670655864181161762699554577038257696277789839686604311885268794731750734085635053545709915753064567800)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1214212563636124828734014157372626532590627,36561960238075804327073702581220056841986564381603934126498853,696982703574168036743981461126198185714748,1630548029748448231756132070095350711704672098321426354592221965178151413735646274,230931693194456982004688023,2198842661361938574202359801133,2535588959042431353140838294830,2967246637056365610717897038255387212308037993050453468549,23854592354558159705954988398705072917175614348543804555670132849465779593,205710569250050621223123309246195844025586467168344190535684482502,1671701009962839360183026582040259009477346154622962467900315094377952,146886833784285459872191552794728490479,631625224633337783838457141342286721213936,1509921583101557932530429920330784947794360638041364967921494065047038,355453894667597867973909672680710049682658074041071231778475632127]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 68695866681438360976619574688509965409830175155863289116705612289204285323198062058512059715755825456014895742205592621857569438753982537625061402863052472430793426875319324596022899526008572310993100014925058692015932112084818654851743343887921032895661963558635898197308035291880269100732373468255624982821159006223950900528574648497348904822605515906848383099829668111560068479588557580347660091133006399327262168899187367893977759431245813176922122443832024426751045553686321881086593692142872594578575275727458148718628439860496244486443856851284782422691680614940267671251754064876889442344888546703291373130951678027499592123108980430547733481885962044067666460872830065037443427304386333587626664155115839093867859363170132968211115632866809343475000546266627484692862895979811117636017637929874916149841687810578214475328711221326862727412975619394164845736465774977821190827147227779391445037488280118748959788458207035769746647175059675429772390249124386792208781039840558655776115484182011061785143937051882143958478747724893626646170783145656690042093081780089266212612802311297220996047997541309660329086237731975035556748220109731280798073080826866716145695207087953495097121414603244862236823862985578718596837643055775181068000904239864179076359576953537429743408085851425162100413835220251721101915297639172529252736633189868135021706221276269057588870436695214246430912601096715803136548163458975847830636943325761857004649358958559988342947931856263433988020504122005748678486188899527468866080332741106879709333645497970821657051959057117295132185588104006623258538150709329114333999435399974388140237009771782078113648331420164492383384566536079173537401461699023083352132215248571806883347080092943086386629678237438663356047500964254703910037260267011665866401640852473002927859116060989759711568425887795613898135915243751023432048139925230673267618313313680518630416475214760991504561534381249128818650614536058512699447265850275195040301848606240923193105350136378786334433831336010331125333885248137095004783959700806162217608485632283947039073847956826570746473796258333125515060614407214787606380845670392220137924821104169071544188137453269628323725251974140721166670450505123849032419110349141555419408131322644317555565702477553108602155725709786802667165527993646609648514466193755375150611612001306439911143641755200215045363637076035307760815721665224435287102658934352541552282024830107249833770998604589042789891607775213727884479911080583379593385535056797667895495778245382783251112457011889873804790853308677217653768142018114995733251872988544381528566376568235459141808867861459982769579354610002168896279102508245802794329004076455636273351604901265216674860725918788816446132489630579710925370573065785445737670026905350696790992088599454205407520365135393153044337937462520561787331546796344317652628)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2746531359845936933513274374383609021779165475601906034354,170158709265010602108694607722730972892,261155133310233358740514642,22499584872919517180057541086620206269788394975871254762252225,28272033535864126411207428087370441522259323565593834602051568467595126734,2416681411728744586536419092431,170161468306592777276221595897541126102,49418494495000970351363573677385228960693330072261429998675936,335269941387557822826456222364750948802125547650508769,127329684596413622931081718512963441159014551660759199088202025587738221786949561585592295,15543159537063079638533549759278130095232660689795776879230974863404404973013324883967]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 93370401515696664502623729166863532051818384379418425511446888225575302294964828974537754609414134702925023500843605594277005302352859079974238869640869031226746317475374183148181698401379044609594084368092121293824040838259372472869626129981501038048878711424278035257612794973435371513416509526760933222864309402188615633864463007457748638856247817762372744024010273388608165550293016648185052933118588735260203989703528685289710225336013161717056707707741686977555199872324352201055980672650049912811750476425546709065239914240017438099180208861081024836588052401859080761149573415158798096631450367541060101110513235425586942826664905215346120760111593762957187525894409461516106962926997317885177734649400214528325849055544300498877161139687138802958433386810112746644811142618365089700099686464788642231594515426992934434923998185372582641212844550417920450260766409678373042346096230988190801413531305947321617028911804163122425595109931324861810814953451424418522995556818335073331798234463967258996846594395824719292809613204955033464534300748747267577558415503050421881206252217354855586485946855235147294043418650607958351219412492980241787678080600636819425796355972892550982835239695730852088178325681305838813275449156628633259119694472618091445125116569679965168552691134788959875986286250396906796740627086483562243651540075865666880629308909579564616937380630044241508468090550214202469608607459203701459658090843522442035302355857512999683927820588582715575568624242767953244479805256688525058395544622626374031222396591889389560303121359653187075909747890913516472876140247572147604942114974678040788222740640830753779597820502561643468625949497713454669218287768098456046229916478194029614973396369230303953662450741545246231289756436109340729761784287839678160376772890455628935495918267240528771420668560202745503894935773441421644662838878883816197504993229956616313563867973239264137239311045970896945069015442470136405970527394808230151446705539545362172371145005648600601246004413720499936080195426686622749102532960346860789945168673163544702014318312312017161737605930793772424389835310343471873362502820745399327372680643665028165568220949358991363853510603351468403510686520364008032973684963848057709722999412607340537696931520280037899919836061292895026959073457785549850253640127481297081276502375461913626205420606060764809359782980679846264336032309988211970293185483978610659239136622527616872393147100886601667705880051561249323301071161718123167884689298059766306366191614450732325920815443736787329361067877618913110206265576279205252375121785939281406477413793547290317018058393865050458067425827429395731044449155389769986908857029323257435151788656493896846644612695669257200730824331751531683892623031767159432250341019286456623632084675815490229388434564490453664133003183353354784507221830504563943936031388725947135707944230256152108338)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3773395991840137655824617072672,3289297809991632548576508945044099514371230770506017818504783309727927,3289297809991583472801336997556361929492603511776770527788675258280186,261146573516760339553347847,26947329596427012500640009701427616866873954697842514321802295903223441683,4288379048182891887777912744315,26946129878800324297169147019256244493308977844915711266326886792567351706,2535598631334360073257547164128,220742475111249161956108664015038979022254047448964876550213297720570283452916,2746531359846962903921305017678335983827439893770752584187,19796879766648142521446952342546943]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1183968886075305890392495887471787560173577182714476837732078325472936793704467770604444185057716116185383863329068885329525946661045071618866811403003010337362488726460993942199452305900881159692803138365468867642643247720633919099069327593257386410547073694416434700504542776453224677976138366769184216194197848838588488297954215689024247485520209693399241467440792334337363167828640708878211491844786529710765272540405962349751683229846005244097956023355147106262136485657547512030345301754620623886442710994927312128321684606265945674024261826137516046787964873120147761346775723983643084543224044810975609020921513865213608119715537991160327002908200050767389611535108013989882542870603784948717433747759815989772306135239981040560728237144539969000254280061223085250490307876840460709515529570627787728525001181066007331253710441841970655285731191168549445092357789405768874712954211641625927263486752157625303449697849286179834857769123638640674340176052605182881763135491431187685978958101655121467090066771300182920991186679401536594030706956489881084751063818493952851495465773770122627458543790951547042922738615091160443305100371718966388239009482024656773360509087713988456651549968592416982840108914278936197565738625893583716371912451221805884724207482124575671410107448712868089899271409819046840532355333558662508720747458888495169294385849786701096372085250975257684625829985092043957074385118337508954030179601573542231795831920771561348171278652213535101044187551743604956827213941251707300325183332613174223624006104136857328212694745327683147911024099833257464656884556021694584795974270677234203316217534113590675426692753156947088382953447393191511598074407519669932915571696908357429021480359452714355069050474008411459884986627008143679413560618382443008045881374710344106901391481288533409628672963545159132070640635227705474615945560250175608884592315837480314985782589640310723286006141793655380500584963388518859112024986840142805141832237286520757494642688683255955463123362544454127401943455492349976005503649808989009523240998468843423800769229054989676501874072822239731990983025548489572679178490879653038085477306010456975955437174066545601503857876972440008811015652729264732141839661542440491991966265277356351328919893955060493477377751861784851316289648897647585713694231161818676828705138704210592806841353601983299276046561430620775049460207824377725266169515055858674145197583939616253222654956247350950612550913076891098708744553145818694583924445224471066349600783500568437416028884630720590913776431944658105793015626196074438489649665219020859513825986097930582473399400980827647007191945944603177022683801361175883277840842009320502852483205869320941706308418438424333863328044194830594187383058149801240009757089408321995050689630455825495490368163209125721)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [22499584863940051120296473557176766657579552103103006194952739,295005055755220153918581289,85080733846266708632088552369308887601,2416724943979443842336330509002,696954784917943419850766515666373256735445,170161468306621801532326334147916163850,184316599524155971277573593918928254106156001021317579557793327920,294995610878112840958044990,13417490897433237086304078372805254745521020665752896859426994209199949668281791966095,1393960087801413921185279660305341567789983,1258998652490229834800140199920937436334348176581661117213707998051287218129221857038108617658,205710569249957824272564171436512979718050191392744269835391101924,2535567187750840335532506901482,5394863255112657595171611136401654411782759599340191017983]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1679250225634395347689781292247744384142201698506205974758675005260833690436786185173161456668308487737799784609344898136794111597484526257872210519740976722130488023896025657294447849005046522676725792205780642667421791374756681943482686094553543718296043252399419667642089933115745858226672770033904707832089310118794844746225880049767520630926446109601339451412141893923278208105431508045103486517461829011770883754123445622248242532263712448452323874729353828154785408461135602393780164156733963264893603382508791151268363986088784497615083231669882747793381699935655148908926114223151486176747847327225416633361256839715927118038991638684962189153711253750308540936599685674417293691954381383239877304218470252094306375526345868621717772310456843920636383433515445695660431515306469750860677288752178097121338733411979814865965044027509859739748326215742790646717908720692814304644291765089727721275695396347028425807329443050464186844247313923636819346734891854911909729677214693319417874604844298383040949231795612917361952920624208622912585329713136707070463926169990946430855201552309663513267162946239229875145910451878100253540443798489873306367064660025073088511933230354096196470074289825304057760272026759895730840417338240611518383420550999441061874596314221728399820415635244893935661318573378269961587207742107036916993911853821924012381427291534323089873026549186062937649170567874581052722434405179911081604701074352625079195478150249770354666652529879921848116318418847012144982859947186617813154516959175114140348486828674111568020449415730059676296120864817495950230279341316474600784773600301571255699810040488747293410816196585475135720956382432251042261676882249248193835634750871593864099034381799495390123650647616949183006960056252416397278599956919698477871515542183426386690752973405341863441231430800858205327537451784332392813090219328265851440398654651733561499807721574366188334588639777630204651856444022793993396933470059448782408299910057880813586102976988810546757356929077600700715253402942234937345957460999355429625295147761026195221941921219954603118880030507711483012224287295937999797882242853748221309577351092912349585233561086292384103754448873534528044599541503449275709481833107870866212065565024814155577051120496911774021570217746422228048470838023498492274808949755027235628171331391413216708803343725947105971992062545458125964167246008871931550592459989095930584743411580787272351739646391294064617605957269875702560647400491374574957602978716457719486471421334106528402675935264087159506085054002468951990199014733309058820715705187636553196368475039351311432946819496369546105421567286904590468347307281287361288939942834623741195406202066103398431980392491320423073335386285656471002132746457458908656839024719663804899139581375792966421955640566558105288216754138748436121301816761208009762768)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [22499584807069003193023616844166595208208188546786916814974007,199128551020744836928637836008878993602255634031887543220616719607,25111153472895242220771993583558713344488548753997101372173580,696962762638974782829834663941942230936845,17007615152588359701217993861897941988436767967405088345911400316048666020,24296223254079201594386324057166155631239233143466720845891520795119087018,139327045897653134567040846863812501243891022641040523989121521817324469251550,113996090705890550050662990435616014709779805979533701692780717902802895400421,2139312730839740653541371178474,93547256348826185686661161265708273141832624139765,152342954603481341079875066,231611788776494540670816205835613312102165288473956804784794961929405568282110,2347403935050211478729831443967]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1370936909509144541398238212586171930339584488466961034819244651090168788158835025116418353051194629539593427973768088356584696788758992978302164300370469105281904985583508083852151102319074585613768594333742530015857826978449339736495676053776713392102326165475836653928077685644617674844438071983724836354053915944410003204797496447609662680113963399452917818402268192784168796112000567274678638611619734501096765217930095604091881794652776005661367714663629932845257790633142384984295330235004167050841868496275188087239485592751009541186126396314788785472193928129304938352988340628278525272028747728100591664958529684335540773574599969779601777887389203460711749543074870784381975459749343946983203095159890373480131305482500676490395440041325417093041427838839897069784111660213664436204998858269195953881761044008547248460944519843842257524676667032186986874502138869857954653926067331537066865707893519697124579051924054197398348055519545206630100733923576974018074872609130580677024329027011562549073205851472485824598618100844806889706443847603876274412540438277486692234435310296684166467795494930441189339793649779352339903276037718816079975078733522639358232357353117745620463396381947838786018794662374611982024174074215156728985108330932316523592096604790882274053351230049890577187966887945567269494990731128217714679875381829948904862262187129931821373212838489355416895375771886349594088124601798690694556525329708123758596917308041222778494781717034702649852590172423589257249844969345605988319782413352774894655822227612654942743140507984763560602148424103365508522804156215771587049468660242563052565476196496841660132815232274116702381071580039816730294997036563101794037112882254093311564238722250756324150711871315180600745636969481313956510245428485650764254608078778594019948390731284583979690635933734933756266388282780759069945320094511618507091146523631077635285429804378103982557838905131580957390677371757686622863133211615038682478883856607472490802913728950847789452874903999118662664174200058382376401870808319776309365973955716621395445834271701815168861446861088754061405699788911705281929643068907963300845851836801655687441503757179531900951816664598423779325491558944116276708890745609000965009799067767231770067771451502660362405984186304486583111040068889343413659645185100408941189628707583826841900113898681141582326768493538783882538006780661296215735618554788171342784604154446432874715847020323349045297463950668239645946978939625695781657078132496540084778281962319337515402959313115610966027025079343654628568303394014000735672696507186141737470222617965625930423658006268263494613318669529787939844475622500138058445868502361650638627884702196880109664074366589809938450379496910958619051146619575211431197793361006062424848076369988409610474809933842709801543339874667047053)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [3783298307951453974819004870237,2746531348519165428835890728047680079126976140963320589971,696982703573880802013427365412065288122029,295005056259504555800030894,22499584872919517180057541086620206269788394939831462627012451,213351479155282403686107757792408137613,210649694490587268638056827360924423351134679349816182016882143151,14136394299343703174749966853848468035544482393408132493884003275927613385,14051686123926414468751020827605169888926722826075511579254544983338919454838579305336818224230399]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 16357317597161152142288212282454771890438784419511783136328217504279403160393517937640260869519128666577289347240070748984544376883923540753691520904439109458219114569653302494510721603767174117499233169941076510452477235441022170674880766791413421422659942701730175353554246889212510329859095448278027826539262310338149539778120837078455980478662260380700188099295772768696229043874954722150038930949421446141618124791088887237116906591117843201033887224959467880638657769161000463704433951167933808203369220209460686740793571314419251290434598859064097837471148290038225899136520620616989141456265197580535267947445592845675998891937560049650756850822200762796533950602788547900698985212745607571008730326532497705348282644379704517307641798010918120525921210590473801412195963292142563107733575772308547030899068689312389474912336318382097723532396392125458772075130132739843101469657029924869933333535076058374025228514999675699720453081121182053050342545140942937101912763895012508945579144887403284565041164897524083514812990093544664895362824892731094089049433706174566885028511846854765133472055495534636120054550445770007021262905171649204258217301133737806883624339712634652584595215672019659169942495726132392432712779435488127620290532286529212273192064719700245596781233536731514378399998322311145391210520532146176605078307694591104915732658420103571559237468420619094100518883445441414664468920705652358816494117329161933816765704070001860581297922004330487976930930691577042591290684063818370225346324347652303126523415824280484879176688229922133448879394574815057817874820602847133159512257963931484692830170490188354898976132512596147200807778825734419576365180612339132170189027775474638268684953720230107111213815992698139299077636389546701655306866616907707327139401041512939490011434635860718386232323523417270590199324670109473866190016864044211630553298569546615929524533108057843751679861643754668207197372629004783484371367708901217240415955638953447306018774972165920772242749744854906063997559648346853184793841859649791377739815693747594472137003178203499133817958388690628153694633412949885441449038501918268581809235710415354806976390525546341542887246598344980094572088852785143658408702269871446535426894942782301849050328475309410564266391704733430843601026045098211131486860993420373803106947630093988065715443583882720944767053796887503684416265041582622132717710265210691641411472356358323652258039294571225021950003373459008466081718128537147024666763732062782612250276318846489997366070439319019601801690505043924229027402605516181680423732617637952091813113813159218822669992585916339218843452199075820383526252736197336003748013874868497984564299493821671784055094213974729688494121504167034590989389578958571416075659801942332970394981280724051706414622770679648637278119530016461468712393495826014354930322450342684601704944664885)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [696982703249649478249851455884525466316819,2746531348519165428835890728047680079126940103370208604244,17606716251562299090001936396480650,36011359208764097851531,25713755239499671216102246768807925116087057287694034433110299,25714074034495516191169046308706594647355307537819356545577461,25714049538516491229131556669843543874103526236265295116857855]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 47721569110751512616192399944305706528282415091290362900942452932012864779124445407637409892770313235675826869271602399401019158469436027305288708775098675596443444914962172943268765090300020154890067913206160817802014010966337997861427247305276106875546445026930403488061508744211227328676074917461807183309375732131726590783271931302909779255101975762276081894223366612198954131540407035706707019702663618834361089186233604451299269132539118744875824032356270265879229609588251353565228417215822449385975993224944256149411197199250985659553044249247859652239256888896039001984600016093058556435503393041801081163588161815168264761761463420681760390593379425504501202701847153623237096613889753598295730544387284249392022152450875079587083736155344368804228454129985817779572831346603412717120246926488461796058020330397743217239826306533378109552487966188221220626832744356341237943964397259309080522659515465766794052924205666539397260154640799696063216531986968072252410948436543957534324155047363385215669229592641138347135129296959403296737021318240728488480672245675811085556343515693975462319362661168651260943412815935418773612845371495600937461428855669938767637263420570702705281552782946756689415128600800763857275211382609184407833012707257619894373406524344628363871132687531776719626956483489030144334685306578688262917414845445162823485087143445237420128691906856599675332998503035887140093041524873717225562916256530108961900756734198183376856978851956633403812277725239093208891696733997125847947116271507293069267491088667413634946761397308685724842329731534273509004375586072661690236394228192579926110183896138679228461565408382061805941696627947685837120989319948957164667836039083593981415608351486959083466930632577400196329465182058203613880804016350132688935129677980857061214174480430131275159446822903591430154558933350031059852890443972936757819921010872777080090452253285810496640546233759621876386108230688193574318831970862474711605918627939171307140297568011093264244480446807938628272925728092097474512755436813848435260038114792058826850074584902467910650290822188424783193813774985431685202498634387307672663160038392732921114930256877161894555187583302573168922010456898536381010797328386594614011770412623737625328703772454183959958586599663603511676446649619393265470159982958342176346016634578584437140725908597996459008321735085606027024191450749052080210743349839124232854006903328182714797871304747092783765766830301495267614780797506918841530276759375565331358602471163364599963614793195096884196813478023147859727033081872872325527727987772385985043632864716844108839620158083468176394366826560030767265153647261784834862852958076835726488581957864662662843557821999092556344960640709670904577002380773601514068859225247833262170949420390812543508624525829494198826597225181)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [335269940004780936137193692388632822159050303976403726,335269940004780936137193692388632822159043706906637071,362212724250044630214587040802659571814946041120584464,335269941387443473329257125779249148166402032642978577,374185345663059386920511626952271362311967440512643952,733363988053502088098249211440625077222609422274425714,335269940004780936137193741908653130801330080518140905,446021074141147927156059143849942105294095836865000427,553774666858280737509380419196448219767288431393534958,335269940004780936137356030896043287013848256107410419,121358040971388526788288649342075090458922168862804023213184965695466297486596078075016191]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 2394850684758891169204491858359527301483942723142570388346397157801928721445015054355260183189110128670713548549679573658978448911237102644984096678417497430200859381373803198092241938332583648411294600203315586213232101332907967620639536574618811631398755959801176048708649191945270779320214172421002472565370554977103730879756131204274119257270196554746766071881256611309633860186251687805226980883530168819581427475982748796094782678550394211648129254569490597253674317118547591483957651931313973735399864216747167977037730552551157846867026172542950043580550748929467909648677657933477913114924322638442859251129670035557778830312203561589087766100669473672041726085609375226822598534088863410068350747406454653052938564124213612674847822353185434504717094526286911131349346588725084888772429514705746961812159442693164536664407519350437492095291226306002051802457818512054554039074950489788507335950011869682425040591407640927693523405059108487563194456169113500994792084290547886070755074221687200295537895334790398549809390748097344439092428759882946414635022180577811079831903989608244453813401566598311898991764911796317424750086429272055910022640044637871280084292880118627529840817479982650685666578848902301446064881058121911903771958819937199319897259858873198562838645372688725405188810802365442905539788001603567541297072286898865293358048395865688586728483850789210428819734728128653571699909991277464487084114064043583275067559520857987825212090323619264781876802105133928971273453619144154072201038697641386484382481593040431102233190449952650226463076945419428341974736700041786173740016881045381542197654392234846492818952350548620387490611236990000864891392711792244544310160715152076495559415315785400914723444085562480696004245643068540323445840271013586564274925173342991848192687645837694092358125537579249008928767230074495368336693505839542446462562942278059521863712155679312105710469313097141745798616504144974683545723899543093777131682403175501260554893575947824688923760631406168847127733833639557873540333513788443297693592073609400359017093389126287912129938846058373303216242218009778494087299094842280783986263023731624494742393823272829219293703341641053354738151566989169857748606867724499981381306200426407440385091287760047736975732811028048968543954710691098164929521480351507051802762288546456650393012746586917244928328641097305180737472246555834933447591185802110007389258104773656121718853780427215472176979216537110755127289294305420650185968237091053714443089015629808842142364114394690833527967881762177419753767616924653732706929975313352009018901361387526749581276449917488163229331789702519525042235912144477617362009025306939478591250575705307962019784035657092855802251452561432861728335925650097062942094884427319692021717457945880313164697216504107586849076765911025337929552875881744340)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [40926506348239860368309776902909280048709510788136]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 41 s50 29696 (Replay.Compact.unpack 41 29696 20796198946358612105907888625245887580976602677573364939368736034428401091476422253739037326417138837027580456171062061426214233860827975238444840304437410637641160225333550985069503800417446314271278581701959071742210736804)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5193564509135098588438205051441152 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29736
  rw [show get s51 29736 = 5193564509135098588438205051441152 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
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
  have bit4 : assign z 24 = false := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (5193564509135098588438205051441152 : Nat).testBit i → i=12 ∨ i=18 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=100 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5193564509135098588438205051441152 : Nat) < 2^k := lt_of_lt_of_le (show (5193564509135098588438205051441152 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5193564509135098588438205051441152 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=100 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
