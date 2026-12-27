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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,151742536912904,310099059052553,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,464034445496345,464035519238170,2911758290802637288882579902491,46981746716,49129230365,62014132254,49129426975,62014328864,62014591009,278079800105610851337310242,389272487235619,406864673280036,371679226531877,406866820894758,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,525617834987570,525613538971699,120959970021428,406868431835189,420063108370486,406868430917687,543208410681400,420062570451001,24430219322,3268289863133344099724308058171,55572860988,58794086461,63089053758,58794151999,63089119296,63089512513,282920816622902522117689410,178141555494979,239715280654404,239714206650437,239718501879878,459650896138311,486040249208904,521224621297737,459650894303306,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,521223545458768,208928955142225,244113327231058,208928418009171,244117085327444,459651433074773,490438295785558,525622667874391,490437758652504,525622130741337,455251237245018,525626425970779,525622128906332,208932176760925,208931637792862,490441517404255,486042933760096,552014168559713,486042931925090,490440978436195,244119770468452,230925093015653,226525972762726,512434434576487,525629111111784,512434433658985,508035313406058,525628573192299,543220759236716,244120844341357,235322064867438,525630184984687,521231599505520,525629647851633,525629646016626,516831405510771,31947657332,33021399157,31409672310,31408623735,33021464696,31946543225,31945494650,33020285051,33019236476,22281818237,3664450022650534889795930886270,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274910391472271,266113223659664,266113222611089,274909316681874,274909315633299,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113761120416,266113760596129,266113759547554,279307900653731,279307900129444,279307899080869,560817778692262,547623101763751,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220759761069,543216463745198,279309511921839,274910928015536,274910927491249,274910926442674,279308974526643,279308974002356,279308972953781,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,560818313597116,552017925607613,295011697808224143180173510,398064284766412,398065358508242,19797929666750622442888318721102038,305892473645230301950415065,468440545136863,30506893365331175986269552153202915,2416735833167861125340178551013,454574999821002989960433895,468433028944109,3723878398533656513547049144558,2139417920078866367035292651761,36011917996005155180789,345287726633211,111413072124,102286266621,36750057930947762262273,112484978946,86176993539,696956778759917285346620280948422588240133,99063206151,468434102685965,111950074126,102285480207,3496097431895766654288593293584,109798592785,295011403236843491831714066,32470161148251430588801,42789360164889935380605791635366927029235658265149967333659070,141579090549694678990019816091685097931,295005647095979992025797068,696981373615926283982748220930853237166542,350532849834127947319754190938259296964663125316242721886591521273,297431763849446150641553914,3723878398533872666546276143611,3723878398533872686337485443580,249909873983393047769216939650610631166,19797820673622551787526058064613887]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21476771668856323577798485153671933839316839284234070070694534669886227825086298075669862025427668542733495743088149965729609276542311396086046594313172605596316850455402766274595814727572244819860466502527888620014426361048424070421870364078765083257462797109059224064157097985875381750184109628912604890133932375009979402690237834135954607003024458883198955341769747677781156091897921761084860102278567814445766919685001059811574343138906513507299333163662171727802930239107657639220737756300526208454351681805989852461583739246655615734484851939220077457447857346372824407879511537668010879454936708431926553327539582782744805796576204677665975406249188107987152575303777239288684844820314750239005794880350138017823832511409362499148402625332015379665202345093550417277282040699454720533772255632479971985412563883540805349968059329949467370175528603807501439506820618656332017300019559681221796303175138121303917396566953684097175187274657213790061818614358031039513995009760962669724132281403174956632270676136911414053228073053233712621573853360861659584258473038042880347249446460314931227593222686498858407499813135677595699027508931243927087708530777845982650718517965885146849361193790273615593450112863506864796753517897791745516805492772084644077966420567387712943757275039097357395445597971197380849357169388473649941020867241312455016998511422972582073838768451902311371523996338418701215656897824409510544255828521538109804943248727329745987135992216432593603834166228474675435365745894459427846818301304980588662278938164078361259758328954991771942230218239445218155907829977953465826670032907366122088764039354323602503615931201703482059699586883401760924632719205999750257625257128091263324685886252064432805827842834265192887209005888259296015087084276655065312220839644366190028882130833068427951787511443822630845060301337082299352182182919833003788397696264543065691234354247227790815294824084280246684738389194323056256431654209343356194387133540799698028805493489713021659444710260810625593697060419822351486816265935164203465588716722218609034613751652840900948203452342821154403162700024526411072128711394983318355323636481603496045108532290238876647529155846254398632441287482688823837579246856367374719666862709563869669155329105195843407247285641200068279293040581909497339198225259327860210525891229445163204776935141913185417949676912380344372662998904011283612233342684843774362005576292628790363322413748344746216135618770565702273392084171554323756970947617776962764337670511675515214675020149038523174974647044090851668676830407687899858993398353796063259979382588877454829681406474284736985939202069008638357996328204698578496673720260118112629433490085262203208881273930405576598934243065268887634232581647927952642503567593987905997729981383116087172785945160863841781378008785479389888570690373551735214388312098628279334018777654594799938266306220967832473363049796631698099797571340004136600365404450362669432377330973157706219263219084367305932428910694707803385663794315712037532671109997907552917934585853286417659905151560963321037829060559817121503093580526217430067745681933461878705259286756188109145146090724419947461859802744973672519043824617396609144689491513579698035656926527402730305697828198983221981489157783386462593823754479877896763579410398857137903018158504180993776722088448331652575269389817903906099799834004373281557463929548577324804679168502580408013193816163934883949351621498018663884894162634986794000941350258508988002684013978498574770673656868287797918290701013105766726496227223420488608294789582517558357671175749761769891002879744126205695546013554205452402547513495909835977979575812751975291847442434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101210690059,3733781910583005487027845075468,33207976841616005435931,16771336546733791791863159814881750127122059810,2828570663971066405,112486027814,101211738663,3733781915305948501027127824936,28558900489821163078034899139007017,28558900489821163059899554081837610,110875087403,94768960044,696976719776319439693567222224401157886512,27747505070471363116819264557584946,3763492480381300689674971222579,637615539443058676635619632851275643603179390440051279,32470107067667943395921,30506011840789485334709264214954579,30506972598331164416485742591906392,3909597323735077465,3723985993964926163634930586203,3909592900726428260,111412286053,3773395996563080669823899800166,696981372966780231897218115857675073884775,3723878398533818623346989601543,5223331519821880265242261633200878355033506357918246179651,2416716486811801264502432109384,350532648966992157237688385733637309835147007520650616899499955061,2228558062140731386156382589815,82218968284568326028752919996924089324231050892170,309521907741522755330184075,2965944666035537369561839267654573945041901371729995238339264386143207,85080571636512317136627024050283910121,78565214213024459643334271034642060226731200091129,2972668251002508283,538817878299644,4100212171066779974075084870654,199492389824156573365310463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1449025232410045076033581522432203728392087872340372299781582208404816007340466048925620964450204091365305300730611505956151172504657219232837214475844847916846528575086349769907812175254907522190126596496983494965208426980281981852795290029204213613653575563516336349723101489282163003028265863336937472631157328422985137402535482560848926626436592575397152998026330058375583197156996293275324577678864146701102310206443789569825064617044800782704701291988740358530794349053551311621128184530753501614529763533803884227311927991491698594711208964235789985090275842941332976697439201310183066086776884658663609740942103452719423236789029004160768599340027791233763322377297037727044095579811698653421427054771111658541061425569268528692600736933553766087817396159409156684903754380249194987346771356410859400335715357258980834319179883127250522416721650441735659167891743250330721689584380360123641317616469703675515677861762000654392490603666474917123368683832881758813772526563140117827351792580369155332159940177037861955394181311043960925720978381424165212536031124017167803604433661368893094799088564184081213671865047888165390543320001895535528770055787470956245499176326005735633424384183400885809684552452288551398062746169571333380949578960904036000012256785756760303329058389874142567430013579878114762923071723499692349725239564420191291862016948689251821621870903186176266284795518488936305591106086383279035591573441852799515156500054929273348884164335213839736534534728026701240220809506249502085658704325878668063149131039336945878267429770604356937120316476611861440956516750094506497476788788324503736782833807287571134645051918092778546296623904287305716194686586220707312743032080151794573599266933179358133204562269404367822599844841910019161077440714865015564204041280479988491187532975905781056799092024603162250761185067387601294627000145255553841159858835324648709909533664177588773860924119204887233602055670166690170984877989222668956920857620911131655710655350944021183602251086684361954332155115743628594378237800839447091718784049043676427687718914217309999734070583967678668854964760327898494877108642711555283401086507763838029301870383084438667682139233997245004129819467790089778839737916264412988459516070966859152493084439431856479698948204401800456929406240761114601879862893528220362334534982961508694347439541173399615264926864806020971045853295447986035120860381304916830067273077662904866708151641301103272262509566096707905388627182687962769024396710758176738155893851165514806452578573366483404533950956091086491803880329219912052988826231204336054102293886940555158980949045917430291590179476757138039849043433854645774942352252965976726281497916385609725206085261257951956754220918118598946551571274018295623107095868958308028259865978025827992005238196983989303932671930759052381158689424993672869423641991604228887835043936659733164691285650421406260020277413634)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535602259293131206185735328814,2468265072335000680,3855294611787322493,114097165440,2828570663970149505,3109858921414632362678894269572,2416686261009979831326678324383,295012731510465797989471393,637613710826493975890714541209487094423493803294397744,295005647204097169408267569,3783299521305122741461758973235,567352831907127,39195907387,319167042423477278177629500,29517817253581004346685,30107896891158669956414,30108185121534821668159,30108185147923100734784,39846372388271364216130,39846372423459494401348,3711348761659151686,3711348765417248072,336089347386791491111818569,336094070185633119124133194,26861305980577678693707,31584104822205959607628,31584104822205691008333,340930363327552033328272718,340930363831959589640279375,27451601799733551109456,32173968282603196323153,32174472690159777060178,32174472690159508329811,353021097515452191935173972,26566410312165588342101,33649960036470056162646,33650104151658132018519,43388579648772437710169,4143711926126646619,43978947499132458472797,43978947525521274410335,3351060798986622305,4215751927441757539,4215778316257695077,120960507811174,129756600833383,129757137704296,402469848454505,411265941476714,398071264023915,402469310535020,411265403557229,27452034198080779261294,391706724319651455163307375,31289353326164871091568,33650680691583862576497,48110946184425621394803,3855534333513405813,4143764709665117559,4143782301851161977,4143782303461774715,48701314078768254817661,4215848693592888703,191337842972032,472847183615361,481643276637570,468448598136195,481643813508484,472846644647301,481642737669510,32174977212080062010759,52243088967314674128265,508035851195786,516831944217995,516832481088908,4215875087778289038,308310029451976447770989967,20771713134087215073809799312283025,4486062474086585746,30992789678531565876379095108883859,38223563444901229499798,8600633093964356975628342196835736,295012731618618168333964697,899405343495578,27747505070471363116819277444060572,101211411869,111411238302,102284432799,3773395991840137655824617051552,5709469936918560072515004891551619684361606561,5709469946223156062821293514314445933764679076,104429884837,609134273762727,101557443197612856434628008,4060585995976298829747195680169,123318403422882315544696237,37635699906033354151343,32027385062549857801649,2416692306082340262381890442674,3050424501049752422387882792371,301058541002038669656855989,459410703171527897864082871,3763492480381300654490598872504,393640733709755,2416744296976998177242364417468,547623098324413,3603196387286095295,275160580959274943604685319674409391553,295005647258146966304593346,251482546378110312668206531,2535609513437948295185249834436,113023686085,3496097431305398786334775842246,468448596137415,2416686261453242209024809801160,2846466286233032137,94766929354,110337496523,102821303756,3793203032468739777818262509005,696982703330798930958641621352487905662414,98526664144,1709724840527343379986451813412339565073879,101553901350693110162789848,3723878398533872666537954481625,4219006047621419924979259282906,3109856503562993133419739551195,297428516934245611226207708,295010370129103360006690270,3733781915305984529824146789855,309521907705489559727773152,110339331553,110874170850,4110115682525797128192438310371,2535609509748563508814213518821,86178108902,696979375635865440794415236090391373354471,890609250473449,2337513710559841927693408277996,301054999245190919690524141,114634298862,309522350427347328759076335,115168024048,101209380337,114632463858,4228957926297193634582754235891,309517775202462680950511092,37783526058004213339638,112486946295,3733781919438559667069225145849,3486308759976618446889656784378,115169596923,20771693319789193640304440762832382,261155133526665655663465983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 236060811728863340548457962473975710389828449050942697710277783800857263418510542740110665299390851084101621144977902150712951164508328682911125134446578961060282359009650733425473696576677167931220080414196603339113630169668131249274366672820293518058792402997905932302199144806670662456715217206980808407284792953689992039286478326434355304115305491993833789702205670983900895865726700601650573483687081911183030734197098583065414492249861718094984123546472279329840492562955515855601802392131796871545100958227739302575723481448694044491976435882096059964365970842894852026790146736657785822007946603581573512402388943266227070931007970818112624080269300516369547673014385112173197249484544708390815639931934601747491128051458495359753703571145031534934540728880200744399022328669392892637668503440648720456411791699982500298910821645243640403442302917214973122976024475365453926740331096423582796892276697342194446972967675729630118353766164013006339828593752639251306037290379966747671044865500206473494995634093519809556187326161382992157219959251791114235276382132604009057846967905991137955444950345073065397879512080312310884148057171174833207834824649371081000687825496046303058302694808415049262424817120379275257939170329354299859815154309468543562061945107223070105672435883536951649562353469970892222681788350219178549560394932469800666127720176144668140410196529838766145963152274014318100502779396264000468638329724920661088129047935677920776039459388335241841083022560732678618860623327775396160902756411502362189041145544475729037983026504276577305435113951134409812197339484208522572612858827409199384861038700945704375174624030977102982919337175101546870958528435190212825733269208607625359409898184271934447776751923286850863603571624058417223070385951476108875789688520169360899478260117140285876480623496744595996923630616468862065194898280231439843533425064298091415556395991220977257268925383830570530414012610523631990495985498977881092562142564710260354569374532311535649147188780210897668925135313107275221727636568399756821087238301605288660247554727307232920318493446176910793015376073609117712136816827497167542273044431226941319147729322221609942992294067032093746606481659509921465476197621046930471606817566042531445420013467422221322887452230924464034272930786727013618258507605437164425114433898935393271963626258790442115144752135572414045998016345963710192895437236308003997518594135805520150657116252856875390387001406979545583277929210773336238533405350984262738374769103935770435436783437026096391591548585100736489805551818549921470463832404270954446001377508563210620413089998022799190731326956471264744225380813932548860126283742699369627542578623099824977180478799903057405016919260767381859001910603633937208949290289825444867001157275037059605596671733016732120850764049593304983864841199065825501404105775930404836377095099293893251685757734736121649897520560242896782153225409053352995087647525226887131469159393908621470049647967002035592944874451096074826268578006180501237737585344794664452882942787930448733678813329922977151721318323523954991211675874971560535400199848180576520378955773054402245541138037896088578604189512886173342440373606674617268567003540876583463552167871474057905532456146791629212654912700844071417414147706332634277027923863164593989341691809583436719573797326841)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [113021457920,102284039681,309522350427347328489657858,3783299521305122741461758973443,3783298311640982981925327017476,2416724951801295813707712206343,3837500125806204424,167502200840368185860295686196086314507,2900663432448316941,233964330687431858985564340726730331665,77831965416837637632694403198294659937823380542996,2466273990020326953752115189270,298635670749404501880968727,20771653708129330552812377542399512,268413411711560619584591387,1916613864160979947011366254238125171447328,233956541588431926896805751359567566373,302259202013680962824377894,308312096280054001072412201,4575870552166602282,2139414292858685480646556489265,2139403405146746744934171711028,3289488712828334049208834997239720962983582796959073389161843452876349,31732021037371931006527,36750112053307322603073,295011697808224134318659138,30506001942105612290022095569294915,110876399172,82955900485,631625222361371146222838969051248666744391,92084541009,113022506589,91545835102,3377211657200935615718815569522,3909566521305732727,91547014776,4159589762029295949455062079097,4149686241715012907255869085306,79295429557859628966097119335723319337217660688000,86177126105,3909566521306519258,13738353512688271525866665707454544426954266336,94768895713,309522350517476503427225314,353934872533978294441132592318209526732518,3397047716182198003410454320871,601682327697342531140574321470814820171656700036257533,4119943040070686553389336106750,86177912575,115169990400,91546621697,3060328025496574568637892531970,631622565933907760608991022519300987164419,353934872533978300488418363833534709896976,111948764961,101211346722,144237546432354804448836842632457623344,265995560126506514535552817,309521021829358088429115206,265995560072399538472228679,1593980960057448646214834577728790027671565235621200041902,2709777444828832029030260565108950610275306080823934090833436374079426,2139403403818473021456029718472,37164880838583079652306748933268352626583803806110924912596953,111946930138,2149306924869202491183758710760,3060299007143878265344639768553,20528264756611389824956225522440175,3060266366442401038075685771250,353934872533978300488418363833534709897203,1176144145753431295097907438469287382358009,265992165457033452986570751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 364365657430366182075918645445179663656772535879342672225560326408518430212056043463908260767699118126239788829303096311872986648302083041517154901569024644315085256969673571853774593499520550994907681469957357055287333798635573177218459071216569120422711873824633006259399294866981410787335660956698308392502882829087414933254846826692624647729399542388769623712376955703234263963422679905346085362777699696449774083183707048895055966510325801315382070089071179709695489953665021510797753956552243630298554758513135651203077542293291314838554146084806642807991808524129630726029513903907643273739913081291057635409551541515108638046164653697315220040899127289759895555253595828722040469387242823520503176941853953482587736309624798077336449730439687219099195513666904916660390792873744935851715045466143985892367074128716550431180792610285357527422936239622649781391191505085555369226080967005968446328235863231404144077313456956449919545403918316639417089549004730318405873053390622765926405212055016234481059451791149792628312976851431063292143576267743904990630375315431378637637372781497350676964319170884725957381925958502908450358675876530911209213273560958140985461308947987659253431481175009421587231011979977285501441860554763424127838487597682778548002850430189181720220615031412889839249176387800028557469843527154434024771763886735760252329472188405811150524064163244086403171244451898323644534887762602846349012939277621048373870151257094829855732245047538886386381537236903955453579187394675008531990090960931722157572770382198566155514850162411150817440378721008913883739036151729623913115735985784296391757386398555159709848057955762619385878107853534076916191766385755874899233538402281649622115845695757615120501931441702219758204937780284869260310491220577352763482467136190948407234708687641661568297926781437987891691027976136325927411068195352331059863036048770656768414622347835199343590409714421308222873103983897808468001711636012213302727224901758906230197780052927041622456846789687001516852262407640119863633945482935106879977842069893421494247475053363759394823457080966604682046408467998266397459557008816626857094145395005165697500373098098255003508721675557403194589423970485793030832632320928675028344532406036651846475493508513191774936887367110124904798292133775734185809863885591552377057199037355473558720078580229518398607850576112351336239236869010576525899383121813315943829639818938013340939276123207948752489531719299376942099125273420122873364587919950059590974665632543253907548225547639335172114126315446830832536043900188771011248111682174269667107318083725400977921103227295157606259505241015969665171818513961540924724370285485144210770272913713493300008789203642235698424286576605681013504828532249268259018660260237267535750327569391793487182113415940654409361009194082072304027811194612838267290295944489150602210911792366017364868187242928620990534545795942110391808940394399748843803293688927049513568606)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2812787166335804414872466626571,279293744178296237845059597,2505885650621626557101383456783,5296846404433568493204323799737378996062195587129178200113,228895150258435636783278465192730588412370850264305261815526352469566412953654,13660991532012008370459342063903410352254512135234915556874094951987789918267620333624,631607277945756658586032075470479326582849,111947716674,115708041283,116243077188,2505891695250724603868640057416,680641835962463888170527536750125757372490,3441099793833465932,543216461879373,268413411801764561581709390,268413411711560621195204687,305890702523649436389349456,305891440393412384771414097,413470488450011326327756884,149212271293341977568314059506178918932630845332743598894998529705230390311233559311292509,109623774223334560447381530038862949163115940812898,8252261282886287276507223184809800085038667880,3783299521305050677269577537641,538817878431850,2139417920077911419181570365549,2139414284149948771611616122990,680629206267975747251247172039073990056059,1911605516941763354196465293438,261159414072083252744460415,309522645665377284733540480,2912019825740554068706831653769828015890016069532215953535901232404615,12750254329280376557532885259028829480195490779424492028212616628848091323709700577450,301054999245184305975662763,538809288497324,680641836124752875560683749268301346642093,301056917436268435808065711,27499590795084832010215737145301486727660218081479256357472516230315645119,696981374102783336583550101968687838140611,3367343204000553657863777163461,4053725690921359558,525612734585032,353934872533978300488418363833534709897418,101210298571,3060342537476908858991554861260,696978715159825763332973810843096483240141,80426164181598482944800659010314967247,3377255187533966189574521362641,1225163413347464398971616966073839002458330,2139419128709628192471013136605,3733769825604958437173826885854,3367337156567550485514051786983,2505891693922505007149987010793,2466237717226872897385677887744,642530211840993306454961979872010243283203,143573906237714960561152654918059432222,646595003361893743310037553986512477655511028644583713,246848384050243507700222843745708284908698813914523447430085777902,483842286351015266005132926611227703467366861554229256168890579349639750989962728245357347273892772321791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 67212990100036200668346708354076106852382478939835157412922219566788821490041990117950503277486833728074890732815311035696753331797039486110661713692076988730273140656017317342648398685759409268630248295538339327062214097680313325289677290045765507616586288028051325195523968197925479128254742609755748656817580700577468980318796103780917955979405053420331567394211557835547322625932543572955975792115479289890481047683819363533518680100863863076319943499282324571046264262640857152560173707336046327880483662632633628463203013681973936414325295420302809002346638276420220128908766247447512634310470903493049377631788271995661794519567550202808167967985671861048565277723086910395431238064010363883798797201803809488677348448639828960214241445996764186821929882619715163817055787539710458568646402968664787506378070622854367723504896760258225155919300290920013237891121827560808391097996539012020170000825257925927662095661143407229143335025501203278299331292484362189853342714870580973749869777561155141011043908387023100902520575067528284096175805075159607596575408765742072041718329455889353490175200357539413488309321111025363600016015490453000000484169720969578473335456080084240876442373539210501319973522201588606010856652573069026874079515007351167036321218848851276240708010935211184081354658390899361877023699912683735604544619471159869936321124242375105178867907716955946582193612455224154616621213409947451369244941844088872297391948076422577949388063103347070739478096909894951398084895318107425770384771909117646683809020338451036396859592246207686878152862299234463788008519230012919473223139222730294831015831138759242715219557785393759523227749913926479725935215820583049375798791072327023085923483403958252934695477523158872505500544101327014155466964717389574258400190215488457572476667504159957657314712781779274573904046221700493517862829666288918913533422232037177706560022520748437663576598159658576814548811188503156384849972319098481546166535849172866075886372197450618283820072308521594972968120421673278661671383624266725698730353455145604135264102399745496587388758223895057429491764538493478941187372399605508456246386018522951962191664320102674458400422418111228306660453958189600160370628378099850313864071353545359549496797661508389841150820431877836241820424169984629303673192828492444492312422295276861311413016729170609995913114243605317029711754976756069398691011499510744608770874794409746373056224551154261178679258942996698910973222065350728725452481418439466779134992670515774622811593269448778345080726807757706161721699415349871751174091951159105845185533367449120189781154212460561215122238103093053881205719211916228413849022415885835976406423495084512722765672564082789910321970599048517566464892972364035708373513766695088287809825853799510687000054118545612924230867532399788734994001420759714699827452999206104671940703929916227126685519616856325844200651243132491943921521401532068)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22700452062601376977466362105709161288434069486467927794424522,309521760167592162865584844,2828601454055201492,2079929089491877701312470162135,2047364698541441415170121905175157940034265,16772011605798784251467474087245308204904225498,205375542995765538274715654144714742497,13738402495404286789200062148796603257789749986,26043881727981985266321210938628841,3060342529211794655077980969706,393664624466667,3367337155829644656380692011756,833110269578391772929954159675546270046968,528174731168527041710248818772874065484538,103776251332241759998686127121452082000767243131648,372358007887384040822151938,5296942208058281919599348197485288689828912557129212500742,5272242668160573834357374906145227497886296181971435789067,411048357058066173695499025,541817028067575086579138669138916268945337995070151447,2047372673909416101696358834950747172674330,3387150240349438969606266395420,5517537739324442155184104236842993138217810608328110644023,516220180421524912612186937,188757839645142328804581019277699980090,1916638458125018507984374061391177277512532,4904347943860336121478986402274345867585232181860319501149,42789262097150500119826791773051450573668925233111096250211171,2170527499036589814467901999703596968978680904408765010178634190035820,94767061869,2822658046391944656296631868270,696962762638974782824964164994150900833135,193606796690932875859245740360893864447503449438623805483759316435396616035303,643586867839881207884176759147439577497997100328819699,44999464092743781906678129336638431122951298155587550637857791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 134566772799486110936092301091476792716515110571089521103260408526004065669204890527024895895512239745104766593623450537755411787556469828941036864757914976327514844026104032889250030661699692984919700720247556923266023598657747062160389977833077602178171324655840557293451319520515922860845868299879075215759920805748591984401749064414150071510262563311306998995558230673288514426944871260439098561366264914951475523468430598126276129420310238750953500710751190568601644764302628255743930866459626778782390771577954843808906542905322921748847599311992263922747663127250209895839676075803870932661828815086321955461048108392652093508375786725606419472781832788740307536297215299732012657365819540550285974721233966497506367139605145623055848545738439844255165913093566093889977060020885816678957694706513548306735555001363512150674786236031470105832739430551855739184786409094679385379397500247323783937643355706177566834723916887402524939721670300908845859181204278875059689300088829413837135424258986827257531204338561491894529764321402893002249363914637726191138846209663874230318358112929591155279263977337571753520669028045990817262266237318210971137482125031809838504977630458645893824468880545962445724610102656553684759886987175325402172271909747773349529601824329365599799064861940815373366574690926610970158122809263790112957140856430947760878814151502888153081960575033340318735339964585630500584481676573672163113709988329864685017436781846474530163995247299306049961654128906794702610574408412077677718549381305737081887576531392074422466140106926151085392675562144756109477039469169572665792756187363754256255501334732005262103895753872537719458316807086584450974794012865068430151893455981462442248233454995388295343688346602251100641168858297872836232132366514424591497015414113541910122180756063090984639682354200304469198500639369807481234626499154997670551117188022939611218159400498445441983873121721158035874073332241555022052861173101134594627988268618208850052608735480003385262725592578815573877185238673010471631508621521827768342083236264974264740017450793133787108733133252332651337247735805988791299747847669610629647438383150342226600984192628377739718428702317252544958534315105577096677090710003934239901072157289693803487952317435446283113911876057158438124350663171980472693855675422613041255353724366346211416204623608698107944285754491538958938142497083961084208820508287332565784276890698718427381926445210880293110360410709989107284717596930447653854619770332598052483685172863532024701688754839441082666327841336820577949821514587992805640598692151510768914945068118777827966854192485585692318021870522865741216986827945833730441032120536510598899446753336560106366693070517948733175048327413299798456212019169224344700869082338205777242773866287648360737752744730820439913249441604511857646589)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2812866946585407775224814246971,27585225974511820179247453560249404,115170384957,44214617548532536998367958494418294905372731022408,3981650504697388106,3723869932510838033847187840076,43204940494870398008804077117526121552,84567301204,116241898581,4053699299419364447,195422674570613210536868808888359857923061295336973417285954801392654553062512,110873255025,77050322034,511825890785323432706120571497694991096949,43391765781041312338456198232527255566855439065396048174914697,305885389230775280165592203,297872083170281622079989796100977014552342254978005014142578367657,3733781915305984538622387297450,5296942208059664631142525230886770244399592139269375761593,18554916981897254793004451798469615983517801658,18376511022304555741844574881851185563831671997,23855266412467221066725335581225770402451730353213777226279176359222058178,309521760131528172884663501,2466271568035752169513573981391,3377255183991795019451439520976,85078462236196931347891602451451223252,251784897722207125826687751293380336502892109134737082011797855634,20852753571901070914125107869457811,10973191800430587562507917664693492260855815573,673538885160910845210970912489533541127965465553018274,4159745713460026236618599177645,4149842193145743194419406183854,880106478476145503948576496594094844346360031779971426659084265277632224026763542786294029787,39881383658228796870685496806610443741,128624811605354984672544481781511967047814637559263,90989450110206613217050088868615731601390410079719,4110115687248740142191721061865,11106990824445363494671626174796391288413036012,33588541916203553834712629387075057,9655298583894582734454872869576180,30505942512520507894589773817060853,547622561390070,2608789465305228087470174447733759212196828901413044572463431934992482818373721599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12355026591124701416916687529501930233420661198438022385548075679413645630491729051339349898495766385097943990659346629627854663347000041785824827883258089521896916254210775956976736423278327278343352354038142116561907969181428264112479245529895301074606632516535319773866651523520437311513157329829327758669098426459311886974171064981302199055951123156566380686537872167845053874361992672102206034595385310868961850826241227832336931449611145238280510808827234798977413151561244307010654254507966671888625192103434099756798630126554550949273080664889547314297470217944291994669982821801971034263277245177563162917383911999576839737083385656113031547874344163707834802751978775357772912942176119235051468205317221778179025972737605491201824347419583683191306208161862704896024931647146295385758385796067008829275447967960768181426380351207057981622106844937578708951082340402974659476197264391325802293744226767766987047387258872489802563464877148440492345819106252064694582208685813200624206813482981281073152196479817264712494073959890243042539693576134658903852805548333197780052572338099965557412009664179443797456224668187395794500143104795131369454373234336667780777992767254242920104493517792187926573730460856311921831585743728164387781409637930611369470807484902417551345339212642376111519700659921445038419903539324965034808368005990381044896505806206228103033513333550693456410444813033109078613582458720385592036038499372712826573491980291325516311567833651023091906124683162861741522011879249913421877227729449204204979356773904377066209541333622164115814167531093083891869938969439701195902220020206429914050060372375114312479876142806114449356623781921470267037340323465595221038983906379915456408116689564522627394277107182010251185650191778013024377987601354916642270023197197341954110185231232327505312819485429580801654589772563677139170510618788351329322432972630898200935090003250370991966757860708880185638013975673186512455170880323628270361774917070136653495667065485394193635548851477450483175685432377706053078330275162191784733339329199160903625355830504583667214530928256395285770516047832399470960617699437023669741121113116877488965407021448260092725347306822273794037084490969373758048587135243904070601218203271548112338554922531104036891938063590727475820837636433687773548569914099628542986356181798539338468322915206726122547452624861761172089319207059954322537569096212194833886080408546833194820136841420565285150494391787362689863013446887579246959099298403990801074644812699263453203818868567036544614748577859195661552589750707970843371845275391584240714052646878057287330776002276627263969168259668509252061054251854405335783787265684486405866066840530371165713644107161998514942119312649198450454100138000461128205186332979571918455745407102073590959748174857714869972875337812055652527677370005098171840271486973)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2466273985887391398776219409943,305894982708713084797328920,85078462236202976420017857306657693209,13114608503522656579793253793370623262490122107650253762563688904758263942704401882754,43204940494870398008804077117526122116,24849198876511748559964139370089557074563813396057569424043364180115988110,409776839759383295147562892951980947859595489009585423777603395222,54445262705409086456897891531204324361722015391395,245199664832196066754181695159491762881184303370013496367290654372,30505942512520507606339600282033829,338262000123869105508492368445735945454308313782689450,18256308063624138000538945099701934,229723652836768019916857009,388074043542374220093333170,82219102192493999659364072259911539739536486702784,18554916967939630531829125529330108263934959300,9635081746327066922024047902713458559727836874,16771336546734197440055232848290229072147783382,64474698045630343616505211177727827784,64474454488311732681366376610561138514,107434872860857602701639371836812190770645385029467455772822346119606015943529463237975944,6106150742760051676470359891590722543124451744311033339786,61523636466793884953323114829392132682309899784129449258376795785379354281242170164730980329064898549,3289468965166634491901171447592962405625600937380770193495984922042366,2525703575124884535462131933183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4469720401436775421142263620160865664584881947239080221952747621023382541827175157510935886740601884928861675761335799550740860193376430439148847528435068795465977422172098408785555744849005303847474654137967061719494267018547155730531969428847718275574494213289761761813161996965244790251982080643296796617012453612135039532191769866244524298738116022923823397670852374443141415725547377041228492019451488328869683197578274777993771694698113147660625573635660283921220769176555255411027544824923371155539870557908800903372923226720417145008038190117076735148477067375644843987390195338633907830400547641388121132180344647206466635064601264095429625590918040433178963314474919881770977662444081808255669770740842036234722200710283241227473204958657565654181173801711243512626393558400874903698073138974643298027369969557759303666583780378080916455105978257379904125709389320186366843775639729455029375134638588198930383907421170602076300379390934953120767829645213862273153576111913197955210016554757944300893757902873150461182846441689657394619762323405757071060372240165976739243216794573950533421503748034167208013409431787094567134261982063771377172818383277483105924270795586564013934088520297975471102633277364979191911009462049976923519105608667903159110005785660176097726679280031581672074959674813568140642788195492239588986432446245456974332288125408675199017742599361207182406158391098005149121753469754568264078590336401051512525078372263431897068682456044607094675131317579366725938601670430493280256134715485070988563103920794336061274078103370049417122387718201787008699215349853452810942396180797568459747475013451317644973797186144639454666577428706913695589566011997363499069584418546377617020954243821518720308658688123070796262265052266105609910171454740613009015578596075210558114325153937404379993307339963011990365362119907450005157017553977670657069588282206758624369070382005361149376541438258594534289607302588276100610627385421436025972903192290161106025056645969885938144897415127178615216164061670948002794972421621562370348856042107809228907746521872252201884630248888150773620247052892965084792876756557985783871478436347445652287399184523832660532738001109606478410159904200746240301258042527394477589803663801133464972836690472756858063367581068410084684926856329878174357459262246448378365930312097044833801366390436209061805173538118015089373821919054743218747411395234689047216689479058843580138409053611151001709700719785005071071203178165337507358230740695828872618070913628119902938481414196569949254033150644686454095250270043945241168066023275395756973862161218241900577182072836083969685294249457389607687379817479705373953485119240531139370330896202940986251581205547539603212558398618611359056595391105080962437886262444449122835506842119744434871567603154276956042103170736453919074536809348604773024)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36601799413621196595231,5397308512775579376821839516798633331923755042,28162482013108698515685057685670631496924643889659468424120655506194276396,295009779743183624014012462,102285090863,309522645737434879845343285,4659349222482405841878995555032263821485009273547380891711,116241768512,3377206820907361338047855206466,13114608503522656593273227126945943159823629651160069099382261116028550183256207007937,308309292032646041167405251,5665048123586844494890238071919667468988719302,393664624664775,2079920626715974224237244031178,305885979526585640750293195,13660991552820497266566389552453694426795263063177570341676709500619141260125405585648,1393962083753946938481796895512651570553073,1176158769371003172779210944451659017789687,17526111601279579430322238547599611,5709649615979126968417919646865414046215708924,7209832271674580346489691377572679599692325235988882968822320983369691636810620893708367734022573,37280178307149788984532404557187567753593945974201165445085566335752047831155156429480302763952297374807115571709,90989450219092318252605790114868131386447977193983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3414284417851664780221668928624421322276182816475902048111726398864028680842458606727292497596856583903933697498769430868429448559572145175110748819125832630707832442093562434341788115310131308842333345925267488807001088431575376454321345975700186604719562517318805986802484014273844980259324595102459991105862856389797976154239922116360943909575472689043715555375250454662710414947004133952194786211465161331835091326230256313248929193829171713815319384606338819416206753724146589504413114308340733360593913305404590939931947979183836394445382497507802831481379410763124528213429457584787842716054403568730048986688987177360201276808890739586475835884580764683788302410274816937370037569729613627208108181578270521603123154224785802965482208515776953414073585691873705631412041150132978096372079453416505857894700717166162873370213812079893499596466413057377345797350682479454344148251573282655234587733692091010288929349527302320782617629616105318340886472744923720663899216096741913426447305328138686876235282701586778598507606572294725549453043374835966685612026629259257039255088321859728214222277090771508100150126022947508704837746394041891733033954392304305530220024580070931216266610214553090403741159871874580151675916772897938510943162080441148657621514145340349008320709488598974184907938134689211548790913840243567288061880133755291879084172392193086558921428750391671011268135881637735194631758541015343997105356188430851005335219880279299149095577462042294708985006965015147213900413352798326536547415111594119497681300922776202742280731852234354277572710059646926461857289038384092530107992086314740419804971757090524006173803165980686247905021527669514371701138765577404292747903176136188675051214139767279673418424225321023685304167007514479116221799471850095644517385088655522376252681737124932426232796615117537601041429861963425446185701733659477103694432093790952075149242371907023424140942947534861645678780413907012369703008383501743500097709914134986988820390201043931448788575572059981699535575993877401497774528486997626933742251596035426556175395749406514150774187612268363456991840408854092744777883104450901184316082321007535075722725884377218640672480937531481613625353319597432478005973941060810285890389471176617473812322315614571851408627451169420757523166053854937522536401878630399853358711661843470207119812355097997798587831323166188697025322746318237612044425132679213819932091950447611929506989717540229743282985870790544384807382439068585420716434740810990602161159497500266094260477109790745588817044722524458629777753725699409748332894622813063858040936873263878700419621601563173217171032705337958886738093247687276046333957143381519270379582598640425953998348843615749627154963970489573038320497148362785686771271516013143882160971730182288767016777127548759308580696193515870225509)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [85075865770822368599975559560033870476,85078462236198140273711217080625930893,89160878097989621955873722949993244981464033010389,4110115690790947402684741460695,268405146561409287078224701,327668424647487,670544265361885827702475526467159273809818507465335631,85080409288095339661941498308821918544,2898441115102744021434404344698356005700980969324649378061059853820765,4053730089504809822,10385792148216774822712206363861859,15255065550300759433314986623613685945437201257,2416681425749963759310915150699,2139419128709610178057739707245,111409931118,80425352865410923026498103261363053425,102681597018764892668892988883378876855114051232645,83083808856980755362601536536185283462,82219102154352463607275593171070841758973279478669,309522350427347328490185614,1225160094902656701037130306925262658478996,305885979526554850129716117,203564637182889454096506513596184399856542192232543606862864616456636563071918,2812866964737057993547611251631,646599387956014178607503746195984622635181654176834480,730408836828167566109301967579933023911963176477008821,30505982130228542017157719531496376,3783299521305176830838654837689,1667599697114666226087552364974254899824361517874873721246856528350460727406142427,673538884848477163268113016315054440083053513666077663,58492928645972421558100986090490569696,2535602259293131199588933608417,33207760572051096216548,7510209526156662843408256358468332156788079554787462901254065050155684924588925234313747541664767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27984256040516141923636909002888778519521269292426619238766368220575923289414142553367045948311730599284071120651359936570907562521380223980500389634749002978889591849052073371042920108917245573227068669598138470688709110736201625045362802248548208346050303954993845074775582401243418201948838050932118532262136516943570971668485263003701442133127565914329026088786149586003473392712516612700974504908337039007288280301265760437151519123717042258991796947268523775924383467016804568785850802254531722137721810147635661841219637960662698654249868092794491368093876482612086897844791673636352464687466292059482288606405537705652265069096836524338092716505351507055619573744720824475200768189024013956610889080547314899132025945788932138500761744157510446531602060542606272857245664838706362046294200848890984773322612587437420227966941909061898290995486278937548818014206801598092091822900322532690962956353374147626217679934051633884548438080848748621978513485284151004533943206085170022797744157428440411961073992320256776857736423804472974668904220251083523635606319374236442643637861966954632276747214018300821226468384874932496621070061776235373759168114810166484085461564946207495537139684687685523129746835013027021746234434221372724078984123900077132880031779497169962573611641142285400156027885730309857697702104224662295300025356923013913343296525786061867081738327054524842186949149339431026443116701439330301042414985290891207568189805586175778472921650420550901228100160934246218704364038009598248741808399329493891160888306858897998847807113215407347368594415241218746336095720319802054843260045377666260730720935733903837040638926701628743430843556388956537588665443221357530050981593867484747621977981645006723232424267665242984399440385969139229505794545020198361010234674719888416504098930664844572525652710134081389301840864731903782639461625156796985251767290263497644855723952489312896593884138117396343508801938628186103259518144529680331775513828319911350880729687169023566221036490388836195583630320286367738148561455572303909477576090218121651959742706722157252490378836463543725630019292990162007229190669615761594353781389124318730590984730396301884923390628963244606612068200867471398662594435473892883944505620502006238823374568605408925467878792644194087550009197795739477169806827219386206112572751816598243928295302013466086266966175949121869140556525087419701110194677062983001213775227197710531699925257407391795188442785491138689029974007023494077284076264793293445044085594578751315284723133560843135562644151978377093872629222363416614899080185728404108195293855246524571576834668994606392811759539319279993579856741286985969749075036219887445325136017617727829870317525394762760826278733952473368003290109474188718130605932888881643883714912057379171410149439174444514160501769613042634560101476930015441323282693705053929363157)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1667601506366074039126439433590794457009595285210462646240222139628211615304393735,13660976718762904012338095252129241052375097693782047988834385072033418552335243977851,301054408372735064688075901,455773889440793453876880511,658851136975565636971691910924628455466128,23043313114142156444537213973570706,116242687123,670522342837325863494088473302210593112620138337019034,745374613014534941810648170234915868626274794756678834,113020544182,195421348626461922471651724448322289069201185098368776560554494677488218023216,23854538497196610249522007987429031240571861293029715637131552220801836458,670524169714372527787350225800709424918298238392870315,854888341061520011152530276493108466820529,528176061775805916302382170417901932783027,229719520333741153487627700,2505856629907692962595205686709,2178993308330280545306609067446,2440138485646239925013252028861371861309494568558572289320499582477759,7003277990314707720658174286629980752826738127,3496049064678757844438171133392,64474616915991932551652431732943758815,628619994813569410913279474578122854447455074192598497,2783002856490740222604595635683,696978715159706898119611463301403809293803,61149356139072222536005628371969385964,35274264416836689208813,15543196623102689220971026620827646478894138187886662353043029550524748254246672410109,272041222278098446022911487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2424817964240162482397482959239834319481569490746779785611725187074056155139124105975240709058398535906923724770438304225726550670759934706210891391455215901907528275694250417278812894534152103923057800774096241391040628837540290419099823663933607173390561253780126492691151195006637167800140034503720007846150546398373151370334503377492441367209841632479139091278295505103105249366774914355984483182882376464472074703856016315582113783592196524119102671413031178325561486148431987210638770979311020193243763306539953734322512368704792203871266948297114356127908865263928601172249536537663627982295230088437695477594198069214285349612130546246063632431958671009780955846343486865354049469828574119753078678854302782297642389398058708687648359395432490656333405780062468308189706460509953760324523250327631112719415608164958144362496523912985943902162907251815529191016621494986352735041314483490994763266458128284008355921711722837346755721577203430833883134720000429387328485612638612413586549700093809220016630109371408085927156783403972541746764338767929294834624747686759899176056315595182305879319673581198970968878950862118593110141676779319882703632135811126668150492614655492576414654524126121245581807482568636991368291704849855372902927016537775249569000836964857937125469802406069064633181004295795590796419891028108059781054171055221582551886867381875790477833710596345333739050423766954425706251581913754421039849023437396326333669736613846346269934475283275889569386194516736818944539431496482737990553640562655221668655066512912242444855685039884462212718423793401795755652377523665647216425982861556449565330945428768193531103926845134857488249352261086803173955003067361632493892738084046687729598482280314385285066427070979873327099179067402683250805784422680183546588911215825904255150663310911267189876085356982487154283585117102666456664176711910895032204681596544407322783354091195113994667468369891229031557788255867295243843709320005749001029265838137473836133105847355503227001681913298874939288436136595292540704944808240089390287052561177760042734196903507196794104103316297394412274512969453335337363630780741381315939519875548082415611982989555039634932425462610594564846175246702750142783662451354791988872557790876512240327422527677972244341510413604196706391469205510510133148184864493828290789227723567284998075346600424030106661711709461206716107360806476058435172275623320923433018830968077641420278657684333534205738083939679981632682162714016041437058276088556754686250688079228288119596830474252035566382994632194110701158062807405699234209452332342956390500746069820927688484352589630254746022265505859679567215342095621575929391990149229971779364967415857413564282557476046236072668367945306683048144651187350554727734675241773210200176484967334372419943556664323708129007053456218002180949416132)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3356883641777261672922963161965269869012068519398712065230226214757891,165506411576917374084186690055894607367,2505891698054791874441326798344,115168159241,3763492480381408725488492258827,1845466298612598878233829429938994526650130828138227980659335706490741618779760160,5517624559100597844890418671166643060465605483472284689958,13660880339036502206249502024980799000882535913333968144596352517508835737107538781814,13053796310215961871587170179098449342556783776130174544205161139465428147980911126238,696978715159736631650144885105955707692768,5397411966592114127473592854693651684113655521,2967264594893384875254834011742410495883514442369991157493,2783000438343953083767235946232,224372021893881589261453677409097783875542821990774712380320089458839351076673,5296942204769813923716389674084467885874355675475735095109,696978713618332922894503631139159767918416,295010370147111160102135646,6106135768211643823853152101976779870358346291027909158777,2783043960411833435905317676924,1355848462382493110697730643467762588067713,6735440344950095704120754345989553524583311237,1845458155434591716941946348541001648242535141726982955572748927408667482227353487,2103122688421800147491727399631276900828685208859702489868503351470024,912699551420466874478575948018419267799909054824187561900137082003399600155777212069010089969,9244650701963914924095991016802366087800684853369447786495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 444216863443380488000956573859102358730667310095898329620092959296117565572372721818972789526609778242360278200355312704371047901797060569038527803159781558175337954838071549854246759028711614637749160002122695458408193214682303127401425690161816031029211684476461947872615111346275340897745912010626728835870869891757732219138588851716971587512602912816233761519490065990855428605284377419788749370889404424341341227809775227448350422278324844164405432334263945855010648076941947823281061381712580532564321644308756389514991865150264411461957830697474237310409727525507402651319716644641262614689991478540551274592013411858595806783295481265167960870127164564193760270779445705243360290654971671392170643691150510501542456454328472117606573919571878724617481043684381919422975215746384472636937931031183976224562745071639605152185218734233727296074282864068487533300273136761288487067392810949480058134021673813774352084425979358621338356038054671147336968142942078679790595901536563195619155253030274350345744422346235995243413675263362286839054861399201832722083312507337325464978395952302822974554316088236715524422896697379556254161440903549501781163673690318457279708034520312619992597845836463956703145886874694077610055734522974909839862740828087777474365639412148088445492882184108821525321526412691522914212281238234383871015790001288967074305334851462721371356863655760408806873854848359241828473833205623518638685583964523784743639662444858149396869457500472900140493760519739733112278912935325707421523087849673701096883199821432132585842957859360366303598907894271259065483672970343906572219106406024848291098519210287680853831845332657528934764720399574971978829249141630011945487327531717835149707497617708075372066333871120522361963582180169144243197686772759907875677994162351919676590287803908701158518643219810358270795811700854323278050702993851644747509190814703946885768970312521547315020976591827688918144985425109128636411253313906585226788837114235043995328084553410489088878898781322166721476026272445182456202313965270156245859180447374808496055694050422369782257034496157862856743739620782713555626085656988915764418106149044222060510320953367168764771564761772791715268949382578161546418769335089388919788175701599535305208275084122015081202351371767962418469475135111959901289291943911699055246527941240628803694815578520714662251602041562004715968812175322846471776039246404627983907692027716150222540300565911345584416426282014377488136583145976889358902710511085417356713954063387347228214567251475138379528049502842585597807978977234088172764253503300382672412120057155675062803431723176877533730193296443357209285832830638931120109480382804753115868320078144869146361859348957160575339219633905936747014801718296636799938276387711502005167842950341790908491707037910166722313688589313420496449279282943989)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [22700452062601376977466362105709240533521692799362919460677798,12668217218895977696164887063205692574668302508,246855415556812377859345996966392757104676124563807045338611984572,2822658041669001642297349122237,5272233687963763423402454316694467913367372061165629089984,28558900526089675608296515823446229,28558890615315806407566541582215382,5223298595843566909157872245292767410844890266669100181719,153468778915926692635164436993195413394882715592939,104450083465459414244252608600304461043062067526169774686914971752903275183186326810143012,37783417958417406109990,45198099753389030289984308064023094651805883592846432541223226,189993594551315677722098630410683007998262571731115986576637101931976762730850,696978715159825771800767841024046118480227,1203380024952541197647945583918601238227304,1148890979368570627246405889747279896258927,42186513199007738012716960768879830610330741637820003434244466,2912005018008201776932253202190203620848258255045207551033461784750481,19658330649767849610195000781481285019622334354791263547312040068925139350,80426164181598483535150519161618835863,42185973751597887160077751101282834089289264968882945262234008,258374349217103783254798939010337116233095814288397955790747085223,409774025950262103470565507427768433128546149896402055538980563383,6106135773692274974727086013014491223401948472205699066304,3356868831231688735238457480320697163241145911187006631604207821138386,27389041435034456688227966939556824530609971208568813818200650338265246207]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4882127585022966185201470379410298579784760052005532449975577602519037947487480764229877325345338947672211500489678496317746929019845847401624500077093243694100633429039822429371055237706935715368084575498467584358384850623812029794318820677548524505520075180325494074103828884100417602594242639889602247129582387441847601007193040176143586843961737053362578024955269390731721372322225584243337567359631196811276933054851301078544384865007090280007963519726907789127765848155220145968626407492341533850723941972417301729643373111830927443336568165981697140541308456579282814112087003515871306612569564467591183408888148502770822428548517897955458380216588362536903291131347488374045902041011461062093339834252772207915392116893775964863228574350194600371722810862727412782760146401110344000396357943209239416429264962735997861425410560153233684629038608780683505598280061116276267673765298045105920349746151475056699572304626337625030788391242439951910638144272235239051459789870027842902556237693695594211780104239327174292347350524542666526949622840679277957742441292855288967397286238571560459775583181779129288865986710182391082324521622734562076448713893777401962386635915242018981596057869473363327154793629486285128740005588239349716030745682431911628532356328474367601756852234154978677091724172061857920504041224654168221973142317382213091043019983413132604942553673714959370238803314075503782197059780841273856832006231323508998612944441626706328491922484318352682567480413970715447647523849713676689328876698314779418744694787907531170068540063449653905413360679710017438750418482190796576424744612975837607549221565967973385310402263722594446638782878738358942540918065039260400371406073821904060616578642282881930476140901359009593115920798296508610421044207429042534617336609441902270169046204535819501204547519946588684541809226585638308591601575900476939963440349964674841909429102117807066369476321864496080200902001729688337575611672937415123725521712577568313863353447907943523585325048605733590634109506643860430898762794690160989308919231273741408575193396524831493667521254336205893560904136522991206501753567217920794011346039083987615046509153214671925457785203100449132024374294353076112418269053479284138170671767182540213797906598732554198640855597992819030602295754686693364785171126435747068267182277083719756523290409661977998441532214783084533187242258113895455907570181090092695756272027777448489512351695333983711614815033602026013277144749094287313577908800534676754701630608104226592129378960089919161035696442414810151616846395050123227094001692456316125798229426717386780951788968077491847408769649950655663438079410710290223498217721317195272771991850580309394445805068977211193125647281595223067489415656760787309226221564906848886651714309942288163952892932851197169809940148388850382389810710513)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28927655847938997979405887286421408930425718547849220391611083,7847227307572777156875972429367208156514688460437712153309,2466248598445738116050577992415,4630248034129554144,2466248599036051936410014198497,20431339713999105425174209945233851235573410199279953342708675198300072675,3855518929074498278,101209516790,61523636462724291399048676950074767680685030525205632023645711747391364441204576306458816569976171286,107434569318802482839145308342963117006419727966989349620315545383466403577207383367494436,11106778446367742500895771396593903706864757542,43392476921829632833875131566439075205292442763277118508509993,2911926032182365180241520110039820766498564068853465889044988959271739,140245480879952466342168472090707635004,5517346150706395695378388786807257365204095881446802467645,4125695326173932350,50021243390157886799173428704618992546269777805203960433617735,3367302095947641991225313733448,2466237713389445674113899211594,2466248598445702087253022092108,115707259725,370281917996879651430370842960261507696257740344452899142741142367,2535573240645593200704199011168,9220516915199102320636307003103454759391935595938707188602,3723878398533872664338930379643,22717170371062338806881139238251388,4017683700299803554,2139420337929748923379275770789,3260977809439730600,78433863750121253229365445259921337257,658865094681134689895133317838673648692140,54446333413431761558496597556983573950013584845748,2139420337929586730020476234677,2912005017003767404584511465751884342895852703944036816360745313119192,309521760131561166825892826,2505891698054629703074910251999,115708177376,261158970269176840963730401,170161387157154585189711884206973070306,2278068411781136887206225062885,50021243533840305374469639371576068481329743455169931779648495,64484495218538918241714554005449150031668644730773482034834431]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 245190833924592868756253422084285774380966636012833981083547276195453875168460037770923159566693543818088624497941824998576909030549223738659765656454960748347200904808408301827929314159688250610158515237013932824086340446903858705097275153353671454342966662747625051185538670383962071998512641798196540789362510314737955910459061398511636734139538209445237173280897587134674424955509363281702447478346222092340613117875389135498358038370695668434688414883730531178845125156793706216799755614855745872232651674418096479864662809332035124038458183060021382908074452778372134536176993486856548788795894937498055721685593781185213623928255915856868206014805687625532795883465180365965693622393251704036278281562253949244920262526069432392986114088088377560316667586225776284552256110734161768231108122119015173893594746888066769500187915478848653225915549448433462717439705834576565873530090096979308948983084664478836247556065410423479248675493358300070919723800931540689769297466831882283094816944547022070341393573708915213792809402510290023527893457184472571433842203363548906630683189486226820750945783109143438878802669616667164822661373412322688826355854950220390245851534682715808348671730684010764170176517467694572558544699594807402859938807790722715588392280443533306619400079700405213513067196058885405430324258749447215140766922097364932060251552971310946987602141799357799426715819095505685452868946864967587916670527646247022928973826881839743035952419283070377596944512646179942079345972896787419918753595676560888528653579658482221799505429447427021780370041811707979729301289668606529616118312923047297580593065904370853929812952949498737410031744566398954297952773179581907304196550057866030103944762939520637232184901828719360331074414408474232749592224901419626277639212020024717646650828408671136930972808005332957130090843158687593852448112005007761601076178155986543192383971886329640036058876678543848333266541117240263324335134899405183516097281650246590370528148059190345494418497680736765259510903697166850856501438047561341733796684926775714848552738426315238483669816915545001233031664670100960493936298591879584249961368301423667036680455530500108531733041874881670193488543764401207115772711304126696961401710250332806080233573906066691131313519357753449622499287210402941936642602694331739861605462626246964519241107131468888582373099872598433360608709410574564494875182884649456876490117806580549893220451487050460021237078500434817575220935782121869323489287416239163784887905608415593642431354058683100242214014720337976850097464950687121097805936422446710903228649880686997489762108182738817652049142853740292199844742823237131906429114534907908510119785699853836892108612859092541774128271027096608565338482876900935015841101398731014351989378211419434691193056939855301964746220736330055402283189873149611002946514673581351597908567455054159850992672249624178203695614)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2060181287704392399250813889542,195421348653423514241894932511591157760288298939678355390237318303720744987782,3763492480381354750471275687047,696959437215928667055878524734971201334416,229723652836803212342013073,18012919148380612995316553119018130,2228553230421985696149980949654,111947459735,696981374102783336584288512231770889923739,111910842800705513166027056965771831163789117018417842480179520431914296821006839157501157,15165862569506312342908983744811828898358242537,2466248598445701970702373596394,1667601506366060562443512052300824924739929654417562589760632125077954584826391963,123349823621167238133090281278918547641348127766289602414151540071222489695631761056607696,3356883641978177947345575898350336243644708418340399429606655742389739,252573522707659737040825641537372040693,2534687051653047979842051117572464238884438025108202314031144327043552909009169919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 354702766934570159338759800673297537140917109121141938454075178137806571053763322715900262357399364352904042849921463861084044994979823462999966810005080736465498593248547145428466937244406144323597520934653612537811635119982745524399651505094632455222507208726709507531543741873138254788091399487032122823233423821816110411221307849024206688512711246641950809362472571124080776941573881525963681857743752046530336768432682121715198043003761794350407595904425329678954932830308343636610909649224229378462508964142365205418270081847063249995335635392383889548550896445431466280529362685767938508067129873752051326554425697845956226979073581808581327029883787340109802235075888158229615620243277374924490710349274002217693738914632960880200822038375611654629682318986740868304623983504686542340105128497361512151891139353428927693693632853676034837854922212135230823393414080003112258381974871361220705233378806097068357611848515544412411563904276990523886567529087436919213417987659266364858575791457671166218770484208488612219205616003823637074779422822687224985850295304343712814734818898679712450142016788941453765699729189200457677006742662771715076109276968753581101588996606993702548994202043169860561082657022091902844592046524453036772597262029183256486577984908625075979810445811114139880381411454231745120293340303259701903720602717126659194643376181251476455935351960885785801909260828438163680895039640801459634428436384948472876333898757709040907053888553968684723040666022310153166097286283027262883377648171371145016308633039058844240322944358917447855932165729066322487695912693452139450535928474259821628496311885023441690280866039797598598754579968806082890952555560638113642896156831506846894546251424908939865457729977074923460763842727707689330450824386724058439604285708268240871513224666871476387833983438433005507933347448124987928825201732582201375448115366513575086430405629574603424533599431274505437166394892364424491310049503481842463529384938302708615069383707744746371708259370900031812429342702324461385122145449636595011532722347677404032570084886931742730608482510769629124529947166896951967680367721304475083755899196273689828692292661371417192664671468172127169013507995569154639414526101460771271546066829529005423827096742032619112658933262392103806058983114171947197836587845545563984926110168079142639978350487761533835436160489468787889427073488087056597167494357482627228403643515883931298736420280934098267609596041915603463812330446722000426682400952224158810303107731560061802830089539238533935522355730738911669741091701293319654934415761078133822204219537887791344351804089292062522342156966163877418916019865711942457768389810677109493740408275372238337823353773325165260484420261122512770894349092756794196337810336126549545652918966867073801980966196570968452208499871778394462689049741912475422431321)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [538817876078132,628620725876609398846064231455205559959739484718378628,64474616915991933142380636037341392524,4630261234711539341,3405119383649791630,14686049306118177408229581032959632,1600847360957490619531587255207238105432165103078740227027347475012284042465947560,43391079178132535944630369985499549291187430384534212367921078,2911926031981497924709146637834732867823700394732945701291699831451608,195421238238963584431006998608865730191412278742592630541097431523209607688182,370281917947839784256990971711482347152870237567262233414800388095]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 297632292490892927591811825277667935033074534611475638441663025357433697852089853043160917397611652377912527660134410458283949496771635500759706292878005050472557881376390069205927825696463218616640444296188679772719735609332688006815081621489176609277591733995087378056776437297115000242033742459190892010782328536040033843765521078889377434284823407494005586090670831969721496792704547778913884026894194822412629051813700325858911057270417167027278764246410934014729412127563952662480851895810649626138192138845529638385032978038964627020010080689765446412283361370649514841933887414977456873522431941184021119799219555487182900904054374277061969827400778899245114014434026661804437384278309891583867931351117013820035454637844633138475551190848808213376751868165888962220366352114857393662183088736588820867049441539975806865819072870701191274719973917481518459335720938047584706429495611582266426863632802145582968114142480888558537132116043155464053002752826967911377004746068479281646581616878166686121163163099899355629774013882827690178593296667364485991294298211072424190007210312326872941535452573544459166365093092659688566089819271240397115412634018203921010797091790091035540965360588076643108614920616130286340877558493511339638676747394804044652016298294644634598698882307989549614690854164167355424279667622851377904643368306881095145816909062589602128644470260922297599299470789863757358459394332698376438013021606282437119898378509671757721082847920952235872800199477065293006429067447696370364112955940705383694947729029335533793876931774181753692372294003152716317025969843253417201737806325254153605061738026169713755202170551010096359954218559843314079330692305566024126399054182632502305402183287812262901765497725321414855504913953554804300977474419096598370494059007284482132125061749735153068492377716753642772163505707895594975265198785524653641982324260810501021523115061204013654243041572164575724194412003571774362539555000363263751172838984870221746371600734790822301872934416800146439781326411549609461288591327465270106124863313987772543112219648837581305570125171252914811570502361159705496478309113463812389568089693118134005077795218892906041892341089527738736872790094832003808846258448417138948605490408601470442237847319581650689106216842459335184152120013683758146054964717591129342335342563183352983373269452743768185712580291905921398962534056078756268313455771883540624154640374056285241355234827033160396707138051662798782690378407807208639254162535389982969934117614301368157037767377775457954852084982626567041533214016597584928054439591289496156429120976258507348264619833616049161558876768115119212145973746049041744982288526184374160331799921001884803044105206149575886603518589311189998959526144355491994614446813911527227236507521830328136257015827150951995517661553885412)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [43390098246269910459283546117491872353125545491894355909325003,696978712888096815043700384670390925537570,85080409377229438570808282338099343660,297872083170281622079989796140854016853530033827351099873142550855,4486062470865826120,551988664086858,40377089413284303692642367194352192473396414878551619343135199,5493113606257086852554038977631687890746849218420043035114,9679356526429921723877484075679481488378049014,1181562073627455540160669423691471275045375]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1530799985117654574621716338856778201427051806291462671758089754461525657417669173536549209419580300698829232355389555719209474424679090037869770422861110772726064790810264977916519182059422881687376778664906845699122759970552656514795757664882919085419219265423970730167461301868807085193983536005878244593912066967891432083294163963136567712759077540083106721454720017822860519173049506756948334471590201664844290156320327723170356055390410033894007907465000722568678147950477097755832043352007002232954852599098697523675123273553554798148335723299853706806436174419716916582069373905317521289632391708754246516617370841184442994098841710299229667500476264760270083028371213362023714236967626338884707741255461507433833603222026621550724143702365323547515354927627837791259812612589127452818869665279832392518103906717888974618750667760216392572771613114225436769834502529101929199817159170638826372041969607610485443883961421636812210064549534342542692297106248626668488775157914405497842308400654800059399530048663204334412568488749005914398796783400995611428736536750784110527130482024033196949573662628496486333000828291044698187594012669302890713856904577197053587897566167836684626688460385392641971602706094359812761176086123127999521195338538058739875567363271121796407788488785251313229444819289435576059995547815000329142313413384302084542420317771205382226275973913904515831344084558977133641573689408426724863128714191776769648031431914301550038693738042452706264012429442348427033251800507175545494373491631355265195305303251960675376951389928687725563690848286146616284005619995043688166050355016690669045523738784797720234865107330269725992442026920100030436414411398136953353756668400845896467308601842647172199224662549641359556567721222642118174950564811254449261478616704627905193476412488783361848125663771279005683939869029545573137355533314032848591459404668429080286013002630297647406575980870888499835276294354311422267270099471928419657558827965756677009110733840978023290610087024214968317014515009133537983071872481647795566722083961951320399543468996484671982733028005522442906209539099203178883388050295220629460505489203402462599518099002772327943825321387389650148396955238224343465328411441855993700396424762517688491650407438703431778949522566544132688635574521313464456962134454311814823189461300449617536173095390277267579694332579247702931030765098949640298569049955506423325213910648347272422209216824902598906351984970367903223137457442392784675283648279559020574705906655354947537416528305877634380330586227621499901699072772789157499130735877048309565040896481387556596704977018241150308461582888962006547552612086069550948611555081229677805406791822880330935396671842209629037590929647108490533912199489738230663698851238945231869)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3405132584231776803,2771051277173019650569624280482085026064659758949356188356,2047364698541441415170712255066095569482439,205376111140952779020607747143664022221,35274390528624593089230,85080409565408419409273415886410101455,3723878398533872664343494800080,3723869935315049426208776008407,3763604910925408868345191477977,3773395996563116707419159278298,19960169131705718057456368527979231,272040188053505202720518884,261158970233148043407831781,464033369699046,3405119387944760039,32470161110855148253928,3367343204000643734258934493930,33945288105427861025516,3783299521305050677263940039405,253902021312825652406760175,3763492480380868238557358764785,464033369764596,261150115777978264850510582,227301668694507496554771191,305890112173789270858412792,253902021276796855387796217,25962742186043669686324902279262970,2228553227175755047148752351996,308309292032635029942907645,2047288275071379202564536148503400390865668,213350911158652800849216742856032137997,631625224633317973171051116414000811094799,4630248007016657680,165506411458017094789034281427580105491,30992789678532008598214867193672468,29517763210385475908373,301050276302176912354685719,80427705743796209186721612236208452376,5709491709672887640525387193916657510344176410,3179184782133857213492353774363,83086567294420383261611260997310362424,2525669720921750189614031713082,3981527350535795517,146892432085930503468685570847589282632,268414002115584923433710409,94768247626,696962762638974782829834699979537490391884,5709649634588562268607797672161985380414731089,102823146322,168167706273830821572112055185643942744,80757600544266084901756893431337685036722810925920,745374613549556815955937731243241080635645791698957163,696982703330798930958641621352485758186348,85080734143377154207030551772196123503,277818063068330149456789276096889238386,305894244658814945802498932,3733767402735228284338795328374,5174273838200919420804549104320636114019169143,276875892503018377040212857,2069121502376488532259658396730630276264826,189425375231147869802389764286326649728,10223433859156518355135774653363074,3774578495504950428937020433276792067433219700144437090557786975286148,3723878398533908695342758245253,308313424697861878548542342,2535607095586705494855033205640,309521317409670403855233929,2069142770024421090913625362110526580732810,275160580959274943605189786606227829644,27585275527173273435013798521615245,3367456857047807555323187475347,85080734133502650473727616095751123862,27666474501114692461457323891504030,3369037809536086943,295011108088938316237157281,309518217924320462598321059,3109892780192054758674024444836,3909592909584806821,4125765703511389094,3733781910583041524623104553895,85080409446555291025315261403993486248,24989127030200700483504968248898474,32470161148255189775276,37783490024808610935726,4053593749522494383,4053593714894320560,30830500685096632955806379701875634,295011108088938300935812024,25475914766627096899847910121714617,208709485307637860243042913880676152254,16771407327461332594139393022149968706108175300,1239248535572216325495913152623037680898715154500891606,33798488866542830007260,16771385549389606205713556529441638531110548447,137392037848919196018428872005521506430338611327970,10884026937243248534613395312752691288968803302,696981374021683408729886701797839614030827,10884026937243248534600095947478644943449502701,2786641589367823164969457611798862909986459316251886153028303827710472834260055031,1263277702091838872450727006746306828055545,1290502945357423687693419433910206741230591]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 30009244074139092374084212269157226992711966041352639236693242926577824660267800421091953544742363075569777010310647470492772315027818238728117025814260241224705966823115611758756760201269875592213543148937518343823008562764417343330984029590021614835092486799693133169733631719703244553460865005610737766274173667658142622758309224326337239183788880391886437123495385855869000008530672212041467970983392234192230752750189459829969109990232992793969871239347016529619207874590555546018227329970145491110844229528236348186910540573775821059252908511663588885714334226844786326521212315650414211361165097192156577435291961462688700309856489955527084675050334308523643089018266199415540773477561360471324851391172894219490292589300161923111098837729537895966993354964489166724299149821326599309221893850410488395759014735318639514664068730825523221453746172142614798761103290558106995658639082484013673450113282387844792798610438230897627833255258348114847318898421320714888691162251245380490594477575390767217260856518108081439218337718711990965378587490215202776654337461629953292239560385244321129314239935444558072332664614230182196051300922716809030646203488599430092890420774489467405076970488272425831473299605573231803303564427576433027250087596055776219941865632366337960621759151144086705427175690675166764503790593408614997314891708854755017071701885181803269935080083707037691962124835448665645629465556957295291334025385867284882836576445803944037431040055820122259914255502416160393296387203767085243873995054893405774468010229727621651454315824887884257060539844814473845827089740821137254713242572402399161084390062547189065126490824531552878700969147476313308999601347326305286957749209303726499011045926284584075698202197785967494527594555792533262892696780781574501939172972108538811361131412183758973545766809364571708898929647017681944922596797247898197696797121997854795860880572267424497565527582565850564674304341082323903894277064600938468284920842595461868446357966288474448839292607629830333032401471819979233429958627784103313887786308827226795829256973029327646152825433141174157537010637730918200272086660616343945985168511147924690408434859754653102310017903688650267702072778815550148541706304367063819135324994241673464654820134110407002967559918671318811559921339081069864175688410617428247275985523549217020771590516164686240968053244606933770642371391827347359999867236586337373178261999880347902914343233156007742177223165961741536895314866339998823557546502414873484453207886220276031966935906161494189185123372570580432954467418786538686174100082420840181706918543644129540844179266969578652029122046540136338652923674288629168397035211634331178871921004181836857500950551329049633626624556295040578176277217941182906827256008261624175474296780290179938300794196115800508938310814948616434108940762288153964316903925223539327999428729765929561189997620943908871179886672232992074335799615171276307045074403832184781777338423150645444880546976673731891092555672086967398939335168328805599445244432219188833587427960764497290433645044144354701739320142909365176896504378504775293421214468695003130890)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [41523993306468342851150197674183816347326760671761622032947235767657575463,10884026937243248534613395312752691284942173225,19960208737324494452344765805179948,30992789678531565876357098164433965,370281315051663414068328993490855994371156684521499624190266192952,257530865419563517665391685,137386863580520859698360655193359660743264448590918,308309292032646041163248711,3367337155829698741366789125192,37635573774458804384844,162184477164676966329528653120705016923,51227354403185312182196019815560439326855447274939446612472946,251480184870609704674931845,20771713134087215055784415351223432,227318677565578017557153854616320652427,25962603507745050052983011236918551,301058541002001273374520600,3179184777706134175467579651353,35274444571820121535770,37340191303813672121630,82955777311,23041728506161468258095874416719136,696975387951878086046353748768245974447474,51227354412163313617627380833779266960823186165772664231572966,20528264782001782777140152057509361,102822360562,696982703330798934589699265315005591991796,128159419940173977735017973,3367308141019678125708655867382,146890079385844856791325944809574643197,2535602259293131199588660950527]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 896838100283768862025970169283152006156180027624928749480694692483046954574324040077270127145718688231004707021725697322579782794051808863072081380343855352090443934875290104514522720712222881612754308673866659984059622296464966973171733176859375647314460423393235170513786955766062077482321575647034572202243394858102527234808839589721884765153164807316941605354378210846508468705512796982123421721289136156018465232111857850729868899016537413737144047177539965564197606478155086242837426259147066439063518179878160003042602696435803878189496670363502061332755869192395407517264654606984180921949838077444903712070615266813754542763960127484733846758715552661222936286629174108804050828982954096616682352720817557070488092917570154733850969816657728939824159375353022198636279655125907674942503599741145282140515324512128182903110679513422308313986143120724795234104821998925900820921146603422389862495245169857904667033276068066540056795963900031000534416622304679722940246046194489877064670203631750656102170869720778438613956670864357305477199983449116742088295359448517316886884742543652235781233575510211515133164565232704858232953889026909869304708853707720032643605850765731401686624862249115457770007076274574872555757339050294606366503782030285257734503058311918454471926556155428959333590154468048583652229604927259827461266899243694173577057900146973637928759810864072446525595306587541539850612133464998696512678684825625410393702391996502335357425100442880674832382867537124947325686905358825519716569556600912798895559306211848100640815497021629151365391337245368632633802446879798346324988768330757258763579556820065954289903067151241277183953985714740276735828368430803885491873417015341950523499784991284921874966420746690917878317923917551457016930142120723773293488418214187688340494947658909392659560451655687063573984836078796213714396948908030077207272843106326045507610656433029105948833678843740544452697825665859754506062994076775470688232729531693851402297916172664666103953083190907591143237445508881384571601250024704889022996637616098378780518960570114541477302213437691922002076082480812478499152109703573485211465509167139350314845409535732465476909422675239957211230938073596860145064752839008846671883935854311769993722809719195594471896966690944082765481955252644048458619736221292367783528346706787035960341621749883479591719595350036636445330260424805866873572138304883118423362828896356785528554927647108600655204034998941206526194721658326296800147515235104960281207863784728421461340144038835759287795218927978660626155964391336943295059539257870642902278836222011371031859547273446224093635424062962709959441268497459796052310426647254387907560253957606869766242057745215774775587002980543049463108599774175113543930198237758848126264854594961047283802226000612097531949267896444081890717641616214097073681804541350276649136116882815455125)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [50825227534324406086362259463267513751669894609308428941014575,864220971415089,3729330174547211826,20771653705709265286086334106613300,472846642591285,225993748123297664182642430146966599224,4486062439458420281,22717170354137377332263135310558794,1524614557614944906539621125509312399685196,115706869331,3387157494051966750919270118996,3152895787706758742,302259497341747719458076265,58441194949686898079338,512428528088686,46773717415497865997893809079955547247503487940216,472846644164217,163513948826715592325604758328233834109,2535609513438380744113234327200,35274372424054317790881,33588581533914097254983533853292309,28558900526089675608296530587432726,5709606073129982796475721409966271971029727001,85080409446566175637804836508893460250,4594223630059452188,3451289536271081566087060105192743887223920809666495446513754569062173,27747218134252147848991,265991427100954327112660769,3723878398533818623346989610786,3723995678507222218809292896040,2079954478262363281442927654697,3723877190198438995841274099498,261155133526670056931211051,2535609513438380717723344647980,538817877653293,3050428136091370625695795001134,2864621454982068017,2535609509748563508813944895282,1388501613280131897312077593726989168686902,3109892780929924521622406608695,538817877653304,121857853911937882071979542801682163218891233420895028715666410753886246686658704022321004,120903798879048162997319536,10151633632257964753967335595082892006427267026009473562488,151279871043618473493724145106590477321612292142975,85080409327713050205361769213288134530,2535609513438380735317409576838,631625222361430574600788342190643834664841,419654487638749878251977905048051069000851275908932685677801650141,419654487516093363569493338954127246840931052498289684600068651001,696978712888096825925066211277325091223550,3179184781248305345590661494783]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26704768206667526761256411362596295719030311782426732683264776609051539142877007959543173242052517605580574277702162400943949118659120629173513840278803840466862140185356874634111015948880742586236493140568972208358998688971819453256673754934653293342222004677002017920705002052427071769654910580317857495378975128768996967209966281541734185987911536424888505476297284918328641003790025829326700914716885629680388508919965712913224642420296648970269422879445179525916157116916326023402378096678599345270952203708287217661874324088543964524800575649704028100800603280316623784405795727785572610934887810467642994821941970582628243850881265245294759085668429574473189876930991114827784338633935542340818427988967411881970886036131657470440514538873206586018145369861506446258500991937922854448622200490521896648023503356425039770601187750723267548347856866518122225234653787671248783905006833480609201502585105566179105163177188398480768723129826051469656340575626349996300895889867523987965597673134629704204542809517924172369717608265430709020056003813064110895153014133587588822124708287577128401493486296930930863210518338705751884124181932995252353908708376645312769237989164469837646456013583429391331158437351226282232133909003009235903694889749642367275163808739051918861356969275425965612770376673486223891813107156676155582869475918732507873343206555484546165523574916410524804718801157251657599836837607950251170007315981522593722848817208071156872708664369989425272337608405806167249606753729182691829890910671800746829940933693934982834920243074558948861862256434613855804531273128041232209551566639282230216242262759288009356863920460451845642483753064420486528311351539881856124584646142636527747481797517481130561937331095720939444637524252083559359459359621984645524591541719279279851069877420217872436023655198112060404275730848288901721924867261628372784854760268825720006385847279484066625911716150364451946051241697154553961367773200973904674209889217755643001028181483823939965860679062329995567098147750873935820674717167461181516837491659318902489933793803943400627369869901845108589154822279999868456115067656036931335774030943000957010174978832053637818253334411549444214049881283690690559744205889867955473837243611135770824172050834818073918346588770219664018966972013326520795437920289187529806065282656542251965159736551025547348717227336424957893756723606083860205223791384679555419970001123735651082516336079309090528162355630825049405827793246192781968653285869683074040863923957957933393640301193487358625147246710907739263482920123343311118363698992937333474986446496920024302190012716952160014916854587851373684681656721639076632448531683012029897189756538117130989977490759172963049397424329326380082845101302643115595681951731334182348203098949216271955810464148308187489706166275253853040836616475434619365216355238760958181020428552930136006981555876398349482372897627662688771561298662429066296695375006717)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [265995560126508718927525966,295012731618618159744039042,6253339157256301362549746045888215173658708693578747885700,2535607095586705459666366150790,19473341764272217500552294321600647,278086736225526344729147528,2535609513881156660471224088716,2505862679702257599573681911955,6253339157256301613006210921238583726494992071277316290908,631625224633337783838457141342288332077408,51227354376243624196801429658811778478261350143435409612749181,27586533274253187381373096031828359,419654487418013647126173979423915107350010180652896007620145854970,1388520224663652691687225053428220081355263]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1255633764333242615650749123041273350671387058963020049205544512603690336063437490351196597133525507698412182136186813481771986694493323124796972621979078873391819628794699332663977353041849292649312060354908642257066015230550590139772372262682017175228519857782789736269406438334424268994432044799528859376614754813777390066916975949321560827204237671551709130314221659655355239204480075406728371209717687201103537811784476590540632262448408876773059471555956268258318996313932067709397963940939039351321053434842848179520340648439692774871611620030997785151071223508334071632240794223302330719266758926631757392474809068012283448939861621676419568661349524104031142857050989305933707559849857767280487002806062959666218173864278195087052076654277514540992844283905448998620838090316767928763437088297315883433822099834358504865563714981213952501496137584697974590301007625551095802189668409414984835056970103030234642863734126450752164608533981120789469574992423618614308022701137245554709808667309170653752225892097367182038733817782707689564827447189377345450429886594135472591982111734439781913579932688301831108233032897874767360615400106628205972201908500467479935171915177526780290655670596281027012920324400149211628731313606445708625671740427084001954940965028097630127231236644662594008774131242866932839232805449978654702171431575463900664107280228807935197152658089094319804020750562573474984755401394829543407298298428268136280508324294092479419553811661249611403800749323817244695076912863025116776022712487532269668317780153076216706941900168275338645306824981760064286546403657204332173062906377201681119974944012667237826149058427113598902363133438406736743614348339614885689049276838247016903234094481848881691864307601855339902584401951845310343528387687364422688028870059802422785897677062270056186805017847614876740239528584852136543105771404977080594977503611352094984789390523214477323976958691589638950298163037400770391237591579572103062950308098017470796964216091376831262252853294627659052968420349228884190608183607436802040080467597736760700556674135030071217083413065309622011512517439178247409646582356785325751442637765601018400727568986774787561531931576243191667996700138819654171172897860325283844831819812461800684753791493581284155811374032320136570773073050962193633812011782900977699052709484736068431575524319176805670590785328867950350815078190064370876345375200682893701022143518189370956592436530420847067929711135282512734547663743385345167278017718862094243571409410310961927090059391366145765697683534914214057763895708822242931540356724879762086969085353731417734999054550506311005712715266844565189140839823417844223976436655806104987147969589331182116481176408628119539663900820233199447039532497923663242210676924011150867762517789969594141602486361)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3723878398533872664346716027417,3179141250915274771736566315546,143573987109859426783292477270082632485,763347065094763349920623296617213766315749339159739242,3260969004756777835,37635663806857926163309,37635807867068273146734,2228553225847157128276899806063,295005647204103766479616880,261158970827684766871894899,25475914766627096899847910121716596,2228553225847193157073919130486,1897368296564417099015828293477636812477529993187729748060932448363973157465766863,261154690570570116933532625,33751167666805282563036248387107795,252570844993723508733944868938359684054,1388501613280131897320932553352704697351133,3367452008653097039534465268702,30830500683886525625755345003920353,8430667247133718657670989537337495504469113834,11374605215990840502853080362509074617657342959,3437763481979703273850363842062353667119612836777630677661678490237941,83086567334034467470276515978724129784,20771713135295107641551540827732988,16771837385879624552580341709830894660703009789,19091692005421107270934090293520528536211602431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 96226964330921580227227996370763100582995088240066979243191541390217485290629926770224210151941357701181709177231737307696855351565335547978821548164274236207521285722269697111591018831070671236884181227103423875725890532967083915545210175397397433371632918075746457485279353328401478222132613735636473874416996375147575546964847759659491594576118569208269595462307262670896314905354204621392096393074242277378799377478499561310881394658416499812241084390269265734961983476085379665769557510489586656890166828723288313870235421517936192371081372970405072806087082693573790934865257671701688905885391928159342497867743223485972649700760046372988213155169963268549926711003689281555229435904783648523448051773374171047109880237211376272754403109830082150415020006144932074013480967329921140806970651802942859310856890948200896885273635472417503357671181736928808136994720401294520126081522717681240329067716759877304440307271915426823221564264676077609095260175646454966764277418687622178137595912952843706526796715005205553703484910018306887615591360047465670275786346491628375544664209422440350994083381427028841989275460698305203670370182500414341880920383369752673850109719661894477556370452792394502098834351916161019348915164467285911146330473539237214865732905799438830768222786248551580826534755871336084579904432628482963233221535201667312368584239856587915523077849530678569226118208422610548381628405375000003106172645433443126901213894935068395709540546196057590028291478233359079719470072461583569005003845310800301357152913582890695930551535734447767900915011932441548445534753925979423759967120993365193645130317349004126834953839508086943581637454953597086900299960716212705138828512748106062687093801046410296002609453582888300849023943095272288809791953910383753806402277155880647692977238001905258944817038728385044673250021292541408233483036718088814060707453130816065596060347387758216593829901192832300365551658706629556557150719258664735795062239518827699671874786919155308358706416307594321600533819926185519677552910363802128387521229746924735675837922300170818466384081821036280939242692601623341213153067743433439730016501053120964564105485798912754116352083729182696295408284029939422667498407699972528574417335217274938776292825330884470937993287924899525882971853135924121655763550573196965678051495722616702269761024211246705256187345903545382439162395405704557562219118459763515366765788067964472364513425183815980689036798001726539709503616074313074140574393401036051207629435467363344352117134964486226258663408243465829923491624075202194019401903592023885233795261506418913244119138555654010939604842268277165226760930180386892783038501986593457969428861112564012614148978070310140827821643694167163528575398730378278694626690749760529853601529124467338680265420767945726839062197574383315922260986415650159441106344)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1529994602086104729265390968916284338387971,33751167666805282563036248387107845,85080409327709419738482046385229806598,49017127980445708872144522659005017003054028257746249579052041,3733781910583041524623104556132,231612340889211071657769647369776420036549786582727982096156246217228143705196,275160580959274943604685319674408877216,618754912437200509554003990026982450676660480170782834112734837926,28272990831202523395654980738074822423717127662458485905749615957493824884,82216648772911536799330888125423724338214654197128,146889511369394916912506330647872028041,20771713103860527412232169717480846,20771713129248412454085742837120400,127330230972053135000086375971265213107674647205678267882713951355808508848489420651118056,25318464818255668232614440990747292566660466842027061012538020533162414002118536543743]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2918680511052034704325273739340587039215694247113071243225924086446278645424560748172799328665554223228606459908620272527413882538146821100573814451714226389358748714655980862211032210491944474178791067478450438561521974444628958123169884927709254895049630002149407212921771741695421733659724461711445672741431581557797819610172825234163461596382346323953396165135266717224697617263290407751935269197809605213867400065101931772968121499144693562709998156261519342324446051030215365748949043018634958918439513584310058992371084087805633126509373947165174672517317493651716223140324463055325469196537811956168200619016079144037360007801756032444189228891824938183379676301301699661449056219025104309552793816460118871426177775321897899425866476269771234246408466249391134381423622412481540937182531421181909947966878581940558574120472949993478306578977941870236068546585912052267288388972962027484018927886945049439671707439682210406151834254411366322576673862333244001699787815977939402937266716874140150208137904561625391079413419899751282606685557621041646612830083263158942769010832911561725421361976828906765597161154146849495612575745709765237554102729044437326208759618887986872725399208239717179801581258161465737314866126111877570736432038486366606428716615487663932896147015733222185936919514320073064629454874413572482967606592259130733525058467194700170477684636609875192272012743986983887353874536781937465231878881470318876047107492254885852890458283439670074910154291777181753266666698412102178726364833539678041540496477350825382078359878682149209255605807236637693792788502297546113595202231684581500483804962623254092321405039785947885391633765396546147872313512778723924878055226358415638368855630182253623476772544086239174548327288115555723811075610846216666600969546160757494708426697440718303934496720759068403256762464591699058917695635606720526376969416433919394138961807280208609143585642738439861519526759899418369249480748149986175264226263402766584083557869618082802100802564602088935387366834585041243099830891650113481891585852744441565558607204973654925731171534632901735580336032909453677859610299276332870252827576653919361122137881496375303506396742548653465362819553385211393164304325075006769443003026798576302232819301802634989952721301558662809358770479485800951780384768881600822833010984913777557554443501079666983351804000378549631079983035835524266062800420262051850073563508634815243206088562503999299584831694857036022862815902605487258195103519636777251431989211801557731707132938460214364572986151876080637315937991254616718034223581074653691679007170123258026468436669066835816288467960355790666901240927654473642120786258299793588076072842932697335838534447706437793891307932687276916066486720166028974201786246959895348304332897809891745351296053943788)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2525686645587860659281306336786,2525686645587860679074663120403,28162158444377728508280299639339317093099443449485654238553146628413734433,3693384937730358818,1393966071437825365387176421834016080838279,3773395991840173693419877056136,308311358410295443220348581,170161873994446093104884662605880508074,696981374102783336584288512231770889928420,231612340889211072662130382101113194968832386050677447331515333236609945845551,37635880019229707386682,3451292827481063476015834480182643606280176326570480220190440253964199,3333000207026241449,2535609513290770745133011091370,295011697790203145453453229,93180765929396965723940501964223692462755880648628,231612340889211072461263153533446983312706773348608164470017400743581488398292,231612340889211072461263153524310813948984044507837742867131560870682477084641,4100212171066924124447533023202,231612340889211073063864920104258943137525497466286934588594555863071566741484,20771713134085296324112199046676464,231612340889211071657426212727102254910789733958555901848312036877260546686974,2416686262338739947967187894271]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 357403383229547253802047971155375139911390982118598567176508758681654276426776975138009439551032227942059829967814435749183877313164979851647018006926880966568067806900082749088696905277756099472551315777735783166917230759843615982560122940529394875352798200928780256965019450329123439327676176095286320660550490878969391260827913513551004507537303723297304253335196580993389289192800159918804880844258835998109471378142452680187595062423255697101388701979387730243334888265041404802404155589866447767053212419285465625977890745611010915524340248580975537468111668381714014564862949038652155570841508821877679260373708280880128844498620856721041726617517006325348520886052163230153616703174681440260863113512262458653277713133988639951477003605988205757556324426790384722130948261469265477482081674543395310348677493702799796977648548857500769709197635518639618448470943661360705408419650952853044285416923237725143551328348953094998711918079567254029628484499355324672131938684826675307382067532235895963806216570401139152503391226190552886366815865008586431947787776741976284026539075022300109208783501759720722967771165151250623888269591682558799653702736664508961765522644299865628640337160450648322265229663787023847918775233875525683978119179099420318223837021249276491277539258521099743845360751150874841482015381465287229961901912260338334366642026762918946528432838968593560521158171662572453480494490757113945246927551664771517416161256097638348955587197614891559233223897790001856854689697916441110503744591621814342404167246049376639012320145504264868468694284175165997564476311065531491570972179645693631583149010148527830711593267361021003829787097992346738202328068404327780852727481902719050932930815134922064221720190794690982122080655116849162640758888818096936705422327856764899577809794882714633897483710510728954582089674445360032976535255475527292451815593646076056652539805259826547827836272765686529922125901833878964686933191169604311502048641057336794859948259767529106740310835452505342384862342100063288173668567621683519174767876046918257773415191249703724595134712075811406849047814484251055501476584138504759344247085202795751321707373021239523566438237153115932355512110186270162050020356746958539925911806457188911722380038022857947199876330589559982656860608061244171862361161870136039527120787237844411882459435088785720819883842990685385881128118203376350559977786975958768734086101313558537317171537881851989681876748118155298380210531152408985894265512641153176000921145104217022489995266095191077587749501336461519448536819113363720980377434480452779605610159632210534396909268240747708722628601081776546577352812866325372177805006125725046256530338143623588201097545349517824160758425024853153740183710894549988014789245129194536206809849228235164266694411406212226327647613)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20771713134087657903736380098134100,309522645683371894986719364,3763492480381300654498920677509,231612340889211071657205389687528314939477789246599539153629020390737186275697,11419370059213399892184681947863272733923819903,295011108016880720856891801,295010370147117771401085356,250569863037253999955964889059222503874,3773381483992360453135567307230,1897368296564417099015828195239270346180691321698364477241987393978106010485015039]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2886019087420649054963291059874410295049247637292882803520204460618048774376796599469493275890001687058764674628415831440699905780535438384030063321159205108381699379183470853472311432032579870868612275647251460583215420515009475373550251240840580585868641282410814444601678938971722702807051530816568378799289515764073722140126861126297665998597985273899327611673109964510908567215699253825187436696702091349721278061208621152510704514418403582440171949896846710525056726788878593231678374692426901276478679755842674515769276410617739385159000792803434593950048926466521311288998020520989396916649548386401607310876123383191848689135876742049956852778962505116081195546068127274771754156830865847438989790918039970172988503197177233667217746503937639867675764082104575038606886646515273136645330423946898965667857860002475552885118683442493730116160702909087624029373219960855541092398405036149599492240046112584056381882511928506560151109426768736972072679378403871645665547607569571244989874438494501640905976436314251691864638312772136887556079498705444481229954754909303775099219477174005434126775053672221403982392194274989225638815303431199279367853221390719843571793858284259728634870878150739126394895270858442112690388374988669147808662482540787896994578610061815354489487094850662804625106185887840084069064755265973802699099080150919242036725427705466096711468546790754486207234697127113282917260638902584640907248049992032969942092513123749065579744472490765537258914414935254050465588672899431595309296870060255066053752831886226097538439735869488214203944728156418369258167198642578022313122743438927026763055911286799640300934955842660835999640338895481123860853535861596023565433518366164669852448974599501579381527993940475911579590949335838498395002855023009080099817467116962835076457092044241914449916111560025335003850268543528973414976572059408804993367977797129896126166927370789082480009732159313247497700350244957553636241511685934395269366302628395036782289061641535530255175065430831192934161136668783150023062823635906991673838725184138515209030275559318974033964777112003080074065093383496720355611848908015263664520769049471309106880490256452180864321716556161274171771452486331923773440891229401208962926988150640302994485352183637701739157008188762671118478882186319237070281790654051918969239562446783913770450957977111821486510411916840003868734161166762616694434397854928746174122946999069316612697298016673059984156205987164551837873185807283997819268551600065073645422236653728490011818788028378714003198394221977330644649178922175415668670291218857180479301689873456515425968874368235444215307601159734349493907988430668514007007942814888316701284852369270737483183460765731183507265108775511123698341614471348137168547302323510105252009000199989860744451198617)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1361274370817997264504687130654354963317272,170161873717110042143558576968635269820,3405132584229159623,1125515574459775812213600940895481980455807494903317272,4090336455013078189851198178159,120899075936034172304507764,22717160465124173262914251029005244,275160580959274942571667651546674283454,3451292822257828175358581166258129615503350627683507610824525341934534,149556000185673378618320566381085606862,32470161148238544126931,294999742732520198994543575,673538885071468252455087195104056047797180761008325593,5517630546505066592382888705813301293791168616650024502255,1904778988177353121402088148415988418752723468014006561750845223611217358061192191]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 168542088637583019352259459934210719209755182079838433146860391665904966105906622276364323586016782178074621062639521052276290711122494443943412452466651393879478695789304054618606079959728881273514979269696691896491391147014728267430624682684132879535508416355873066125408131787614288864215307247266441410336131210358752438256016771351211737007569036687970833538528042260691047270076131357649327295377180820066265058113528767070353176295672764368615750459730676107554465264056318059692246737580181054555627882045618313503352904164289139657943819798226907317695133464919592473090236176417574906317657008695427482942271677696655774876788438070504298935949270105604573567747266574909497657113825616836406195265008955322004599921053272206745767898240358689772497222663711490254895153282919296952015639789870226763279827552497375192153106099005377412304962489616526636200564630223896136110378928249124743880363679306589891398456822346275641428886138628675566263148629020740618816350733238014968652598295205855736321366993948247053131685283377850977555074987096409330739888653455323499059987137085654367885971972159361830871467423575101981539796748725622582936884918051912387882912033803805782141098329812654938694286754702790475096206220448897754297548646301873927438421524620763014326872985306032184708241441092212982081762367022070570381181733109287340172771529325940775155902879555678384288852236125202995708687502838783722710866846428246975331453391742426630144984286567714441295068007172880146413376678377474249779505182414184535606873348751513820310447040649914001105039371759326461194433303524302610250604451551522171239500807650422416716529630872129663435609590311531615088582739562123938778474496315370255190025295221486436931362539960719605790649100759761225564410509145246884190979806613911638956577486205789954476799160638064610780858105989379064990082198064152043782204484928611141970744754610950254302345466516670608778239820790793443422523774232148795944844809149591341625743492732969785130117204052193306138573154057513456867108595227219797797192280674318849883730295519052256055481943382173202467666874754896182200380708507371857236668383129745432044516926609833043770047506465823295901799518231519653459930539129953926069009011583442229255602018773398400146546313739932262301220044995541464319394686586334965699532407863595354145204173665912186291748936937998367846271408744465433692594815977165910908132845962974722346785236649594088002903200918286360659578366288864198511342468113398617619635926368472025723270269734385970529457262497421425859221234581986452355178776776380637098796983771745600491417490035890114689232149954087273460244580932104526398373186801809739754159359700224019622647513313778441259542735964439758034670163951069551057127353854105893435316199346488533277348972)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [295012141214655439283831811,252568654493521373645191966818897380365,218839925304473509805835279,696981374021653712680776631060791145677841,76337894800025359273888873720061464314179236247131375004173347,1239249994932720803746507193856525703910140692605355053,327693661160494,3437763481979139204736902456729815023360760853364303394361471538709555,308309292032646025866495029,21842746550680366236741,2069142770024421090913625362110528729531463,3621195402294608968,33797804233620110853193,18465714005756971808241349744261492294350881876,3837508939079107679,327668424524966,261151591571659518334747821,265991279527001735822722241,28162252819000807159580902150720921252815302219526039526234565350349227332,34240958469928249345351,538787542877664,696981374021366487618086885009801065547237,1889942222891241742745575164384732769469351233460464572859575781106929081241716216,3437763483385896859802486757339556134374947436120226484507424272172543]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4826368304260456466426117281799726666376318215965745951575043506629075605186812324500811934637988354930356386127448479980428053707526040735625995239182912555451431644867471067030881266495744983338220138830366680684081161023057340732744196099296395656133236830720202689440521174990483535076529525744953823817198675215819650723214676363059114161682250787300717449632720988764556663814374241084873279355286541535825835009714064160853121575744660829895705157022594500724491469319457462713889906305934594652351791503923681045374236644628193780368434841200591119713949746538101453416087712002709418097087213708863933400998774642492531552428378371031870813986973977041071193474959807746701559494842165804628237644951988261779866960322144057525217945106814056875156015243465225178893528088996801343680436888722044898504783109458942604545591306112040862812404855571068947487572364448138567733914522729256946117484406737211612806748691852610030998659583328966814021036887662309369227127064009325272719179515363418023558712345856324855815256049764061265071558092785614646112464000515742895837637336588470671468686354416871706917602926636055741720811087611817111683772783093159346138139610805060026865196927058702447639462804695634849077564442359373938707881291460965267771413935891817208404064287543094833645582683988817724586842829217929493990875422552847120609622977407577118567559951605244572517679606509526500084860743405706803825916600690208785229502854714823033944244646779300613260953924508732652234192634700672173819498168126838611682992903329907319133459360451401456752141545279478021998355642694224339913759077019603334196468286266492754642113832345050133207608018264311363325921729252019384346758397892805480309826893864631469943509202994905716852660011987064690726477983264446336514547441521274063436992661662693529664101264639388228571826183162831493678772342106136361560165317758325453923957120612565002149659626293286807051676229413867158213473345816187059588035795845333234442357535141464602398342803737265880467041272151903585855346568242109077396688116548746390254898399657891455770140036442578511919815778904759049500246178826813256371243526262946481629378577896928735413295114519196532119562969127674770373515952384031435995843983520463362935184523873253385218207926198932218238003797647340002478455823433147078151775755926012580339422761318974451737986398630698295829917428314654088005954740799327631370592069131054411874331930123888078688013836233306434717417829392128350730733227228416816938759937403082068800043502406700794427641448201038385019488560037516713326447598062893642004469117693082221439831763005408119863814655154905916219339587479756842276978774054042815484708095544964595896420837707734957040126901195163825152736116643103595924588816435441785978793879058362675206929215184081495173208095057458034013785589472638539251280673178116567227445998335173616287562272537)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28162333710361148906763271526556447600120903608180132877949256568932812394,49017127992419428909070749748786811774323736005484574967154304,28162333698840808611643962358959492640789392296994926454198453119761139393,3050424501049752422387882280834,299847991454552811915331459,265987294813891301225678724,28162333698840808611620017116133463127377543124695702873204410320977020876,2069037098021378679838680594278383458600914,85080734133488141592878647091749603284,15603949491957697381869415826693770335062638418945305831439955550759603963894683813887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 46722002021478514206224316862175104557980755810800376172797953295104428633307674399986959629436077372547031012192778175736716890768705508216923579682849453959832500289939147762349636635324470361528198935389370537223360574466740550993080777216162409890276076298394769162653861649773224306335737952886383828733629663885976839718771735322659349039045416711016651378269567774266272379016783561338450382270157795217197977623566973645369780869325170130425190220035046352694324381026383181136092387186138822108757693684309100112055634603909045850326016958945566472534432594115211501922941494022446961425472537878126502112281697484268080144158080109382817977640234927890843456756330261012001741925591168636063477718927065628594847205782993124091403611317170404801996157461550877438875666686850042046374175874805327949646926000249562286942248914517211306218436917744014387027378779683431641377500991337740192448498751679442957122641290784842827836674563992006421235960047348925067465978636934813249462972136657852898278230551399250704044577644908495830946910365073342988257291572891039995389336648691894079987144155967112841229687942747982027476269420275330251486297757474675662300301903607394526063993176583484955239020189491394783880376157094687901253713602393773670943750636805288644492088563203623915961580300074286259833832894444759316511153044235523254095175166824056138960608387779451665456310908216310384691651816233239902307012120121043603640204804566515287978716994959566885056503227339834584771728993973633400851432284506965333988092151992212317058529553453079340753724502094400644890668667477738237367718680320604617394328116856094329775187199002598173566527886616141654533191776130661031468120629532942071962671965943220638906010739680845358887778327972071463227779434073895949760966371525199367058005414537614417798128617684237041929201144690539748924091428935253824243626751439626541135321063967857374593661794367275628294832825145076982072103757613969261533842745167752488652809826922829870247666688947297200329287408595557505655320844090007653956676512267417611951328889170284110317298368330463403882146400148922982320335720829219519132421965667942030355416478260025449913840193819373211682826211172152648335501017632556040243303646583352751729079370357273650438622788274119410279967823573895919744020471295153897895532289619160277712341437878334542361675984147591653114589917299555156546986597673060766647823207046764613231640794604120609480494484568245980498027748268030428091218814907384278492409611519408928607707622296977057479712451869398628086511276329414568252968767590021912462074600188652578528144968538429484986241967952747774901626094625654592933736443092093592504180895522913962137910457288122813224615889089536467332143144295397747526708780468314)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2047343430893508856515712272018072604035261,34831632655246777534655,3405101791461591233,332092512815308,2525669720921750205012561250514,9500928772817519109058698538210429058824554713,18466193160548954174859596292659657312525240653,10385792154261403776670171677903196,19797969280835569518417393873242463,419648862546281641203235119616889277796141598314333243263230036434,10151980874821166886933178992676387485564335240321939622367,3723878398533872701730648803809,308309292032646041974295011,5068889622286866371479583046549598583241984849248369340989355468409319,208709485307637860243042913879870851563,19797810808792585071708579990489590,295010370147117757172435450,5581383668396954803608124011189192501107542531813547392245189755685375]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1562150175406705526555301613070165242830352277758645491435210328270414933329005372336146137989859593646017510210556139090174078109617244893927350670644716643705553494489272995256458792744201971666804422472251746025596019369749851235960985866273666023956254514745069176407931287001139821336817891056159817380255195555495603503733110757159115960575767241955972180235287464835091251314584869307387420662835533806250209298568813819519235163008720447311082327663904245330228427715564021397113644327596081703543613014867007303637151408229064269120831186708280385675015793705564053938529034810075198005878580213667175614741091443102127699793647847921542588164011611295758315482095373907552971248767567814515885658714889561559479383108956704092908553495296918129779124116711300117516977411101974469122018671996979783219211453618884113690229030428297844632280567432354710527089438157619421085371506399652457646495694928249609298029043894191346074230840872250982346348673678514786500485191314238295151287293821990726391882995014140191373875494968480927874105801908214903699827081552233058432203224059660078158465934816489257789505625156156656013770088706442746113238250557519679093662532796813665997831427207963563176687880602313612001398110988550094227591620554426631472739713530202761514484485700478238748954112237472342961562610761879720364543635029017059627024372812754852854730657936592056683121821416230920596240289411773488585950272332660358081559162902671767088451435225008475210802983003086977376246309155268353810756954649105456592849416148032726688577914441977399448369969190966621217967286771290565489570162740297567527087027205970765774593880075367984675492331031303685231888927771426042436437071068092616597115622558439774600404983998720872199058618568858654515757721434730094117004805566637300927216204777107040702327026571420061002909288551293519039486789240811928857619100999355658029705710983442069297227454270899261100421700733506169203040221251225741000877609371453760598904549535555750568393018719134278697835048012569729491527487203495316382052381914014965111474618139660561450080071671738440360136035592681714643431734386490597228905750108891690864445764850428715155640576953169243021246821537448190288346036337494403392683646050572818157993853766662795108015926638422310157149288265698242202077024380068861491141005654903958651862196998687031919989815724414487850302390184103857476470338763735074829122840956772449709285606183465404023957576118413320153725679045864102341388162969125724315577188190088246131605091874129627750449964114349776961020939912807074722483924946694131856985697429464823561755459528324475415677550325362513424487764053224097525303707221550225099001422586517836162002038606833619139605229385717491674684661405839757188961736994487775632911014013592734087374440375313941361261478628325792583881688904539177324)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3437763481979654147188627305977302994948867275108694927574727116868208,1388480343036021127503721462058792428128887,253323357365080137438922435228641040799347252639617226728736143981587741428370,30506893262560675186564740404759188,464029343238805,464016995142294,36011575443127452584601,295006827147071980487461531,3909313615108524702,3909335605877951137,3909313611885726372,295010368921859365391846055,3909388382436477610,3909388382434511533,3909388385120897712,3909335605878344371,4017421996933466806,2720464469087767225,543190959213243,3909313615106951869,3909335605876378304,3549128999011896002,3549129003306863300,30108635455094245345990,3549129003307256520,3693384928871467722,327677014592204,48599969954175009874467603520941402547533399018191,538792912636625,538787543927507,464029343173332,538793987558101,3332927621004282582,3333035391398333144,3909388381899213529,3909388382436084443,3909388378676415197,32469800785501563275998,295010370038993982719675103,295010370147111172987046624,261158675986180504375544545,309521317409705596817263330,538793986902756,3549056431244462823,4269685152475925226,538792913160940,4269863279803910894,4269929250501577456,19797929617176841428231210399320819,4197618762345892598,253900693057180352771148535,3404994012745976570,3404994012746500861,551988125059839,309521021829217316309453570,309521021829358071515532035,393660598143748,2792522055609633542,2792522055609699081,3404848873453013771,3404848875600497422,3404994012746763024,26861179837989486840595,340889142709012,2792563859868568341,2720464469087963927,2720363298985626394,280499716879306876570192670,297428516934245598341319455,2900529274313132834,2900384138241264421,2900529274313001768,4017487970315488043,2792522048093440814,4017551756753849135,2720464454055381810,3296967015181273908,2792359320372529975,3441027207811517240,4629977527157017402,4629977526082489149,4629977527156230976,4017487967631133506,543192569826115,543192570940228,551988661930822,543220756859719,4630243639841213256,222465965343991384744151881,261155133346521670568659786,261155133526670053709990731,295005647204031185825712972,295005647204097173703248717,27747218096864454396750,295005056800169633320160079,37783111678449780804432,309521317409705588227328849,20771604159083880686265386021047124,309517479982482315373726549,309521907705524752689810262,309521907705524744099875671,309517775202462693835426648,309517775202445088764480345,309517775130387494726552410,37783219778036588039003,309521907741557939702287196,20771663611648759644268030440983390,309521907741557948292221791,3404994008987880290,4269898481625090915,3981597723841153892,3405062204747041637,4630186451814730598,3404994011135363944,3404994011135888234,228505427822304283288062831,3404835679313480562,3404848875601021812,265987294922175630145375093,265991427100947726281362294,212794558642941571084340087,265991427100947728428845944,251482546378114711788473209,268409573888082164520536954,268409573888073368427514747,262354761052225871796816768,34831632582670418070401,267204780931709796950395780,552017923558277,552013628590982,552017923623815,552017921395592,285334240503034159461452681,4269929250499742603,516831403199372,295012584026615990945008525,4630221644776754062,4269845698623720335,4269924872050854800,4269863279802076050,4269911669321386899,4269788517574790036,2540322667446684565,3693261792425298838,2468265085219916696,3765220414042164122,2900529273775868828,2900529274312739743,2139341748600321390945778551715,2900384138241002406,24794892297952102501288,24795396701105000205226,223678138114639618760297389,214005550966207424289491888,223678138114762767283833779,223678138114762767284751286,280502669871779273676966839,251482546053851139497544632,280502669871783671723477945,2540322671742045114,3693261792425692091,3693261768534936509,30107626648766975495103,3981522957050465216,2540126954376940483,30107626648766975101893,27303361114260523240393,280502669691635288582147018,268413411711666180753935307,297427631382417280946883532,297428516934219210062253005,297428516826132819005361102,481642737191887,3981663682459225041,3981663689977252819,3981663689975417813,3945494130235165655,3945494157615647705,481642735619034,3945494137751358428,3945494157616565214,4017692487531318240,4017692479478254562,4017692476793900004,268409573888082166668020709,302259497161586142177217510,227304030166014491901709287,281713661005989285024025578,4143749286165007340,4143764709392567277,214005550966207424288574448,3134881389465750514,230931693140550127529610229,4215751927169666038,3711403721937439736,269622632606972250363513851,302267762383909433500453884,3711348761386601469,2576369085911157758,4017551754606365695]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 20788877858569193286789404852344179210149213691422337809989363503395881213264175607132253153503782018504394919525266420539640212211448248333870667888439513994021984958825609258000357387169034913137515320777697855665446486531525791196394218072509686157740826348400774198114628538994900366984256469866761282222145463375888676088813173075227171117908765937058268509391109875941826996595346976155944281912642960127827246362102523583296290259232615800538413404569370063970461432440074392519720710404353845090938162642375641946627821797629322556524955717692634932233962718449510153868381114359604460712329009018779256664386084364789987298952634914642894547216888817295357314567306670539344889777784116716021805551959595728042280445873094378748486210554526228617457232330765765890145216240612462965709378354910641690484423626699812747105448226380878510949668705436000667136449213871368912710641197600492507803455419174653641419770201611898084529527006637945058060976967745361038331847367012235214945401119400795237544263191974359410413397195881082462201397359508618823875246195514868703487661446286682924283338226186233437829308328347972756125497423545976532916880048690899418741293663082561005154595577171279303930666633377049473820436826428114843056520417837819511179862434610453953020427196218110913825719957429209473589279772909761167891257511215543700440834052206556797051157100886662063850243028052095926401933997416790951754463715163170348829743548079906463554891056790261184358984354032333849104188599751078930172234727552945991570640536162637869081940958739729214626116782777076479650179189384380767350790495147990572623336445695599173644978908805608414516327179809644266366194362184013021297607347593680959195331426158378632178550631189330614027398145188519650479611806467207153851034189522852861636031818563394921569644323576846092589760653568133236962808655127077758765229226762746269511424757796669461334930414704102342630458693438453831016011422973422191299108881325469401055233507032059073418996005434149791694628105699455864660888197004040389366263676490751129195523656746537310541305998699104251410822125503607759710012404798787492436922122151560592928826293544955695616417830284934091227945263515830470380009654685961613148280210304449734127438934793785858597299378111744997711331026789909476929998426283761791336497615452344063377395601649971816329899714772755109249309873001273024084309277169252076826904498363292480659247720854748918668714931191352935075014673946508275926863411739021215559285453166175147010836793467912694706765174236911425175397767248828310552519617637248368846194458031864199422234640707796244968198735146113764283646393491114224640687156863542844779972620908594860274742952625725715240736789925430428608637476700548206742442201275608142605105986305734595117212458321645714306133333782297611754235213799008929291769206315994383715981211599421803835211654850531166264035464916985265608685564281401521342308881812906788727624728364112862092647031213882667805542662897127109045596205180142273943416500430337441407910247447518803913158723872049131103123565203619831654065772022268659094845689696277707707816693161591200147925856157353623039449255882920278985504557988845017980537223790558797587699585628561387717017503058756245734113020353540019856000611685143460071865114338078125714524699920730480027260151157938492372254296945377237570572477564031536347638361842666503733118363908375086049429933028044951296301878691763246005976579196064966705649263972579139636852849730430668288286494442588229785409840)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2900659047018482688,3152834207538498562,3729294959841922051,3441082206209920004,1709724839472539217797954163137189877009414,2416686261009979831313793174536,32173914026069122272267,267204780931709796948560910,228505427822304281140055059,228496573277049315358854168,262354761052225875018042397,262351219097215336421575714,538793986378787,3981454772028722213,3981632903649840167,4630239236962798632,3981454775249947689,3981454775251782700,538793985330221,32174922995128408394800,538792911588402,538783247911987,4630239227298991156,4414040056906140725,327677015378999,327677014461497,327661982075963,340888605838396,464033908149309,3981632903651675199,267204779508510738827103299,3981632892912421957,3981646117386996806,3981632903652068424,3981632896133647434,4017696910007618635,4630186444297620556,3909309213839215695,32025871844267962453072,30506893262559937262784987995098194,3909335605341080661,3909388385120832600,3909388385120439387,3909388381897641054,464035518762079,233961733657485314798940380381366471777,4629973128035978338,3909335605339507812,3909335602118282342,3909388385118866537,3765460114021305451,3765460114019470445,32173914188804359441520,26861684241140236864627,4197792511221320820,4269924863460920437,4630212847609859190,4197862859296885880,4197726519855041658,4197832090420268155,4197792495115193468,4197726519854124158,4630212839019924607,4269924880103918720,4197788097068682369,4450068853925104770,543207871958147,4630243625345502340,194651372802360576362204297,233956379140965237546609251368890551435,310712679712929322119515280,310712679785004508343487637,310712679784986916157443226,4630177654647835803,3909531339078782108,3332995813542218909,249909873458461736281574923807824301215,3333017807532870816,3333035391397416098,3333066177723911332,3405128181887945893,3909531336394427558,265991427100934532141829287,265991426992848141084937384,285334240503047353600986281,285334240394947768404561066,3333017803774774443,2900529273776131244,2900379739120749743,2900529272702127282,2900384137167260853,194651372802360575288462522,4017564951967124667,3909478559836294332,3044734649991187645,3296967002833046719,3296966987800661185,2468265085220179138,2468130931916426437,3333066177722993863,3909456565845642440,3693384924576107722,393660597947595,402469310057676,402469307436237,3405128185646042318,4089701713528900815,508035310177488,302267467199971058545216721,37783183744840985627858,2972668238117620947,3044796200899726548,2972668251002784982,3044796213784890584,2972595670350187738,2337513710559445538330243386588,4215751927169207517,288967807336567059718393054,252695900208876776013221089,252695900208876782455672036,3044734633616624870,3044734620731460840,3188920182920203498,3765464512065981676,3765446946993753325,4017666091199188207,4017630921591049456,4017648513778928881,4017666099254086899,4017666088514833653,4017666099252251895,4017630922664791288,3585298547746295033,3441152570391612667,3441152570390695165,3441152552137084159,3729418120178453761,3441134978204650755,3441134978205568261,3441134959951039751,4233768524702371080,2139414284150363155545570823434,2079920626715704056644019047692,2079920626715704008259601812749,1916636463795692325614072309806430837296398,2139411874859382312565744094480,227302258882196275537267987,279293744088092273029696789,34388009956585591950615,222468621639056402794040602,15165682889113595991890113279798730931906956572,253896560878381844193496351,253896560878381844193561890,295012731402221048802200869,309521022027578026697706791,19960169120815644304629995424501035,143569605772624238988365413941470874927,166828499292906827820227497280958909744,261150115507762287208287537,2139339328387931393361793928502,24352170440183073262904,2060181287704068120257170525498,261158970233207414619786557,2139414284445511014554293718337,2139414284445529079530338078018,227305210361248067991784773,261149820359863701973781833,33945288105393228631371,2535596211121753634608466644302,538787543928143,2139310312545325496947902664018,32470161141624292920660,295010370038774063212285271,261158969818808070590877016,2535603468218824695829374127449,4610297368801474225770800034749581127214257745508759588192,295010368723722972020100451,32468071220708540960103,288967954964510066754932072,2367204931050850553443844574569,35273904049691459276138,295010370146974803480038764,3723985993964836054261940637038,30506893262560675186628515300396403,2139382852079269301783479733623,2079954477524385385892320923002,3451284598551642012118139863430884024199952700832164772562276337470844,20771663609228546569633141534510462,297429992673586770173775233,261147459050506075830668675,34684058707055683259783,265991427100947724402314632,19960030464274294592935722260123022,265990098719082874792463763,20771604038183771588469902098877846,309521021757291681923485079,2535603467923172352289665994137,163513948826649093879038051512514006428,309521907543375366842174877,309517479982480116350471582,1125515574058329688326262593106151469799995562346171808,421292557091273013011484379324108285673188447354197308128430017955,646562848184723229381931959516803715762871788586487206,5296747622998421680234864428435696734618444789206173175208,281707020430324315832634795,2069015164136825738992925865825298149952940,19797969277208054009418049148833199,43390417044266219812268589426556397608065752000863111186107826,19797810808779008123937548155899315,315254382355306989634234018549167700416305791068815249167619207425606632478362875557422568368443846373984122758909439]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1399518275413896948218442530674690532088591489888414325407148007296140395628453874796364279632396557016106576717347581028890417793952435475922129291526732861290039838371489323213160881406065221525563084268801437589356956930630416222351103106901685306183251042474886473383474918481010623315432791328857362297159773452492044755596328423868996322638394616758690663018548047899312112499051328395715472368246351484733237892794211273298455770651612978493077234496518263866297918721388428603090314210121894926731943675604733971213570367489694505610089416775740783190256918366694520145428510457814955549125921001446346063481706888119060922082644811562524992316046749327339836579758419520023643314003307921201887716992283027059249878206332241050793320108438264751327896160369678963531728136606135751098715698505251240443073129968723893368946887158671280687099672175683758264477291686446886532651989814754205712907742110278313113090815125615243226898605256946794146899906224205452706657481165939108022540278114763254126046686671725984194338813360427942505330731305688939622479110647362006247994746966995176830217738551495749092743983772408554604968867258329684115359738923385222683480820344357735455181207689863716883104130314207194813366995309354626648178003192691792344671639497547463759853360605743579675790076072364753651237466917673028536308500713356625511441126166472019475272746355234082693323942861704674832914779412929593524966917976265069669615121530735556350701522083087310524052427659727201134586194571571887617407836532023444526753325055265288676634210442213353551493940578360813669824739626906735467906307799562242483740438475757849774581793997550274840817901501030522509314456204874545375004008634099657836094838168745949839329964987810782373218807185371385396120433341982126436649361638126180210551075570541339498713078850846823717612286141492730718337104704147961462751631743275611637340941494035175266143474175367804599626061817266750473107794405251708757941290599086742960641197207498213129661706349560444080417433790741730919847240418739859292043709290984091733046939150391906621724447964132547485394167280245055372244210211503011911781678729346151834749174408962899231039099705251816688142612600301869200098631217003879433479592391640998378987479414697786568567304750512320213284131521045887187247355592158956397900717013851404644824512548070702569163629458962511327589019245237135843299803024250201278935035626201545421712501203432011667441518533457313877350539309859040802783803857713210226442341494397829873493632584790384281132123631607486534839889704485054731025462201926190475083300938416699262237183048062092315753268762302544299569874076547734415681212706583057013223611840697906838473707986375728914838158618850783423160233975776197055671473678916280774525994152612374016428328513525012618566462158216628341387058604373536827820867029380100421826133447979264872565019199042367669722158998530337707956587874694656566526625176942438848331026399947454016367160016773814554003697270585467228472056436235773724727017511763889224619152904766153193882282727680739917238081255047386426168336886486259964211514613694185481438338286515541175866727537137293202788768088980670617669629196810279300523406352169460755015630058622680422190997223083631598060322680354560257310008692232644992269276855458245205998942130263261580987753793481081504169112739761707136335221305476809062076428339708131809627246227521201296933551871179990627328160577314809715222895189183036781509372298056415441724735570196968588172945953448880519658521255022116451988028815015672020835882254078)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [355454296426628872702951729234777337683268399478534419880798998053,77099251882127616779439457758908921430824083607078,332092513111591,340888606002728,297428516934113639766052393,10385831768338971542009828029910605,35274372424055123103311,3723878399419406515654096604804,2297877871589615669211180846734,2079954476638653215677201796751,28558900509164714133691718383455891,24407338781228873671408856568271703020606200345408710973750627977832844954,3367337155829680722555200917148,8600751939835201032889619040194208,28558900489821163078004112812986017,28558900489821163078004112812986018,309517479045548845933940388,3723878398829110705291095985829,10304583310654611597380836070149798,3783299521305050677263940308647,2793933762865725512137390492602497711790039612200485989411342177653585213600976555,253307674912166329461408913289619528788688909594261397443162780289606189731502,215211524946524076824809136,178940502614072778361294751,215211524946524076824612807,62868275123024976572207051,3763492480381300654490599149516,227304324917462142935257038,23192240448983223952952221629822462084067092019270632051884153915491777233926029201361,295000774993570393043652569,374185711038468719646241177878315539881143647269900250,19481563296049256091613,15254204377536866687000707178319855,3179184777706098137872320188400,121360287634402667853486095770961952162475696316413532582590977943956279161592105746911231]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 861254721466952007160713571945444024284443200612430876560074859608323321891724781881371836056912565986919151867093645443886524881671674968274935124691538000746937873631965714406030300826186016584862826714125417072746717001602451866298049298082332884941082994659894334472765324332195191132022764494055378934070383367818867811152671234318595623709540577009582887138533532190780202495882128089350910463907234239585212748677512423263530365378509622789974720303995650879199867046917397806836797489087010014460765615271617404576130924731391101651740969990115134610308140446113442343682453309790879069491134569418973966245719926157768347895277043740657207654126188561639815433244800913772406012851343341742151446979259770328419518224495359652019897833102786599990105039426125170074101453733086393074907570810804874617336108464441267395364121887364882009991846908888788458570053124358106417437657350958223691582906585468369373652951529548774569402466305601115275091214598036985038582372509010539568054404648692830311593850213542962683433265463945457775596949939880875478893214363972432226683957044872125212538374257243290454336562495348110968255067846863152017227801769701704036622588859472190570289301742586473896954248619203654596825684031311488836770558226313612217323690020530164125560613188898566399765645173497472287612670070842515484993678268201747538351922736228107235977495278362642528311008118527624457201053244526083433125352782261784327429312464697140075800574325399888280382961314223857337515489541726642930249141738123516038446334832522445526362202210431766999697439654670136494974762199922655156831119757078503246557282924841868084862886474445140918796997306379838425561936958660479750701819395786758298002975826452985511447386955681097770503571630460986320707156683267178028757050703268614248507138131269703905086882445131676484653468604286924873315554786237958624872100057822811457448115463847394738923391671485626629409234873605541383985575900942458104807626228673520042487255479639005360974314453527522400409463250516441465694663382486424686521614264593360412636245748699764225590780015794963521750037870927087126694309403511314546592735327439968323642099235412229804977833641909440342318190558277257859892604794306197324047191606150769917503126229124015369114845131098513868971602570666312010353905132474549665034387487250878908753917416074185046293701892545913789328630760482537847405689880049826306094836361415944481881053026991894989165329076891957903805870082865991035880370843388974937645594520550188546897156953785212117473943679776390227862151494747851461431097324660746570415362447589635454777880554915040425007826437031492099788623144388789429666346642344931160968076751373750036457892332265700726476798594089010335222504992928955554252512594934281888779312145409684922602831268197094442509065019849740953957346625716276647482865897606953847025365753591628644451468349887778901243710465537958354611280503002688273742497122301643228584360)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [85080896402660028639841881043818795029,1366659066207492733503746379583384257024038,113022586919,297427631382437072156184617,41291881757572586097860702947086849224916268044394,85080409446566175342656931329540640899,143571390723706983691033610798794297478,309521907561303985727099072,20365975771641299059039754670264529,170160980676984584779034500592588050645,3179184777706134175465432174840,363681417478723826838538740327230030083792034185993805802999533971,2535562346734827625166914179497,363681417650402251223383732430945716589040969736884286969438687722,696982703249649489134168797501668012839404,38872792464420626340242225729140770702670809492870957944719792983899656694,20642665399061139092298098852805338005812743684301379452252409806577213801447771623935]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 200213905303006377042010834297490479454434277821289660273940571337943627524384392559344394896940179879305895195854837628922614289476023487727088900839836616784342613032773949653547415831647802264344345942730968780563569825376986452241232341861141306481487833549886419489591218231858585732901138797632573666768715166341524700950872921145619143415887227947011123233378876640923516901445190385572322612570831320727926890562046062028293034853078859116493819143865924383018578546365678286439017597770203491786186487435641171782094304973266604840658627338487317678271801220956518389779201758995699964234627290287966244019122099293265628947628281740817589368549609764617500881604186438730037713293088745076150857865048065707113244641962665643076460153790192481709388173007625445455565927309571179871919768462814765668154777578457175629473294423298946917488805637850295291139131055453847351108163270291019621004479614278626765445710167531478059579350577585368749648152279160546663817555573265480153167667301448845778610843482005489103007620702836372910891570184453174070298728799729193019195112424258478282115849023804898895757098955516673239518589499546235714464814720353633084060535625490423858228051386233723461215411338775655652774744349854611880578402997076142486250535456139268030867431083610413031114132429859669910885875701889390939501638952507285521497335193010682032934282424393861442095123665884561321599590335038501261354599037380294009121221715474498677422559163127190689046787571729498603066989771164139059879198036888891061754906343687748907832077197002469572415040578028474964751751368790938441298658160269983856751760362940842800930546541524411043786690687591951296683334017959369578069260596432070279121994985597402807868620355451113122718923652665805062379142460803200138701157362473634291325440985796584424435247760756242222252289220760686550942823866865740336691890786950569294986958345815821338934021105592934211068490773254250602618310603593727815117634921348302772805607536113830865944326411112406695362483039163292568646083493899487363185948912081843122337509040466238412268872484093075787100370914648897101189718470430937896000572422093226713109698641683908933126192916971555044820633521226733911931341028568763924211893058466112563665873599624973302032898088426342035288528811240785628967171728000963108387813629110194235712202544866713171881466116579641699434089980859912178332006952214628142203048847178116925138989210073733929820017564633512627392498754976668106468415033350772356208580916651787233755248078039747573008543632153483409415371958313577890090942923031880569924544624482306540993320385717695374923833226216998100772186327232139940192849961223766449971480843577002898244829482319328054656624878811784837035326680636612822611021539881354233638752315117790044249337056825626467697423484573757527222368957486915505401885427885222150720477)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309521906696472113339322948,302263924560206647998698054,2416724941175538743136236753512,204065265559892150604193644999217171898016523761321901631646094018,263307447483628402670915270840447406736838399585781448900478587596,1465880602580131108274844881615,101555229588330609163981520,696981374021416007640461382470852866134739,16771336503528364846031643914795314604437951213,1685195795448803011488907556102997023167046123246547083306539067986684,506845536587911303994692120407728438041379622499004787098814862083,338263096740800610339286530187500943083285835422454564,199128751887928532477728737451545120383068316164421162041600267144,207357681064187134665450401680619207884876520831803095236181644169,103900684614372487206147059203185660622469427106038811672191837929662416081978426327451485963022652322,1523401555831992014473721340402927293607132390520120377932536818848684,297427630913871382464189358,222460947289065810165519280,2816233695344234620222938546926713449315976695448854767706169635490652177721349119]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1852129016954919844121233691504758643041773304739750963020865980440392402155310369985268839028037689485985892754892196245489565843811887540647792888753213030541929870040418967557888204328938038845107365043273816187293788381233922856724503173576146630096747903492622620525585168557950667843725098428015679417923463874972533006839597974916560094440141490297706500322031038938367377786581155085973515528028796381228533961890401537644677458957130519232690400918339339509350722747392661419708758073301722787476946598668683237167446010211421098391418660165501375344879232441975027246443385225788124643299586968617473121911103653546228522492600299206820804010176625105013743590754475367299963262468789095282264101295693351344413358695997585651154433335042319405349320765003424386389102375107752372014182415238448413618005880815572527336407055312878425172513122936735050217511498099846132697957572274619853906797433310834197987220600989054909122824127311840821861408747322747226188963912100423227072551331792452941732461741615879932930881275197204956710134963208952611064929136161100982639040673184510361140631136047877887911595811154573602707913610183597841012302415107439481928926403559213902687484837711396686872836604403112020834324051032232984320490571671186364586377443993076985856833396028285740363272853687184983562030798767476103145999317990492807354253622897136872639403187939784001688497528149276111099282334130099850061250774423449998731671794157831428119984751459732064327060951894681307225005589814728716079824012929674970246354562731257015254320984076955265510692474112533704451845228686255468529226739818285432238110868481357595631357456969052236209911545118224508852277802979917842477941014585739597708120883903951040981452921309146686653677907341089500808545736121719590697838855669227260210848304913837445748373208575535358841800964147776684215118240473734090289321064598568710369701564458772203498922799744346266683438814890845777744060597309274392336977146944461035507594438916352410990531479266702529465148889318147604794705942431148404700783971963133341386199546983299939480739318059899877414212724115878286439804647245882906830967294073468904013389707505139433252345202868944083577428360449177696246801026200304342005396510364804604238389752948267613406272144263226361023309608533735550438273255523937259619068210823380801181811748708299176297728682951873263950847549032993893269313314401633799383259455640828441404240066607975252167084022316662510367495209197616101731876840735463529007698172973888589497386334891168800582599030724836591816417894034920144047284549876036714292716383620487774750789896039453650650569683571833521956899592680171504810260692058557872981359484762054664570829734700497819776970409097538576496185950992215351593152444646887680580995035875948589664720682221800457286498913406168017101662934107056011997616468)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [212295199244106827718911010380931012775957004406272069960269714451,57850827002560726193172,3783299521305122719464814531610,3644782009966909983647474406427,696981373615767788967665741560503438693514,233955243335930953367348563517127808142,22700452062601376977466362105709280157276422757998576418575543,14136461700855875510590944948124267832244307253636973843291627702792377534,33913100087572523981766689873876160,85080733846266708632088552369308718281,146231631844632595875175642670782010571,27747218061667197408461,3644784427818549221701916841168,27586226269962689858565979925828820,227305210901653616742782166,421298182894696425475355041550875752454240122780717351481117136088,421299389471537190296215863814083039291376833389237794252509304025,34536322565486463112413,28558900526089675536221329599485156,3387157494051966757516339893477,265987294922151439010518247,30830520495764186554722439661016297,24989077542822864854470064651556075,3549146580727157998,4129915477421837873158001612016,866419994678513,17850590534816694935412564659426550,10142403245063541571758180453602553,265995560072326957819909370,28558900489821162807697973338232059,2911884887336058331669858370192708266827961489726198248409346851001615,17526081796417994928203347501470994,253901430926938898808395028,23964885522705764887641849947006186778031383567260296361568315947837117721,208698694233674632574857093867522315546,1257898213499503969488221263132,362213089625628205457163762941228787711850112017323297,2060145019929353439854069306659,359219934272369068439741891926120743834358203177063716,277816521605200270749173371189756319013,281710119789571284071142694,2139414289463565887338894284076,2535598632220019807639113585965,2535598623364970281461831849262,295012731672595384574825775,1034580697397532608596266224913880321643827,696981374021416008849682349984063517513013,28558900489821163078034899139024182,1822441188097977417226865104183,940938405446855746217008321848,19797771170528532677318195191371066,19797771156016109621097509833823548,17525824338735171113240961443452236,17526081856871222749514195301324109,696981374021416008845697781199944704382289,11151712112845340789462122867077162191831749972,19797771156017880778713777266513237,85080409327713050205361769213288437078,261155132445660990427256153,295005647204031174551426394,261158970233154638063097180,2911788522656161824095520183645,2535567196014909728527961314658,20771366353693719840076122569889134,309521021180690184077530480,83085918346450797260202215567088702836,2139382852079053137811956061560,309521316328595364503639418,3763491271455481050865130689915,3763488851832612105955277460861,3549230175824270718,313130531208038992467875202,34536232504480978457988,85080409535697858466352200908467623304,19481311094466365248905,2416739460829880829690985600394,1198462580962195445604309554572,2416720112407803767952223393168,170161468306633891232992272972762731921,309521021829408666232444306,20771534851374907582130056791610773,696978715322243508581787191930305257690520,4100168640143597696259904132505,309521022099644417903318427,17525824338742845138919611322619293,646566867894067042598236161391684016604908874722006431,303476393019532904718554528,170160981439642705805553002976970954148,3496039392091609289092491400615,302264220284781501362623912,34536322565478410048937,4129879201086446822859093988778,11419342833299028947884925535744638070156744109,9679204061322215352506456779446945222878877118,5709649618637826517262840260381927740719912390,454574999820965605759800775,144231055348125401604602934817343952337,213351479155282400882130539420792575449,309521022117447692461954523,85080896155065975563353873184518591964,280501931785632422989288928,26043812374325122532102581649200611,3783299521305050712448312399332,1686840865673287526726564831003390332859634114894811566504409016639340902668240712006680073727]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 846710667283872235711343372379074126459765016132193896993101330436013319006466367155832218096953025798092338451384640978751246100544081173065575353815042452063992522364802132275178845689905245328082332757272956131420266654347862471419761240739952434764117015862530776265644626793789089273848427401009988791232691910968766040171122253809734764225191132526609938455387952426062754067117482723818119824462611988224225026660432302765990055711881870008582010225949279716463700854477323496169506704773167254388357252534584410020409119942650152687103260473247873578286690340284950551342528429888948876007930749990579664683434114667703268677577398883349396594925622309595519937579873178031872596747507474574704068498460650990074482363134159251140160586516851199720757646101531942476447825566826039655098478209279184896750940278630500448752434628794426028814910841847957140835902302356163780144210792435189492891271482404707148068777922697406597148178778246875234464458645971067871196067227478953699355564108696338992053030416694544930471640161708123719642977412426278632200771212670914788224470538835574627378441260056927530714359702131636417232854874859619599411683030220785129364393340473496436202329216299803671314469890057110946723378059748655035216139304413457097790274674171545469957023801247661702880562908569643359703235616736355120751556180483476749648981554642476878823817762985472208011352061065005821203321441251431731896295030959716096668194007972299597789172677406149561776068297380936726354599962647240500929132117336780333954285810503789810630999936517398830288204167239172610409380980059221793197680184534614185499287992524983895853148533917746960725391329157404950347835381647666029018676554826420717453981446435972562019319922782091524342054569060197505169185987638624247508830269099793471531715183715452538579149063820404720015822457855548917793219748622947781570547339340540156201625146609591371391588348429905053207093895315123531532096128535568117035078919882306555021446584374032304908343496887808365043823878792516988233676790592937286844161670792670541164545019037061729480652526848702197377378668711571369783669143474191399051373021785190737786641522850643033907288274552284203605428560590693138242071441685573380374669966758948546793120168215715901622118642629032787594581350580540477101371163711047653404242174224411231117785496332779313852950003917706393408712852808948166799734410032521101221766651162508993082814974453697128685928478036747152243988120985659873230122229102206809055865931155121297801516581731790808665460267814563062218843473531414826272447171447700919707671352497993954924412382491056344854177872278598309692019506139072451928866874964047376838350457281064840967972382471717676365998422167753874744900536697598942062849639078857663152060320811667171133444364313141793337876553660724174422055599520301583766045412598668951413014766389008983368109443403961511456250028333363816131230518500044832295727434179040724777344955738022027026643524597761900214322076162524670097368286840599479089558363667209197797480511567399583477116213376377978254303575394166949919436885430526460101554515180229093135609047693198951040484023609999409119308844)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [696978713618273499355357021874203723978259,696982703006042657753380574843540115314299,1293136659683678087144961562232299833111827869521172111,730375949026714308992658120529732577150866873262298773,3496097423040212474247213242008,233961733647573330970902385238375159460,2535603468218554270909085996726,2535603468216824822681478059703,357097189390764312524605778977050768871314479579545887719792465655,3733781910583005487027845093114,3763491271455481086040912353019,3763491271455571158033459762940,261146278386880553826670333,265995560090341356329391907,261146278008532001342773030,2535562346144171509243148293932,185962104056957248665874341367752052226261063222189381073429223374,261149819783372163344783311,2297877862733449157974850951144,1685182628800211817646887847398876288398614585544329904507043279427580,696981371668339543485387276937086194046975]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 3393130376625149907599267801359977843857401204850274854971270515420990324215304037221430971510828637642098744297960630619603845685781844448536784320318808986641481414710408495262001069990353184198369130868492579677789463670412654028389989767685896864591077085965843537539028183517125137612227192448842679203134924575076135170700191751871209852882585706456897192410593459984157551068295235087098486694680874999670944314600736478010717367503854044426586434238224370483392448263978490762512162291077462045824695045614395903363851503115741314777314338623323453862269389987461218565934287250146896947182728142112606036551592810170370190815875407345963490096371903463269117665533296062128291894071448509726641644848559971891313230760684464251362307046361614532804813944721842333345543751005467895221031525097389446693692009049019777494710557023435297625888657631674514518575243958097111414316632222074014293635258911945409649305712636215208136858983516052697433185327010259547899276905293208142758608713905781891693692450019736152974859844409068972856988267822651722647224518542451063592355764757412945591811248654929859634466349635344559896254146609336467574642352584390105883617285644809769925208265265633120030381331190657139853645946270161888126042043220882201717844927674492896123423466155571448679820966599294313175584168035841626552572767480306016554051880960056300229653710388546837075651333356968461598493361877024130676021920182156303695056222011088636850168771215954243326282390435042391263198369711215855841389153612517553268953847733124034525464936549621891979436413409650137322497616800888582431118604745763209644903534642555388914496392307037098446857697393108581111340913919993966500412861269715856952619314852430219686065346764424150929444709446064566183650341238593035096399065451717821674460944339692621306044971847532221605403941632716690144806674684857124908035213177701458155701958279576406966697997549994345828396268890968429218523478554366348616881773746187312446603155168518563464611301311139520810114709210596369845134479101393481414123410427205236928377376458097397099806038696555939326790498417707942882695723985330538739785765600470976744456026001592218447294863694587777682628772093541535409551212706622305271572541336949771297163000992392297601984291499832132433960549000059754005473472204631682271140551512701199243094564537874087214819222817348912201619140907416782186376562456606336110157813383512572426847567081400373620535285949114245288749774091896247308701358965466902740656192166551535539471360434410305655179781380319253225731321982106876205937871265475500513946754786007710602726550584376487044552713857218046370279823193236413964401151471107329860109318387272141371705994680505906511520596429681586154329967569525343230899725035786891130140605998688746141981250884372343267425885862883893116)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2608817505388112173881262963187829595546748116682842472910302318752756524598581358,22700452062601376977466362105709290060796737059057373144307855,11419342834629717435670828586998769538481215638,4305953665045813399,25914941293021045328865480746730386510073530536288759404976280,2972677039846906009,434435903584881949689577559143841478968976327983143237198255806618,37783165745836175874203,265994672646913230212192412,28927161102461859158173,27156814112127991044254,32911892086522309957792,32469494366986883979425,34241048387993196058786,265983899748374183834048675,36012007788691680155812,37783165730425295493285,3723869933544035845960016648358,295010368921936332549576872,261158970233192013135501481,3723874771755891354516119673002,454574852319145377717311659,265981981647278481251653809,261150114426746624975329458,261158970269229623964293299,253896560373899528607062196,261149819783396355015104693,413471373767621662277949622,309521315283707463119886519,222464193916022786269403320,309517478252862543549978809,3723985993964836027870440347834,3387146615047755792576671963324,2535603467923406563660082731197,2436527156283483226676721899710,3763488853161210035821708499135,2297844012811094458693144172736,3367459261470054914375728945345,2070083603224962338983527733442,2139414281789306021509197715651,28559781940611000341638938524408004,17930848520775196220440383373334725,23123214749892437849155330336512198,26043812374326155910078478030624967,28558890586300848794992708804434120,17525824365341722594201208133277900,19960198763676741543545741379393741,20771386279225018552927245278468304,26043852017422370636793523790076113,85080409565396324542186070927821396178,5665020908972615375894433034490618513646573779,249922448552422044208484159472370604244,126291588978356365786490441421923309781,16771336503527796889041511400633962336591042774,338263096740800614991827924161827831016100719233685719,207356274674627359273687311841289007624973310130281227339038087384,855424878401754,59621714433636843149531,114094037212,111947929821,57998473091917868849375,873017064446176,881813157468386,59769360522993985804516,31878153758902320126181,32765308862096431929575,37780733498543997507817,21842746636452204697835,193450859274640665521838319,5296933198995163486057615322868241845812575557612078717171,303472260372298475667937525,285339111073832814094211319,309517478252838351339837689,261155133040171328833476859,3050387024349236269296121993468,222456519457936985014425854,222464193483615634893592832,696941492394576843570999783915799811250433,30831134517649564064307393183242500,24407338781228270947042616177647266116153810187888010149486541083196676358,1267796893830773849479407360264,1198462580962231474401328519434,186766919199930102154062224684907026699,615302306143272242577532168291425498749196,2069015163893347688437581208956023376337165,249919852403992775761147759165726054670,680641836936118580722468741052016205256975,9817855000187427831535869195475217,10385792160306032874743317551569171,61151384498883296907039192653349935381,357104622165920698004840585599812171300810021981146930993343060247,1203382021391119100291639982768276772772125,84413848218498642003787157114675288350,295005056259649692946290976,27666464563740175296339029747849505,128623027654649400329207783175858785424408533031208,2060145022143088970226807101737,28558900509164714133658722028542250,1339513579948089040129841248959328083925296,297428516934245581159389489,295010369642650810051090741,295005647204031172940552507,1214212566070311123049417687951147717908812,4288379048182891887777912215885,2139311517338515957516159867226,10142403245058523408777011075537245,84416120086069619604328332739973503328,33832327020620519832999479015528803,421298181325388062168357670186772473778610220252041378138086070628,22700452062601376977466362105709280157277160699805923088324965,295010370146974807775402350,13174664692074609533744898563574211084122891455946646242523541800084242111149568842105,273241439523078646429669756,152879232176882277075528826136543385990,163133981935282074445582669613065911295842781973639821902993450796277673110041312044145034,16949568225257407206564939674668450489925261778,185962103762718104819623680565608041274151881240845517511941577183,1339496299578436233903888876517266375563744,23964548498685638441974758756070385322292415021085152217893981640676760037,16345020531828856020646788284116549222786390715809045460994554897602337275,187505674607340814252049200033005610596122094968912283674156015981825738984922173369899519]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 62283536496612664521979344223566206194384407889552258536407059396039121227125827902276266195295905538334668022180243039732972454001399012544709819518098889686801494570370207183007206490340133960999965670477213428363006359908337302533003500398659685512653821599674456799295064690598770897670123205532887093332111639785864154177004891004899369783336611871991034042341924867329709696922572464642440307427753762837101153409241215558437593863452451032290242107951475084838151573174929965420730405962872014853112218866451640249337881646546680809394267302915434205247198177988096761104405893994115600050605226897176684767776841247510624828689106747660918730475910824122909126958582624498880188998326642211242816978715194898515538230137154707801031175609289269401430943196701183903993432068694466247310065946733718557444259156792408165346379461056237990399306195535302958822375153312832974786273362786068004543143949098326057342432969283232374686213403655810974132415662187354667816154619168484671055781029530325689480435273185555345616780245086019172966023941036250220786708338463712835014613288079113931513966211331640718297422078056053128202050367900410884340404101350337372420159851568774103783893195802347770004193844437980003794866547165801000713842769464953939114917307587255813478762455244332362716156292246293051541551199418349265417537609407113717250509586900450757841798243092237090225951015322179659076618031197575182545631028964403960797842963850332188011290024027602345739570920119124996284610956182945748170977616682007488024000373494969904921017628504231102416326914355855542604723892467616499424332642552937951718127683549113716793243807468527432612894100583740447816100720119474451771743024279488332586349971837922712950822879422262995640837754351225623651572002682352275412538580283557550159309523267244226531755961821785558579346182020746483358911060738858032998360525515097133238874085341000139568426748442768239308938794317168199608073685117174382346126177622428097326567692476461901005015377258745641564388125937799812059243609665329124589631116548202576747568172957577093554281048582119500052780406619368868453825643843907640735022101718134806105273786521728479032177401824523735400116593912734635325333367083452662631202694806836517163685953031874777564191168104587843819556902310351957396186331832935598443379831112363655692899247045514639390577964859351895109072582591195575949579108526139343665173367175584930496428483745408321287641137672645611379551859289845267704575270551045875414673130104858742303864502254591296832682751808658029765262278473372872105843362995029168699393369902196600731363819188655664571026602334241553843592831224712290818780576921145542850029181224424427627789687431180182902598311257868109889670691338934859134091669725672816256695020264167106843380741531012173719054701231064551396614060623381128821476538877832046726304537774915588044456651877985322636025430394076312346269457134166385433606768199851661570033895728057233996541573944047937825209911644915166866569622893745673010550176172741774403667533920396448645967671970693694106395524844824969680041244931461924749087224488801565318357657098878355678635012922041320887740991469211202500577683080235098044493672284998234584504227709024409844313814349731925493889513739217945079986136467701285946740000482222065)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [696975387951878086046796524675807601908245,696982703330491886769607320324698272684567,525619979147882,1181540805411853203137366059858648229763693,34536322565475725695692,22700452119472424904739218818719411982894827459304859720112861,10304702164987346168193954175965918,3763491271455138766296455207649,23123214749892438353622262155467501,295010369642523277441129219,14136299919781299690636594736918962553554658477417985204584460412858555391]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 76912008897515759272671097540305519885498682433444357205265001654009761821934505600888142559479365158031360315721139644876321948269361287673114126941373494462803940734150917958356611403478749878420248675453768852292581380813329955526231063648802358309537540132411422060559063357307741802689071685541612192374987388827975411821279761167634458798417331832080184653232959987476687644305758809804107685119859914402604289870156823288457973475760938911360577952673298338752093978350623866893996825060411497757229808320421866609865576232544043292536616222618509913571367311323180366915923402731432153202372045913311234481432811066508539950155012176949625655547210359335149888006353047999937806861197213499740229504837110185960001237299438853366154298044954488147233237621365355660534713333713326953013239411018714684078347828241642721160337993705869938041840657538432259922965759676739750322665920530897506710915201403645985675736415160311298026101946600672654738493580722548976764259436516613063615618543751676761262026294161984022038640727271728350246386885098379873745638476865912459754031333695694940610889968313419508093722080932824252119206255745507940051817265225498838811453301339209002808135897943744045902463550847227795788358345073902371770893879521843655137094933610190370272342944801975390523198206675707029793934734084891551418537761763998116568167096408768918733994955015587898599372215646005039513630053481967811556421357242654126689447996812262797446505944674578694127974465566454368828242151439595716073926736547010002678638212869828355351146648484550242103910294133406316866228547330430139807286625786398544624119843490231475669993020434313520702563883426174918430408959864023161872045292844277962012485282631195053078455063197422615363530441701393538873479726947634188124781454835789568148734488945990283918514101392706143824480933136348026596404834933050300354899763383734933720391323188067395422911699611642779631351937190736631919082060600500536322327265681048385164042973569837266817045981019798862347040586866500600297779699521727415986814431555591298937279120030109610684033653261644869289258252783228333969441162608244072813615990659336221173442334861281439866138010293819108215964294404640398103719777127788185115503868304556181825012288183694358721175103448868454971440152416631634357196180776068676196393755770711172934700924103567568790657170957451183318427992453217432993714871361869060169913097498085707308195349363644956974342643319699657215259953055431783094198862610069420982021193463569084730643623783184859554812585127551428080989730039084975233708477445240337895368138000803586098451112967581508312826094565378846701429611780621975601362089821457050780415007206029268386118405845201577761627810931414744107212388630993666969491035063689072648069220548651572362429110191424717324089868451891262790777654474314437759933798684899079669226936909)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2771051277173019650569624280482085026064857945922678971428,691528879971508937412630708768822911065125,1916614522122050365728239021614737618951206,207356274674627358542936493175837548523130893772139717511071816743,2535528496811518125377856494634,28558900518836120690606541751966763,10142403245063246333712832389962796,2198811229291168968606778940461,295005056475738919154768943,10304702164988674459927425531796529,36012007784290412420147,295010368435477202705603644,45677323475105487156698777694794961845349824158816,680645160006068428930598648413901045029986,2297877871588480788506247715941,261158969836807070031830119,3179184777706134166669339155597,5709606065818417434152527358165788222110588047,5709518950208928896693866175994349656134278327,19797771156017879625717491373464771,1808404685000782325322317715801250557648167429021436711806239987671410417542257867,2416724952244666249195367849164,253896265442083553451728226,302797146256072613099718145021498325208146018165075902186824031638,27156273680172707110303,3921902859291987553542083042720,5709682307679584487682053929564520142815026605,302797146256072617484223057014207079819200516313924961154621660670,5709671415983845592662074771666374812152815103]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 131450339403520715397739016914091437052142620879302337664700633138789210388592009926266746602328564928364640128641498575830209374563678224523075246574554311025213078727372794110886751956340614303278549002383100931252314236490351523270634720698546198935272128455757625597376300580970272047864901761133287257554663810658313109509235160400158532226490744691341665237056532723384708188563921327993944884910314383473789345664369659847284718403120945214468122875631969384256016534597594587863837487398754329689208175179507120542959412899359957260052779488378999264845242152483497211918533308148883119219877238026552087377639098520015567474071476783796852110936386543630883319697203884901682592763810658177156065074828460024326789590513718521035394777134484969660009402938010690521025288716503563763762158566352885747987505779622679193651881201984004942915787462611675939890162514149729518048787787833601404939382506722972680580991358390110134347818004383916291541226506861880947931425262818512495039401188126545273262630956791586471659059965010212716899479141557914742823093125317255082769944569205069095961657782055036185710916209644857100633335727961256207732660002052333520101173956485632289945802760379248274823189431864249080807106744601730179042019041452120827389671665964848449225424952184490348577409343321053681395172511154515849765602746667998690406801967986817933904975000454354600092840851818498970341681715385810818784228665314892973717284659797956328475610122130735800093163720030218770039684440089010433822615777957647130896416775437524751699417719414236086370902468513891533995686752354622631012115495484068959433721346830571703847162605180151738625482436491968525968525348754475426266419686784419724020338274665446938591561969544696307599631724146720136395753899402230590120361936150304730352538445028652648658583582447606317719281514073774977785099250597437056672853553270136692689484183351515164693057189429450222197189528095077649833661633997073421794093481550177515576422666206964647282659593290529157070462736750556756902304643747809140863125990987781377607487835280989574153806273131257239805854189412074179450288730719165601908636798045183678645957031119957016123967047978687874298183550001956491186906316773785175816616421073687416589036889956356765366717518759026775787787185648275955934243922736389328244001923588652972510229225838700771404568735834149996081434861997851719854492742565706153832954108544370996853071143311126813304388376450644124681142216696044722607723720779500046718679141711621916884093548115911485988789333594630251846893987061220541868767855086169417479484118893740072190264435293237987548262229556273948261865936552640916583102795210470414923412207623741475260090305446750275871048266232818360653517292619025347100020412068007453579540163531135834219088205723172849803333544225994108540798523859953395769407030850964148111508805387224730324428259140566940484037162049850187158878820253056804638207074876)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [22728766788543378644529,1822429098544362923278727667297,696962762476675882247957647502127163006563,36962542267586988056329535197366141782625924519252635513413369,178940502578043981342203665,3289299455496459615943814693146905855479659761145590450253798358540052,294996200885657632695410469,17039175239502735727575826860629829,3289299455496459615938699437416247695265946864231083459685002594639702,16770857368008890353983563540348237605952577371,1725635715449528875391166694306710566851430965060348833082561748426638,1725635715449528899337505735788983680275218593498532750678146117164988,696982703574168036743981461126198185713597,603026314080132299134632416394029006162607449897860348149621431599374121498521594432598728703]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 564791241710152072936285998901338040951270186944376557463576536688165618551644911712083034803545697493941656429054930515344635162295012948819948623432411428492943625879432977996885573329689461475600870490010795194456745465047993385931050671176773459262898259014512077450547682156495044906826798767254076251120490463465587620471713350056486054448484160058613382492911870222465619299102265810610677914065211071981249033807123610966519242367417785270783528464734515522515459460532836505569796702124791243799252892552556484137807255861370504303606380825804480868393759652379910793441764214001493011972098319918112463489379361870014598908771276188052817663313842715957335940478232279814955605278190105658336618437940008896380428770170404087699238809121831014367047499846871361591785629489480422606900178047118015019288829389701195730328837631880866648153906109542578221377043690625350440142790521095471975907668610183100929557881074507887164670973251426279488877071953213795158112558541801084582895902056312566162175118003529621126036037111225960973481588398300809961538876105922714129128723087690297386792082121466314073182918219677454011068746872581054505673170074444748638639391483553498477151855100997894384539038107526578004546477576747478517746068434799701950047377074148688460036748431136030530792971264934745855714174690254210871740276663341155730886981957086612893198728864237548768952422510576186806013305104261159952621937084346618502727886108094656445381268599074662484299872678574146684330973449180774555478622200442220903702429002544252650744681364111586239986159099399414866512132129489372713891949815112122017238325984113388915724154378650490534612802363345186875027756340500705404412684829962622542659768455612568225176494700008791077785166611635620007496413553542382903060091580239264317571872289760209135222620654957584809769037060490284936622147277243776889525370301313861946027042665497820468444738197942313659919194433982357543374972866785525326041056425557050449313540671882186400899443796350445354989426354855805389565654694608636761412834313911302670037393825805056646503607811494586470283006486572285878086707528926547645275576900042800204516226172572670968584673903834717918311433013737630165713806588028974523591431230821528603586303325009780463697150122121938804973582113905080145832153578759618393196958206876762913578553360366337264286998236138146769167957417446674235083701122704019738174084297591329836840644223585850760896173834013105964342043068306087303134298700807025055850070304061828279750301189033288846342002734009592071664099031326484239960269780640786293599897668831875350934275958257198915896725556464592523665118281928208772522043038890664791359328878822540229554527844433991676367118431859314976127632832762169792470776997830089529778839272702242048253065182915072244943024047421408669678633923595360915316882206878475331052087400750186462247905797070540755178092)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2967249630211718864407073519401924615255662248400301482306,23854592356203664263276194440860042099732964853526540421303712712814387526,1671702655467396681389068737009441566827851137358828101480178442985849,631625224633337783838457141342286721212859,185962104057023102102998465316686372452536524689042387222101647807,5122595579336862937976084601349058429908667851408255911077698290999745,20041041218137597158871465703989704,3451059135499338913823402439260115544574734112006191971948560300532172,26946129900194495209048462246769927529757805881930072762150266954448265683,8544950486743980537011664141370451440566699730774019067910758014891917130102144685314657137091071]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 57812990885716305961270212042257011839181242853832392049567873009724682951299664581336941047748612109134996914889921078399240339119713258326129508547274018239200604688845314299667406424782772617546439163725619941106107918293811919490622125925308338574109310688978965145026335662970298516960593388629861762980809697806822210055675684478400174912423925286231715578442180969632506877160245777620923718865026455669235414674976218564923662970073467726865138846478093149314967918954154670918190491143100864462343634863922321148899732622587095088674245047956991635251529300939295569825520841599544102806113844370263700930223376756990703230052387637685049821594702674736169619188824370232109145248521617822871973299295180011425895536064852333915055769161843291587069534530566796116810514156153690261632318089525867318853905533421627153443003405453778916746829596133074072679841883363563504332128251152362500863375001516515927225980783804992229304548331906476134407876740970221059096638843889292803925471756788312304811795323102722839517059189352392199740107507188073809679126383149810694833422421437942014425414245310254770940586178161273242860448277222074070874298763511786004652745939948069574662159725291847479952474592535409770042368552215881873982193878772822173253605048427512414920972650227141929111488574831379421566724259925643820471289826417058083361226641839856506627947852240206791742448786935846609993548395276362264632272115048772931853635504074893209987441654550846704494486208985763894666226811400265520715522978318555691515154136986146898722488223517875442323344390551668320344571666850611533004451622472533252982168693269231687701047931607841408208701817312541040854242052624014516727495680389303543071491080300512458150242851710390054319590400310190073870011456789038444254909583137975893504001477806893250250631133144411130865106655695217281351201986248974453318558021657803040250531143086316547535857659912838603741378912206961752326570952851373798785458460465667082523937526624749181526739417736447268184054953148628031554443821412911320438268054782810590428594155409059096031992677258662815852531034530832949533126105894601516649816581028268696566529705008968876903748258351042584887241388594362992065593698473719627513819475628472302911338338298518320646081228409524915301861906855763785415612114124713446606897470025304668549547571166771757267683564111920361740538034430496635791998527064177391816669998807444638888011558842297304572994865011448846665716557963734348267040564519787176658054270950083979703831795370180440294108685575174220982002235022342530535518144232877589217769172805858889909424216817546441782144639214025700525793140573977952540127973562573669887079163553923666795645659001449050508785202440152982992196313630104958952760732599586939054934941692502507218923366813869328453375172587264266196422881165482091412)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2771051288499791155247007926818013968717065301556843668168,2494000777481551463214322226453128431389832629227507537362841986556683,37547023528095495149840321754410190529126453943247734342683057902150116136,2979432863877149323061872208056682084965515422838392872351463297671998,19797771187438735099141446534193984,3451274699207720396443554708119343067911621868740078221162023039165334,19481275078863485690796,114901268556244799406087998331129177500767136783136431854145563253434059482039,1904714748819099461042421686377569302348869188008730674902921975887810276362707912,994165071637533275724667074500218462869416731843373232602826056911949250536702739498762920910,3289299455496214356786496068444434863981558246756397485103952291062776,26946898238925842721341158080831131793254194483178701715531974262024201212,127825489915229314690998192730003252149404182367774340316877413229412146594011366595912703]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1446773211640728918408658739432866932078258762771353455913668810624692008736837375471530788761568530169099391898448402546502905143630202601884050143469243973846844734117544571766329687620127971595631446559463059744656788064141270085279566906844621007842391329082019806134937018427601885857631795010443405080532389713973810002736347967185224148479900511900688641191156530604972550363878918319642799435774630893028223991816807883769926200610404053659609363713080041011716310933939160988974419983490974963659255127096665255151523418134221655374659988791530156608120460645284691521093387723853744561940821314100652709668829392890089911020211211428283570658883530914837516303218064321164937625245797933222672335129044713237973584488484857968925041462089325633881546484282629748756335642232640523933083014714022284703452880442998433934087871324309283069382205108691019832851836893846262258236012317562735400563877475123882177047658892297756381880502445027459276099672418501765205773388334435426735994069962112927601381250893688601086562538985142881993401779188742317520957653454110612212080185096026311011499930707037857747658081403608126030818867257477705009705189916568458388025996227803415121676061058886192672114590950509256800300630159335734363057525208325917738186449507667660578160690544219048123499606542899322752840977659660715851120695374857238365234682704313245178987723074462140799097760134602181209545758086421495871360974113633779244571045370145124524541637452387749818038808781210301864974941985188067916696362084389327878039539614403735376380122047596789315827311002615466560213118856213892012331547028180519282599890641378699277363250299164854456798394459663978763400832078373924764307421572913001454404436002972565232463696695370751653682061905095544318187693027967449719789944756199446349400525898922155897314886733608524714727302901850532236288025996065324908626222062659734323700744834791335322902791432615352823459066682611634814506679593382644100074567818184483201135653639032121316307761388899155571230732967080116234054860562982494362177872011087987997617348068771419027372770749932643653770062099693758761187823196104018681920963069493528282141363157799212964807901211646933270053214898501778814175978559305187153152374564825631529451199640928215488955065101065580932478202989318581015622824985240300599867660089365330249965326365217743694646007792717242056030096493380651035491489207371169019835398748048013447953114966931491006090626767697491429418871701403957321087854914435776115707458135600899335271165174467956264309728010586176027140242764997337091928330893393571011988179123750433483592894978728408485542025773525510028349508956952064675970581833263441802169959759933686882523118361043725821087979286985594986616446123916773534287384368178091699020099564598788725205844142933323433588125737180855067554212)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [22700452128451890964500286348162851595103670350094103866664026,338263096740811512002937368902153896426380897498522733,5983200854636724888737355468062163839425187856009205998862,3289299455496140794007379152525544486843108494512636161368538606888272,26947329598072517057961215743582586049431305202825250187435875766572049774,26946129880445828854490353061411213675866328349898447131960466655915959711,2535598631334360073257547163109,696962762638935159077170974856112061310439,220742475124729135289683983912372486565763862785783448761483583961122088576507,80427462265726309700875475756262647295]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 10852073050583174904223433286184171344139671303162265470375377063996386131011167283918178753269139569637591072661301525632021875689805363323478486258256964561640586917873338881882037779129985884070562624607008540321326822340090358069670052188720160973182884041658338042220005590408681058112025160051749445824640192324835832232061209905582521231826644688399241986472673468789350601692478702323523144575250845655972212065646939262147071741390234378978054560208887124666403395449121020468743220886615388626205924689174877154449114654124232379909450796585997121079520737707465616445724125186711717800755984437636276097036210442185560089245025900067605532825886772663441985071866427091234932652638080867282137211442187724170513752258435303199836815276760023081254889796977235210468385629250910808276015013883971557475682159855744844867640337860945888952245177403009179635353399595924232620496475316421497273794242348988891051079510918984357092563367465181353487620563202496139061683714527253154959975284644787158793003848095836789107299719926067148964286929822800305452775196440191368916004682037804061783103441275671977510813408197059338117324156204904605478522503464976930525778226248500138371661798742113235821502865025448525241479261536110005276538924411548814358425320281142957632546137615479899032054622246722587464283717762949736664345059106873622413550439164927328613706490780239719752127572842588838583621645552527008001011238823820901305332945940064113895466349460707538257971760018575360663946781043180139293921302987732878077426291521260182076217500218753593363529118022580413625572941420562017147032547349210884888563547993594471269674270351549570792382417763699880491868379566488669918561348581025269510434142352167403810972823535313288262010807614387042654582053165340479089971781060570590133508031377452450080058928031705618187852361237640062916958433756398443506886841576096760640797887231342445827113910003298123578199649930660509570023667014768015173273653507937711522919184700283953198979100967735968703779930217532068878149183626245936224546868408544923091548527366809308656984756175145904723027150780180579289511494470602877440790559049909379639562481306250821162996577610621913066209872211840845966005438451362896610315743267729024050490141469854126490625341609011213899341467752232196791174649494964091001779561925729149254536342774870196573755911802581865485552981510773197252294715551957431913284461146590280119332361852990636503092824930098300812951896303449650079349937861293867504345133636393253665122807128250006708465297296211431686027809561123054271413219198537987550353952144040834543480298734716325190931531255602890033530963485155283358561794935097160062130664152207565446599529602953943744840047218021818585770436056777831873403824742332802362453897644337779428714214429190905533868389512625)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [22700452119472424904739218818719411982894827477325855299364395,680639843094124903348364165354460185388592,5709606065818417434142855213630995456699459260,2416724943979443842336330507976,696954784917943419850766515666373256734422,3114405125847230866837265865219862789928737921290298025843,249912469606897050685832703600873990031,1608233626903297467582613821062802638660161537334747527469890260368022230681413545,2178967915869959563756218247118,22700452062601376977466362105709240533523463921009765919385586,14136461700855875633190588217395376500912069425661708532790757477480556531,3921930668718287733072125716468,205710770117309138713868184997781787439811116350790128321899685880,1881862310573575060661037983737,14136488680551208819506698007749988054942169497051289659443890175064041471]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2265366219724217987185098021511920336052798885890923899110317987445214181692272286618431478717044375197318837658530848266117449468062364658782012916190005005138710070937657482696368920266373227923853937817487110884210888081677312685326519029001002939551640414551697866226575427764712059090943051815111950004278121521274226528022013564065365414041996861885884723015846740943035015054753441374453502113793257556742970832569956934712071051031425510328734285178368329397774164210295240214631658972801240916084965085619073483544103286402182464783266332541081567732378523159991349278228664107641562620390853151623578956969613018056634033300414148045090723944974493122325705745689183680153275182455414157047844525106495528291543153064824185399958808006574691985474102443223649803467131930924791213970522269533719654696204117039914203428464639362255378156374236581936191817909490633623322250285548632195494756547505097951648809685458012255000014182731348852715030729006965767886907924236643392725991749784454878152473162541323227404179439363632411207835331778047156868874640979706388521694498777947708873959795038639314728848387526560382767461364097012956421218303726483162730437627812758697390818568020810916402137040963978036066370723894332560888389321645405893268925769122139101557266298634382956444231585853174049956136207247201412236458868721079438095592004971657943066504132312064566571987599131391080460549990114255637364628596072374667444049122652645876840870407657440874036011630323338290822929445740018295560879781305537662483209748772432472308173465853028429108385634450700808976529556328006673767586177703380190693576890475031181512452885892073956598325947213597248710771686212128719961307162425850241588165084463711851838899861982040296959297810516531469612821865927884634833476705125836241506555344849751907989195117633011061709239083120676558236568883039629608606887435150359158667170015221218322987213926173539201656216580634727751750538863522571398430198911806636781645387246294823027020322656577505654427235599840804091366228124289407100848186757242191913574292045803347212081712817602287570044727865075694907191687850289817580582505416596163906969134419379161222415911422997281717762633933108156397560045577817466242293335986618983622338849060341799194578093408865015417422461145750598918846294982845713186411025916233064579539118786020225530549992588553977326734722304691890434107911890675949983784121833144528954313950158661343952663876031802208451370148185049454905781529158309956580106009220070668935230383925633458634069063242938715688687628243782198932330165800455180829565224167112031426146497884916159766612086948726334165392704696235812356574058864578488687232519889187871117149621783601956314163007111751505737089190595819415408882796700797718281903692661696160527535860379639636441340196348545811642775760119481803720459466658961)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [199128751888000369302422278754140536247580949307261766069721131016,25111177992823896074993727317111147749435486653823056309807206,696962762638974782829834663941942230935655,17007615152588560568473526235682384733698310612730403621285623165153077531,115806004829665501810836796915966107787681634571427474546762181307647111096613,181356583113603409152338214,199034660897418464966309535292929083780467939407381071807715006759407221893466,1110787995878109743920830162261934053550440,9635065410110130610344713068551730943549532533,5709518950208928758050626553136167551410694519,4697636209473166513477335575700623741402947047745726305737441657039271114274261677050676673980954122987661705,421299389201638386513687303292652630882233227500845679311030544787,139327045897654780071598168069854656213073579991545506724987155397187817859507,113996090719370523384238310332949522253289621316352273904051004143354700523962,17526022368042111590411187887303110,93547256348826185686661161265708273141832624138705,152342954603481341079874006,6394103268247195665399857944020848258896359748820281954960627303542750817720410993469504714375209475418105503840938176834276433650600632274924235263]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1255842550763565027912522442853382770532658824585920084098509937944534383574917835145966091584276474599199219633572911551870727234529466087669973764458037854176246353203346060426898463938030188869751464215499182838834067436772322005240935607624841046701874703083704148026440004487036305738936122731358239305427986153313650261210243840334347350419652865399306776911297237041103300339150508030497401583529459816313015596713386760825490444838320999422276748115939715203184436522207425666735139515849082154690827126958667737213141832947088490889614667004220163250358621716863097629249534736437783068755140903562927659093224088555225106030989023855239898060662395050390730963727542811981449555303470556133014119380063331202872965744575686212188391259703637282637865658496642198480030254778907078163914868872953055214477309664076626137585101864044415671606476880368820858771901802928279132269804367094197396831066378030584770472532249890907244290880336408432964174904209707330257377647129987827452850182760289056419168455247855989655583848845700329448912257332904436662376963973927601644983474718139844423970559797368275139569139483932952165415041411705584231079195657357291173371821433809843879885415004384378050440078003011870248296037504760045789567804337218738275239975601682082923526113676249757510144328981361751451724023852839115776597406077127860721080063061260225384084652202186392477243274247115282615374500852659705071323803444259460566193961262810575308666283401109094282079355958433605432606871008506913800776550287327601093115800877109638419000590014559755499318881432660998684614638672413099587580223381070701032445437275982496561998797560338901490334256319667972932979801307288271724334243171029446412448014976496356913258588728193722263913846121477563257152228419578010791731507315602229584076370601944128390954706656191901408207658669979894227166073462900743972397787691094592762117992464466670696559264282511312952124111362573507205145121628157181477383720100130086103490459836514811793259309358968127280600861630948158845675370806837811925579017551513305640693551004030616227277475423175219916368080739495421669085866499842150269971437601267173295110718119860645803431320802925422583766797176344790966541267745661129699046471090907760165538360819574519326161250032862835709951264138247842747325925070431746370325222301339681805165137514104776683674651761297838698129786277342352111368858863214841076662513785453840329775872390926465836825761217186364290230903859097348608481837375946029499598822470082982575435383815512789831886706133171839322862437587489808403629473479325012502300039684521094974319232263677347004552266629202653497776496750408220292757395054089894180236803614993276239703205764373255335990573384959437829668870172781507221269529311190384610920700822132589948147005647434925900259936)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3783298307951453974819004869181,2771051277173019650569624280482085026064875966918258223860,696982703573880802013427365412065288121108,20320898284244376635667280380976514503013723563860403380084584430369663875,6302004833237655009184744467171351956615999046630320434065,22700452128451890964500286348162851595103670314054311731424195,213351479155282403686107757792408136660,210649694515107197291911049094657975785539626287716007971819777001,79579489442405053821375911412537759677190264581628833862012317182952197211378751145143295]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2051791164324047388293708065564646703759602215320427270878515568120313255971622536677975708994644804495293171168488747202854170113844542305201489214696245638274398555654880911440287439050674535982768509947794780444420360858795726769235562673135451647030854134308657840711214095253654386544039151769235287839822795762943656131428060750321502588779337704164288161057336372041007218832180754437531889705959781860207738353183177575288818691556938159755293812970602092333713573668519052907415260043928617110020329232297773345602675353853530442403749496496893188737398387053834367767191710402992412042307508541884295905938794995146362935398640165189534812363430202060556638693268251739846974970133138543840351765222859219506197372893503976716295518424785503772622347406160783569064962259392244045139445000114608153124775262604787853648462580362830730484987440385568054148406445723285301749282071567545825582749083259809984616370909668244976909668450902149877160723070532453227258847184385520785561085318319275481813354225689867222299348447544961615330190007026406205618886577027463156197212843063389785391700401160268146052755311433665792229831766062398868784767296008864441204229321564892628082448891849482338994009062470296247856199680715387392571696799257974421420577497497847235607238323050244791841122837934697442249354978691282963882802415999680638741525899419055980341766436784746660780730806397486258652338590118515909812327176309408361082428252277568051649006459027897096909844237482246542640936384167097903013827479803804170984902443351680768997577388206488994011655981837767580623136436637799208991833077209710061083362226729731311010863443015477450914345410318546448341246137288994374345183813886582837549540704007842996339577474096931665676100894789570105797458167799042381394491954354409288886119872308121817942731211642263091259439516980992651165573542952907749177407058271361845562709546233634701337504649256001605562006047275927356140115505669289609086310609090899259572780059003442561217004935209490374265107612169719234515843329959789412024955730171819837194012165881457513189969028703447062002476672014540828797525738317494214251336023389043110514212784959991401488536236282066268851666807383749268142302100053394577471658881594984302060428971797027680535523178303990954733433987843214856677102090530661716869522796338294838248301129751242463703069519094824975226928962174882001703018018177678107766479642606301731865399404289707356848102771597583847924518482865185606601605494124370656810559057472431135005694267165901763292665112778946758672265376645625222724937925560970109831287578525856188780655235171971735725694606771882647367137130935885006340412008463624549901437468642704988305608306654781483569796770878634480580124200263815467902377176251236242785856978920956360776517992927478188417258032973477348080317095656870659015590439930593949673209773456698693)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [696982703249649478249851455884525466316019,1053714926436051584231522119555191703066978811719609593,2771051277173019650569624280482085026064839929325146238286,1725642298874147812783293131499094441945097003537593030010746167520670,1725634069944971646981344347656669582287821398729354047792672112274866,461828554846790351815929268,1725634069944971614049327819864071240779601698012645289856070926626241,401540878169342411137041614807926781376985818716764485220435815884,14136488672323686032960532000255668689374785342830912732925359556758236653,1307840761891871892961913117637242395447618646941692412059425868326096444845312851313445727743]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 796937724539863387094761233229246354471815886630802149173541867048064367857210508060993513206546063279739720308355451406428565286568869178039798782777387809306765290119906658103570331761305685220724406720451445353727006005197483357937931558442489525047074763302463883525857131494932806900116993590698483987734297407880452184629575991836567577563978137119521332218171898242536413209901788686470215747547202719022982441065981480713902641011989719291094412741516202596169915827132865562449924453493993543495924342813687906425699881116993132809399222996791439560973583828861023432399460643729530679011308731031794431290161712405405237499206488144026228297656449977101035304252951537530719362666557481943050326933167987134105624083950488090541143496379283099753124850597895568180560248577450167577327861076765531598942660017152501800848772116613133057582668765044661371388059158500473415735370814812426857842069050410937754686587850861279167792114859436763363682973522798932548997519349071059284983823012594414739036927434970761288122671069178290997021861655531839201454479472793268577459562517375167346729422211261090949406605524919433466515848189214467740004143775206716528911612777593975873413501094177460382873057759295301621033255985572638775256098514610743385885991507446449435632605118948168397024376129327261303519114992635652771252740942770728951330376257733067483541913625306545812203502903642435542662812925670171662418099517300534078400158297742970867724307347511193491859443469336081762186465421713385169358287285975286145400608663830312814866751756550146141510514391401871189398237141429737551634117578436270312823976452860919136738756043763886693461298952660503337485489931731487917486003211406106611902364933128263032092317350842928488557486683353169902725200813183222286654847095300463546269326762064403183651579958314398951593450243067949252355424895511004366279776994538486176280163935904184490403938272108985970590605230845186843968902069143875287341554771110311665309755790672179734206538787351411899095536289817039508433739408692732521644617053533176577103964748563985226870587375429105124693368599190872565356354258512741057459992501490380350294568927654000990010332857658113692799707219232514184173866714290703999134269923674361275990674085605851208336439496783322405264848826262378102306904993471252418610760985519519330476201491645977928484683502404640716890278951896256295620055655586199489436234266620027084702562910331138230156376771669978780726032499547807978628513897421674397980175101167964055584007157566144548879192940250894601550401485137875091438580013255799247838376280669362001325969491995044840624451794325569803147005735197328664617165745494391712980068569725163404095653472162357737628952191299976920678686790495778600761527581676506637986042869599127154337456498238305)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [338263095358034625313674838926035769783305653824417507,338263095358034625313674838926035769783299056754650852,362213089625453962940316591723867750885700955103719141,338263096740697162505738272316652095790657382490992358,5149560463522242537325132896240029441029341862471613630168512214757117,374185711038468719646241177873479541382722354495778673,733364353428911420823978762361833256293364336257560435,2771051285211412471252476360909243115414070784908513931199,1056625131580309851883942588401351599712942119843164099,25512912503895951285881235240817763715739028455576916808069111,66717789493238462420130762956883404233436109205536910560250806331449021168232671083317153424342413311]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1529593615559133512433917164823314695701497096343263155548294999318996356021431076055543821958263274702874325870305336930329899451127939705627979361134019753605773272338091562886132674459935694015574667439172656911577567755059518642873830945923298945487262326997688710658845281410788857073024958887161837422591302554185289979051709622993831883293573178800543236369921633954809697925932272384917249434935377798506643325286471873073468592506598982097440948600872556455368398699055499749142910824564248332481626854417723078258458718956896208989181426456962966162185364675653351062249391912937142173812559921314161744833978339656638640133892471751711192872858528601689853902536718455040774283378738232719200653380547057036184400489475584290059116586074933030578326350366194949669487526027119244498097539908897969117976677903724768578636033849762480761933030122836931471784280138815190630726792434129533575220705215414327416879972970743579551977453889326822650858493365275651050367238582868486522161019362786305771533326482763577612323704758407908264836577162709507377416405364362571920053835758328634251605966892035018889454215223149109215031140433340969626385065714146295964170608104971629377060304445236664902046474824079864118517258727450558039834167576935020596941246338658319760761452307924632874293299086151890829073997963023151765205575866601726990564071318484144888627957432188993346293904296092678370783591436085971011730082609623526443099466571480491266067418857802952409458675595154418116409112421786320199218593055197577223580918811332586611522816348891069961308820878047741394452052231982431009351613636249196894167754325010943697399822902618258670756376621760062350595749363948027615293798200483159609925175913876628225503923721436434829877973403980329853692642128715877208176171019240942700229517242767383312086888014557148059977413851938958354139971283348525458525086359293690151571393769021149944868471268991409373025098575398364494238685544467863861655083936673835887194437988837032380082068505442636015618779903979523373782921177710868233760254109307329066896572097784872390654546339827807644869501800997076901030548044559719682522732225826214664820374860990645013716683382813928232933922968207744264639977313151860282605255568137555794699254179442436555323232020622840720191245024241291567032279418844594615521394774876231620367454995318007920353399941960331205212141384584472314057393140233806831180495919825529172132856865097290278507896008349035315135121908572942110696833514335627803792922562080708856851404406866671937044937922356534242292566664551432383415255222767438723200621041189214877411351112193509361479422089932046199085380178030235466691097381662838842795356579327649667935333359571126945260044807812826293080043567654522139427047229475683423445263752111347768767274109819373536486173295510034521)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [41291881757572586097860698111088350803623493922979]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 164 s48 28672 (Replay.Compact.unpack 164 28672 335019703336724800465351001069886730064437492709752635506237754998868714454426852675889736363281937366087855420499338362875662738066318607843770573586577198652973797691601839166985265005623335372498574247551767007627807319800996286876820087210567128449520370421724996259148919782034349668366530253147674290254725874760739952094688586651145032922527868967707053514375721521791264376054302255265307600414057123435377538665791969613750063967751528971816465746377316508859192344930304716630780428133321356747034236281580249615757530927559863358297091237773613791555540052348042814566459691002085210366389113644769157248130161819017834453650392697972267830696109977577757846052329845466527776917110989267895645944926773614425171396620913306734662635257471079398293097022052766548810682212053913650357816469829230786120914593140715073195937822046112479497672317935084895173190558656834377050725421910729955377589723009831754085149387880)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 10385861367669926216968701380661248 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28835
  rw [show get s49 28835 = 10385861367669926216968701380661248 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have bit11 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (10385861367669926216968701380661248 : Nat).testBit i → i=12 ∨ i=18 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=100 ∨ i=113 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (10385861367669926216968701380661248 : Nat) < 2^k := lt_of_lt_of_le (show (10385861367669926216968701380661248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (10385861367669926216968701380661248 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=100 ∨ i.val=113 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
