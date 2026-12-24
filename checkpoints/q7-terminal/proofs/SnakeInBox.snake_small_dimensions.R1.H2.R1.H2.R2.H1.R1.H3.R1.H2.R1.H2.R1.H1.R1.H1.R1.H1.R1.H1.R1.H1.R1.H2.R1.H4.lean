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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,464035519238169,2911758290802637288882579902490,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,278079800105610851337310241,389272487235618,406864673280035,371679226531876,512417789546533,406866820894758,512419937161255,406864672362536,512422084644905,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,120959970021427,406868431835188,420063108370485,406868430917686,543208410681399,402469310664760,420062570451001,24430219322,3268289863133344099724308058171,55572860988,58794086461,63089053758,58794151999,63089119296,63089512513,282920816622902522117689410,178141555494979,239714206650436,239718501879877,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,208928955142224,244113327231057,208928418009170,244117085327443,459651433074772,490438295785557,525622667874390,490437758652503,525622130741336,455251237245017,525626425970778,490437756817499,525622128906332,208932176760925,208931637792862,490441517404255,486042933760096,486042931925089,490440978436194,512434434576483,525629111111780,512434433658981,508035313406054,525628573192295,543220759236712,244120844341353,525630184984682,521231599505515,525629647851628,525629646016621,516831405510766,31947657327,33021399152,31409672305,31408623730,33021464691,31947067508,31946543221,31945494646,33020809335,33020285048,33019236473,26577834106,26576785531,22281818236,3664450022650534889795930886269,66311590014,67385331839,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312835670163,257312834621588,257308539654293,556419732115606,547622564827287,547622564303000,547622563254425,556418657849498,556418657325211,556418656276636,538822176313501,538822175264926,538817880297631,279308438048928,266113761120417,266113760596130,266113759547555,279307900653732,279307900129445,279307899080870,560817778692263,547623101763752,547623101239465,547623100190890,560817241297067,560817240772780,560817239724205,543220759761070,543216463745199,279309511921840,274910928015537,274910927491250,274910926442675,279308974526644,279308974002357,279308972953782,270508584964279,270504289996984,560818852565177,556420268658874,556420268134587,556420267086012,560818315169981,560818314645694,560818313597119,552017925607616,3723878398533908750322635641026,295011697808224143180173515,398064284766417,398065358508247,468440545136861,30506893365331175986269552153202913,454574999821002989960433891,468433028944105,3723878398533656513547049144554,1065642236347990152514114200396318167979369070098288888,3763492480381300689685440237817,27585315141255268490995351576252666,36011917996005155180798,28883389355891336869634975299932415,345287726633221,111413072134,102286266631,36750057930947762262283,113023029516,696956778759917285346620280948422588240144,99063206162,468434102685976,111950074137,102285480218,3496097431895766654288593293595,111412810014,696981374102783361978077160749058582122784,101212262752,3733781917667420008022474756449,28884102420234740509192335382581605,32470161148251430588775,42789360164889935380605792299980924921693594717053497473831300,295005647095979992025796997,277153449228916991009379161167478526348,297431763849446150641553805,3723878398533872666546276143502,3723878398533872686337485443471,249909873983393047769216939650610631057,19797820673622551787526058064613778,101210689939,3733781910583005487027845075348,3723878398533818651938318455201,2828570663971066276,112486027685,101211738534,3733781915305948501027127824807,28558900489821163078034899139006888,28558900489821163059899554081837481,3763492480381300689685441286570,110875087275,94768959916,696976719776319439693567222224401157886384,27747505070471363116819264557584818,3763492480381300689674971222451,3763562598521722343127789736373,77833928154670246908905273750503757923339750871479,32470107067667943395769,30506972598331164416485742591906240,3909597323735077313,3723985993964926163634930586051,3909592900726428101,111412285894,3773395996563080669823899800007,696981372966780231897218115857675073884616,362053792142475710117226084769916373821324739530243439179040625138,11061866599844561615570455191139170834007626232,28559851352295564061199258600083965,4129922732009773251053701960191]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6137357682102196326813619564143453552743521179976248764185161245437928134948487431607270321715374709685847822897156253252611288246328584702103843866020752772642931566217684092326914849443026845229145435381528455335285304766873720108740165175578505069255349218844142952219715674914339169362060244947470155539359285748879714379922348604940071103588365779909579332544406031416059631230983485588834437889062541650149486579515723196844720169321733825449685055117783011422575997003452942949994390237633755217322980158963974610021609033815281912887390453316588450509930777155338674110470935492794735088439391850439638028339537593702154051269243348806755038767685567413767581908515219915494431653966124089971442405758436223469320802159128244967187611850541853551800989176513387712366529248105047312963002394588189140528253661836829322865618800696054769059205484428545370771364251280522837332909240707520448761745693438703761744536586091450227457058518641613887090041987372455792005948299029761614738178454589790751991534793858806425198880202697480852062335288401554609643031871051441637308714184795001197833994587514834963399400941740542749727767075744426490811718977344762906705070127386858900893654921305581313816657586725313918078859519587449326749051240924611211447169604525210919167367077791680839087202269806461267111322580667284071535311501137703810295255293437968978891556904405353252257069081663223358121670315291453915105832932277590092999038732878913134371750805684255268661241661270515568728691291907086749345748419726326311237890473213516427429225412484545676011903520714594381042822093271723786959352456745593127515190494815054998685896288778473407247136715744942215658960174469047660812697167670225125650479994901643360699617608614875228926211508753567548368181721709667939497481754985276781704421035467894537394703333426321402477768068573997499334027550342286144193637971800387027109850562761528880867252082564422794925297240629190208100706154112155961508339416448814547323881162006971324411900440323624088765354457441419262225792385865013939155216453233981619195957363182620735952596520352940330072341414032261362178885777902679410106111152941560166633570317293704286600871566254850309358204745714928274250776375139416277639518403749901103543463148743971919698625816963556840476073974607941392055579353969625820270993274547293242248451640046052261509498446155678667710665533037219794821869863393000938553704482475705878271935652478151374601419540209139388553615062900770601502351091575545630184892392383789638301929657120928632029050127241868030851329231263062245195458138437073469971107621293584544541220493326341690448117895621939156579366861323735226571105261463125665250016955020620943941841852852257475720013504947711457265277999096151086937679143107037867673201606557451497381204856963638153558807208398120513644004257114694875992510862837842131779061574562667642174760033916066038332510021815415763965402766399934774639025952177094581225473372790037676235285423558281780996727381710956315358792259309561558214783083835012993816862152997167175264807273733937723743304581467225963222699335695039678773681586199673534895365674628382992988688269642578965960833890565129836794201597138205600111287591978173369246483381215678641165801667646278279747231487857954397818094479621371595542398218397654246254049125790083813252871561105750421265244310500931002630801209996957641900380057535896486813486140420840528661076140838580826439250434327528023168193412304319998552328640709730674912668453699886733421551811380904888772612823962446867079932587998289515744915357094221761020068572533259679632274734055581734624205384659521740007996191977831182106243737379445229056938134110783366481064555013987107690975139348952255472645473684514625161909625104762740903899828254150439866594445143373212440361563062274)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533818623346989601319,4179440331810156906986159477368,2228558062140731386156382589622,309521907741522755330183882,3763492480381354750475570647755,85080571636512317136627024050283909928,2535602259293131206185735328556,2468265072335000386,3855294611787322199,28558900489820572764194748761084760,114097165147,2828570663970149212,3109858921414632362678894269279,2179001770368223919152820294521,4149729770867307780388580496251,637613710826493975890795670847901701105189592299541490,3603145811899356147,295005647204097169408267252,33207976830610420044791,30506893365324092436534248543589374,3783299521305122734864689206271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12093263012962370471437757035864147265929923477955668294205259486099891734265893161993279203736597328439650819330827647513336278234289688337325241927642278924279390299212438565119391315809884665344305571297792098561298636792385955972228264927951613173721090588591531345780795020073468804126276423304722191663405754843470970909007425333051098094134394686473617061574541792703998363081961581830950618608960188402393204652789038307449663101396757052823982755332273293437484357985397527743812500875384329888356651478569762522159401774930986592621505669643595363090412466804203298015673129023493712499695265535880073390468927788034967233442025111137988877075235231002409107824762632924335030108909355010726793290858539681184729325809809173343710706116042018362234697524055855307904785766413750080663383720746416888616080063757797676773350895783395203578773767074570163308241164657117954070238459239972821380244497746999710512182990551716784188863912455409966074712861031909524367940197637295598047694412177326604987437410377382874122694019751032485211643469296954678955184953404526916625471621841878181277606753069425849573835656782689613717272356176545066142903330985020337038898879506497340960842972503958718164889929274022778638422104923844102317127189791035934168149962538638591222598587053088013716918956191439316734889064282257830724731618548272325383260228738610267256496457968095176613659059157536440457072829594301981910707279497558187624012934312298509530204918506456232981433670981142586156914423995507392474324656833146050246571069909161129108778957598620844187245877506777098789898804522329838678341854915602487338034164188774623352967979021013309766243220438392042756975933689221970541963449828789592289612627887697333422786833210946469679438266211171747559732627913581683984511917232908352765745294095145639723768972186380174214444604685639873465067401701176726575205223680388853897434202324190401134363786455151988634750010261916489795652240282369074079150127506502734389901852495897004318972993207136723785587291100308924201760509363151395156385590487404871452384323610144266833102848137660643458335490937800918969457077077954333528585242057802496996703987849061003806930507619432810937980069895655374104339630973858146539882311766801725547604245404203748565941850009907189868671102144174433134142828673381165377618154106092338534659577381168380894944428231939868826614879271574154415634752420079126659496170071366097030523267637312358117067314922023249248124891231081430763593813987488480398176367393308322771819073269045043854037260144494790324846490911608782274892383736851465941437675076713407479261710485027925911138541704836984374213139366649418461263608361251369243744798454408402131764903008719976727186954319354334117258211994035304790938738162045621754669201034755416893293467924187589373081344316932868557537707234141701636465757373)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [567352831906820,39195907080,319167042423459685991584777,24795162540335207420938,29517817253581004346379,30107896891158669956108,30108185121534821667853,30108185147923100734478,39846372423459494401040,3711348761659151378,3711348765417247764,336089347386791491111818261,336094070185633119124132886,26861305980577678693399,31584104822205959607320,31584104822205691008025,340930363327552033328272410,340930363831959589640279067,27451601799733551109148,32173968282603196322845,32174472690159777059870,32174472690159508329503,33650104160455031428128,33649960036470056162337,33650104151658132018210,43388579648772437709860,4143711926126646310,43978947499132458472488,43978947525521274410026,3351060798986621996,4215751927441757230,4215778316257694768,120960507810865,129756600833074,402469848454195,411265941476404,398071264023605,402469310534710,411265403556919,27452034198080779260984,33650680691584670012473,33650536567599693698106,33650680691583862576187,3855534333513405501,4143764709665117247,4143782303461774401,48701314078768254817347,4215848693592888389,191337842971718,200133935993927,472847183615048,481643276637257,468448598135882,481643813508171,472846644646988,481642737669197,32174977212080062010446,508035851195471,516831944217680,516832481088593,4215875087778288723,20771713134087215073809799312282710,4486062474086585431,30992789678531565876379095108883544,38223563444901229499483,27747505066844585657975389919941725,27747505070471363116819277444060254,101211411551,111411237984,102284432481,3773395991840137655824617051234,5709469936918560072515004891551619684361606243,609134273762406,101557443197612856434627687,4060585995976298829747195679848,4035508973682332777,123318403422882315544695917,37635699906033354151023,32027385062549857801329,2416692306082340262381890442354,4139811735620833014505708590195,3050424501049752422387882792052,2466271564641623431916009690229,301058541002038669656855671,3763492480381030438512956445817,459410703171527897864082555,3763492480381300654490598872188,393640733709439,30506893365320402961618717065876610,547623098324099,3603196387286094981,3981650504696468614,275160580959274943604685319674409391240,295005647258146966304593033,251482546378110312668206218,113023685771,468448596137100,2416716486811801317281138250895,2416686261453242209024809800848,3496097431895766654292889310353,2846466286233031826,94766929043,110337496212,102821303445,3793203032468739777818262508694,696982703330798930958641621352487905662103,1709724840527343379986451813412339565073566,102823269536,3763492480381300689674970961057,101553901350693110162789539,3723878398533872666537954481316,3109856503562993133419739550885,297427631472515647007331495,4233764126655845544,297428516934245611226207401,295010370129103360006689985,3733781915305984529824146789570,309521907705489559727772891,110339331292,110874170589,4110115682525797128192438310110,2535609509748563508814213518560,86178108641,696979375635865440794415236090391373354210,890609250473188,102284236005,2337513710559841927693408277736,301054999245190919690523881,658572012045118344520138930444593268063899332226389234,114634298611,309522350427347328759076084,101209380086,114632463607,4228957926297193634582754235640,309517775202462680950510841,37783526058004213339387,114095854844,85080409416844732296273599627350250752,112486946049,3733781919438559667069225145603,3486308759976618446889656784132,170161711675713076072135289223885755659,33588908374265346747397268000871695,277818063226805817298431785350772954387,20771415992205140432098727211341082,20771693319789193640304440762832157,261155133526665655663465758,237277583079404843588110059891242177828,113021457701,102284039462,696981373615926288814909220071280999535916,309522350427347328489657645,3783299521305122741461758973230,3783298311640982981925327017263,2047375331797450693488095628601432407676209,2416724951801295813707712206132,111949288757,2254171977249703566162127338427866926683452,168167139277537778100984269539244152213,44196019431904244194636998677097501862951900158850229168838121,4539912128724768234,421299992196071089775299814744783926520131218910056353477016196607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14272511398840115270149193906882798658137467705131416061148017485020196256825790776385058731110228918921825028439389303634236278012492526304424768210001104265571562716612863407286501473745225752988999054909487003013324473923944514501243021360879216423645516345383210056111194615508995169879229461307007872643658444174713011071718276198617432364316975888391094933530937922949710117751812362434598884057682787832070075688884571868144058186000078902888489914474520441665499821163024807632983071785528228815689575781540854453052655216896391902648446971257075066220579885644830594790513670378823767721402867787948099316592576164286582495206032618267424753512222151004493682369068845031960211037350190796126471131850192827081529906218769067075875122418269154433098579209454222354651797408141166066310167463020087276315351248142505865238315382282266359184039786048311245956504369994644590576609998387558776619862704490097907477897987894330056640704098246067302702046853330930468950179838231540365713126070108335810409590514020578193897909600063641480760112265870525082990880770778533339309510972639271892035071288260035083151381822556508987783060785264335462253780735348517694789127674429205677838744536250718988301635561819247319412105585844775727628636563400797665564242148940414610261757860725808236516588308200581617495592806147770423917895119921806469305556033227634174613405224841735549596713618572453309017258257350645622124943348027169541963811051772468553527217211727780078275282563400556389426380346974706460211028956497616236157741574989786868150079370177851676656639144250582524060819845121643917413785596926097458390971168079015758293366854988859742305249279928292535130356922358989189126950385293430793594328434469440148357422437086124314991129211539321616982913637556530467679117157458518255140858171449437984709737109582057188088362410351199755645956585191834536396737167579429324343688810895296353034839608600195739721296063775490421317240731852623895604012824293233261688755015661750532206154097583399918968381525340545230507057635831821236484500130048502827776538384706162766069927457443711970543691540454302918367800558555132658354690084462920639479256124799832348760003650230397365633238897494444995768543219955683255670152270122944469481919839683900371564789180867999476261637601647006705250093142782849574090844016318448731156540579592561254226025445727746572392993441682150641674533048869354226704362782760997565069836402701990115771570150101307893466445047282517310907437201354201161880603852811575997027706671082957380847303733667489644697945008447418875981138155865348139200255704076413361511857165900384593950896119299953664714392972375210065958966775967234355851584911637785916323793314897051667406376280688078154576617551220281063448152153830180679921305439141414225501734241534627857164974401570096093145692805731276675872152195506458482175848371209395966182629680155397257669572508765007938941635051960896229172548080414754206311357679524964553685847162109451957676921807145590502517956156531243223695923896432120983544423707681137640808877343426295435326502686595545677706234605880807483238051790265689450393530422739404467736833724687971691010399940321955952989751325962193444895772901209601703562367603856391896401532285980670787879289363613793158521787171294893165266185754985830799282281060)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [167502200840368185860295686196086314511,2900663432448316945,233964330687431858985564340726730331689,77831965416837637713824041612901341633612385687218,2466273990020326953752115189428,298635670749404501880968885,20771653708129330552812377542399670,268413411711560619584591545,1916613864160979947011366254238125171447486,233956541588431926896805751359567566531,302259202013680962824378052,4120019202840080161593390798533,308312096280054001072412360,93181613401333134115239829275640202555552254432973,4575870552166602446,2139403405146746744934171711185,3289488712828334049208834997239720963064712435373680070857632458020570,301051014243997462827767515,15745023091536722770809840344929953112690136806,31732021037371931006696,36750112053307322603242,308312834257920928134239980,30506001942105612290022095569295085,3763488853161065929439659824880,301051014243997454774671089,110876399346,82955900659,2822643533821134352216683583220,631625222361371146222838969051248666744565,5296855387919025501997134208341071207331545070039453800189,92084541183,113022506763,91545835276,3377211657200935615718815569696,3909566521305732901,91547014950,4159589762029295949455062079271,4149686241715012907255869085480,79295429557859628966097119335723319337217660688174,13057892024790619309791924861078815979154681573772624878802822,86177126279,3909566521306519432,13738353512688271525866665707454544426954266510,94768895887,309522350517476503427225488,3477185772704634769,28883349741810079809523764511774610,28883349741810079809523764511774611,353934872533978294441132592318209526732695,3397047716182198003410454321048,601682327697342531140574321470814820171656700036257710,4119943040070686553389336106927,86177912752,115169990577,91546621874,3060328025496574568637892532147,631622565933907760608991022519300987164596,144237546115305531459219388994568198077,353934872533978300488418363833534709897153,73448664805001934726918968877170644655259305777105,111948765138,101211346899,144237546432354804448836842632457623521,265995560126506514535552994,40378217500644393083728563028276240409083696084127856615626742,309521021829358088429115383,265995560072399538472228856,19001411045315311940910656240338946473826719743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 197015885819749426411765189146914220852599271053906011060361570323112160615208876661706851152465799399827872764801628048720818089899333393540420240243054517408503967146190825882632806079146008945622343826770851611743678208744433121263595820419960319501009751368823056438455955037109621818396027586073854771623951911921510884532477275115348754405852115579144482395537355880999152951142181159118475321582334711506310286140241601636990850717997313458719596316848866991937444059737192975356112568320008657031550353866185414438335453494102915429187447204233579098828648515400021149861398797870767975811977373092508108794115102215313638896878178462091089279977465198425807780233355471356075597076148297359121784774633737993567736461126111950497320811295865758843975401335198563499714893276449898066870788006540276423029030257992157025405912634476755877985926949937626171911219255855021010267774038831416010867208941358219232701401683382995375573550573305039443960390866857361484307339307565764945311293050451253275431006034301094200138258275077323987367709044170653858159144786417143957377316444758820411224191928829625111123216313893853253438685117417704159203033865160706178703422282484372512427246107329502042670355653998945151804044892237583319108908448196936229545792202516627224140436259651675741086341694519495947307258630821369294153284382093435634811035347518045925268041842002221937510435875640043635030411504319437313299660505924447770853156171071486029485262774319333567618074919762378095865673662967677845184935410249351608654813881078092190959711255434818149533926619664593544164597269710386640663173488961628263577425497050703590422768728749310812854487213266824499450345643007842632142321913023589015248399570544694564457732962355697118829296024076279378615042494657148916405703836570990173158723560629448328090770929081063426358438135664236290847581415538038712988103938637067440950723477112441160381726146693323762508082756578913892545022745104199775588275034315103046769856242736715192288274813286503893945869174315716794927824279867613603815586420034863382386970263872701349733366036718915542218355410422481294255370414786170859383071391641307865765121901813569277367723051153700657938816567204515583682462958262221881311727960159934276228657250918945278838184261951105489402983856540770386232640810668645479416138074357955764757030855623954282471452829601174878954707761810463427650323030373340891088509453287450022539206327590936830226474856779383112104032347393767106108129894556505153932842764501134847790036804354477475618523112324910204950765361415824328325201546773872223393936795286636123053619869688571607262111882760441620078800539716904844119264911280233796699729525145951339451065662619483437814024235542065458016820319204207525438043028772325230660302718751116637382460250673022777951312040413533729503989780291160686852694200022369076319646160803328490282934833860494062286835231191030754297676175004716)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1593980960057448646214834577728790027671565235621200042079,2709777444828832029030260565108950610275306080823934090833436374079603,37164880838583079652306748933268352626583803806110924912597124,111946930309,2149306924869202491183758710931,3060299007143878265344639768724,20528264756611389824956225522440346,353934872533978300488418363833534709897374,2812787166335804414872466626745,279293744178296237845059771,2505885650621626557101383456957,27941302521782698304137739616749568600188643789987988554868527841214339280,5296846404433568493204323799737378996062195587129178200287,228895150258435636783278465192730588412370850264305261815526352469566412953828,13660991532012008370459342063903410352254512135234915556874094951987789918267620333798,195420465674736828080649127738016367675008652345806299678486012287524037597425,631607277945756658586032075470479326583026,111947716851,115708041460,116243077365,416362674466523225645285839114549722000129162393977045302975142144,680641835962463888170527536750125757372674,3441099793833466116,543216461879557,268413411801764561581709574,268413411711560621195204871,305890702523649436389349640,305891440393412384771414281,413470488450011326327757068,149212271293341977568314059506178918932630845332743598894998529705230390311233559311292693,109623774223334560447381530038862949163115940813082,8252261282886287276507223184809800085038668064,3783299521305050677269577537825,538817878432034,2139417920077911419181570365733,2139414284149948771611616123174,680629206267975747251247172039073990056247,4732906017482072390696523471884428004298094604477694351689,261159414072083252744460618,309522645665377284733540683,2912019825740554068706831653769828015890016069532215953535901232404818,855655083749088011888642743897898973409213561067715834753700900633228358325540127435095677314,301054999245184305975662979,538809288497540,680641836124752875560683749268301346642309,301056917436268435808065927,1377628528437742168822289988157660675053963,1845466298722999859836414514743790462398474027082301447423063794284070695686511005,102283254175,2822658050524519784743469717920,696981374102783336583550101968687838140833,3367343204000553657863777163683,4053725690921359780,353934872533978300488418363833534709897638,101210298791,3060342537476908858991554861480,696978715159825763332973810843096483240361,80426164181598482944800659010314967467,3377255187533966189574521362861,1225163413347464398971616966073839002458550,2139419128709628192471013136825,3733769825604958437173826886074,3367337156567550485514051787203,2505891693922505007149987011013,2466237717226872897385677887964,642530211840993306454961979872010243283423,355461327859608023887172915996247272666856211518215689092658239992,143573906237714960561152654918059432442,80426488799222407938495719015264688637,642530211840923979394467385206645520472575]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 245726305274826607342092907776542021516366768629117489969437636275402844231728793302045742264761929115097583824702111503161213165589386009506090673200915334298918797068618986286919205168993780177350284242104664446825053832844025166080610807338483420211443819067073575527085163861206763374531689975647772906236981741579868712954703817496778962190799583649762630886372232507773787912924181457488814349944901702025404869790410827280401353785592246179320862600500986878136825517516221451493517075985235217435849145557077134069508213261539774637419529864491390523660784132882589431026862947725512061189773664023915521054372030656971831364131055215090896944577931964680221547587494671124574469611982732530967252708213358145476524983154329172731050823443726302933362658230899896876434708099617997591792003446430852700489842801254240132381323589521027017563055146889191710073325919565434499847932290005053855428242569489224791140035911046692834080820058900059781179057394949359676886676825889176797603315487165068938902622167009191525191556368129945360722660458325011872569487457394432271406228257925616056961038438045182601061692594513952589671231670208144728552264900459235018566081619112769654625140807876791851050947593548092071206864054223622004416716301136835907707733106806133931434007399782920181899592717300600819011377451076698825759412948745941989829778084652101691870779696215683896761372269097088840698137183133673087389230921771726204993280274920713381714105010428927158488390111424962450992250436901610425974212159287927872916331708610055313280430472948447826937581506083968487850529596805051570905128867012921869430419298663045469072129605630768477721873858384485545428151315702711933422813957678642843167402098204681336691618428699650061541052102345192898843749457577706389158892309308058576268413063955769503576861644240708907943887168608437776255957219364693175504994256180613240289130374245782515157515612285748585152580877717248243990930915032064592101609467134700482345074833669667151887464249907319779612472715910225153449251123601245841810482848884823905875633403250225737326745327904236856565869478665102843492490588887554594781147239839299768697771545046230858987535228146687712729778103022544867018608630935946530798584551251662847203284381600432649618097225456890514597035986874823267034986029348424985802907572493689690382405461843455481142734730575910501208480131337093940318628916812379920277064170150782130867772842674807633191267664266685113529160632785654301875064018518005800390527529893366323923918080587554176354892864878731714568901731991014323555915572201715555422759746796497771942925014286648105727267195782747886786924875264532201810728158599474845517035235299698556601235076288473162113205833435219788198432888147077520899250933751746262880122390096149984239646195323669689409328314324551840033717501541072642397608330453790336346224303801607692142908387361912534613231515001008879767789036)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22700476582530030831688095839261595693381007386293882732059564,152878096391655033524834200723002760110,309521760167592162865585072,528174731574254470410785986085841357118391,2828601454055201720,2079929089491877701312470162363,2047364698541441415170121905175157940034493,16772011605798784251467474087245308204904225726,205375542995765538274715654144714742725,13738402495404286789200062148796603257789750214,26043881727981985266321210938629069,3060342529211794655077980969934,393664624466895,3367337155829644656380692011984,833110269578391772929954159675546270047196,528174731168527041710248818772874065484766,103776251332241759998686127121452082000767243131876,372358007887384040822152166,5296942208058281919599348197485288689828912557129212500970,5272242668160573834357374906145227497886296181971435789295,14685979973012611029743461213051891,411048357058066173695499253,541817028067575086579138669138916268945337995070151675,2047372673909416101696358834950747172674558,27747534768942604039014536133975039]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 95185838592324253721884623622869348305737622816004839789620105392690998106333690514587962521092448655090093706185364349753766575351453083603159318368894983898696164044814665651642153515609669316524083513407712933165645048301918604236080028221356996258276876536709732284055007683575391863735821623731648380752761160129943254050995349710476531349496052021078135131576987186509024889000575318759653121964901676807042026476799818707918881002384844405221617344491321213702373505133842531961823492208870419236489702925570998726285020994458247883547654250873697087834582560285373409167279345078367689473576947772089613935900638969624117899782837287905125756132480432878549347464774869935250821171395921837970223465598199140331180509978543998095901499654331398523361183097192591835047902166578715441082552695969291562295211457517330338561868106333233256175170649203780163687799359902322773592771631845425389894265641822356107631896187088801056940899193802785660609512799338043506659271270374013694230859551687179072490338389291201757355249500973512865455326399282829178901522034406052583920848051827661354452941849953122140961685271778507542679446372724404895528744359887952440921818010814367764291423351811040084827109666282499040585074032984868215128190200386570601810846447343182487764163362109489212355209776809794472594775547840282187668842003107153570713632593693460614575083724659490707252494664417305463777719324288610630094603810616252767735071605608747937576109407327550170032861424073091667873151599024752938213583471951311279616352313599191065252159577712915109062433774287870959938267520653446792062491619589481783832603792963828301197500810493131767586184360917519542089572365971178387490206796694794064745315677835091287237757953050470495521111387193308569298917968438492094975832821609461099788121942124395442351540891115239147168352119614221914960646201397227828023319937763965392028157346576640634244012063013038024775275613701637900061023538132235402512138114953544980145463889448101661369223292439618392330121862387492505332364364930889155346142353677907359568296156447842000897243708807587988897249464464434680189762816433956288583464519840239458597045687177161742907964502667712265681729313571024877631300369630298458146037389390908348974342961435026102605503173572880646672527172460907158198753299833698038616612416367128481617282741489355039768137812968026094577704866852774048110177492922648850284020515980000449736199515862925753704647284831897902776370174585267288128295382762813205055866141903181856707732977925226898156764319734079909703612059955112432206186484170674009910391833572222852276377263458556205778112888040813357672174363275664653066276523240743246669901350691137962242607009091283032148222038030679864767725805295437552776630486908768240052789766164055106128893)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3387150240349438969606266395648,5517537739324442155184104236842993138217810608328110644251,516220180421524912612187165,188757839645142328804581019277699980318,1916638458125018507984374061391177277512760,37164880838572481713664089136610102672785938033583374492638271,42789262097150500119826791773051450573668925233111096250211397,2170527499036589814467901999703596968978680904408765010178634190036046,94767062095,696962762638974782824964164994150900833361,2062682772237870909743114078924379736718710645772759933650945236573466,2812866946585407775224814247195,27585225974511820179247453560249628,115170385181,44214617548532536998367958494418294905372731022632,3981650504697388330,3723869932510838033847187840300,43204940494870398008804077117526121776,84567301428,3060335275214119078536250465589,116241898806,5397254067596871977113811750726754126468095295,195422674570613210536868808888359857923061295336973417285954801392654553062736,110873255249,77050322258,511825890785323432706120571497694991097173,43391765781041312338456198232527255566855439065396048174914921,305885389230775280165592427,297872083170281622079989796100977014552342254978005014142578367881,3733781915305984538622387297674,5296942208059664631142525230886770244399592139269375761817,18554916981897254793004451798469615983517801882,18376511022304555741844574881851185563831672221,23855266412467221066725335581225770402451730353213777226279176359222058402,23855266412467221066704376551486385559986884653704614259629108646539304364,309521760131528172884663725,2466271568035752169513573981615,3377255183991795019451439521200,85078462236196931347891602451451223476,11285532906956231637428958987756595660571418041,16876836768374066806367159872396730,855645136373555890038793669080828329307375026230406111512512915297922946337542758588328746488,37968349764912235957619196155619878255740813598461642047626751]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1338324849337341875855382125484717976405419903876785954894743132253459026187251883268014558375082659225267676528606076159560743381793454323973398789674290297582160779082094353207058198213677872721095222692899194820607009495850254317792775439522729534051868239180811026337621956527284013268258870720067361964786513578800562947820811697413767669105599280292749503939714008528686606473705778160681056146744009588887630518007780296687517509443520636075113307728835293869382769563315090327514824042220997049869555020414045204011648109993263048946521194921693688396860633320734876665137346509554534515606590867860110586424790589313545625032928454086965407813243706496968061990423835035294759991543757793385221245268545375609245536377525401035030162134919096236655802071187745506761828633934949603967582439274559909950915895142175950331308009254968329096149183061675584739182823696604510463962063546114647885906597914365272145754627038554771369559624431897191909928584801271615146843404423583572791790363469375131934833264529203936702841913504959053808313142657844439130123315777753509204587936421926734435788968083776857130455047815481932100001514142147142163348190784896734186416715100763871654406199889823320319148471703678834370743245690436270468761446301573008116427939430232292111096538106973352024668692564335131413057272066422744133549199730202893669636608643823321197538331179482648909400070301193673020530713836893134296143244399493278179038253837924390061699247081735083718886683609308559667665283110996530646978791262433247013747333320755766129196669027591048753706145656744233805663523826375649635280318571311032304185163945343289678439949697156985629602537548563078923367768765448715427599539044437030732726026440211009067028543228983065994754948189833465455819178109405941184137928563004974725717824116533383478988296407218568151890222305404462819067281475274227219834480793129422538250276663535654783419476047044786527514200151054376284099306015120084280357025468379581122601561579074645472995540394669440154552867934669744504335823313204045658032925912509189036313398156001594683269112654732201925860814988045531956165306103750954990674568044787036970543087325152129892293981903521881681069347805421123088821706457074671849364138060394587318435040792257844347742336996487566991390141459461974653322422449917865883273278122781493930131166472405952950792527779232167229068456650707970506736402146141977214633667371258475043551918189318974209885049753224898824277274072637406246816216775588759910624825276620382624804886588420833418163276506583501930040546909689048496025132922654310468964853200965623320659948868326924809869410118992226910048301469232682419521825404931620807560438390523213778659903358688269118255672820285439469551479070573920082306867516932495160205540745506214666767719088807787894234568790304239044260514873772174967293632285273971411814980688)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [251784897746727054480541973027113888937297056072636907966735490695,4159745713460026236618599177890,4149842193145743194419406184099,39881383658228796870685496806610443986,128624811605354984672544481781511967047814637559508,90989450110206613217050088868615731601390410079964,11106990824445363494671626174796391288413036257,3367337155239348846021986361058,33588541916203553834712629387075302,9655298583894582734454872869576425,30505942512520507894589773817061098,547622561390315,107434872927561086752504722582155112107635311742626446978593791005678021289633016573304579,658861771611115520670695318147372310732553,2466273985887391398776219410188,305894982708713084797329165,85078462236202976420017857306657693454,355472175991082728997459215834813522185017069687851694602523909912,13114608503522656579793253793370623262490122107650253762563688904758263942704401882999,43204940494870398008804077117526122361,24849198876511748559964139370089557074563813396057569424043364180115988355,409776839759383295147562892951980947859595489009585423777603395467,54445262705409086456897891531204324361722015391640,245199664832196066754181695159491762881184303370013496367290654617,30505942512520507606339600282034074,338262000123869105508492368445735945454308313782689695,18256308063624138000538945099702179,229723652836768019916857254,388074043542374220093333415,82219102192493999659364072259911539739536486703029,18554916967939630531829125529330108263934959545,9635081746327066922024047902713458559727837119,195422674570562197485037584713025473971895603970784919369757244894659077349316,5149654997512760614196932508761254071740263391852526968784,16309028360062847708611617916985297,1377619223435895677189892305288946981674969,3963647210972452446195421858526138662309153103364205679396942333925469407474612626625331689388214578531672063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16734102462364083405354340207728625710325689257263419746290075419196706638451867087593064906914391703469678144879093062060030477709620776690595829080154023882724344825483578060030352381209916768232897382946199042704707735293828153641337678939532757417169223541672582850500512251528862734658676625556312605719678748993223615135180992088628149614435926038830387431654411822147232484087972185496857121646217657416693975978792909813163294402506695477652541309393647091971995068866912048463746002195024398580763228958437157767572703403765593473174406305003747118289873887165872215280047413665929549272802816937025380674181666023364839818173398496538603327518355880481395666158194038661214957810428897807191772879497220156074762802650501390483134087361955301154597981468373875337067025376539291312146821984634927821042088391601005440937555255540807981262571470552720919706500822876458346467705520937049188192900857843368055141170661214052865056202085896878451960258410652451110781498168223218688254938129036882233665982305052392351559042054158341936031667280021038498731981411080103122433726648825847252654389728614336980685246213368303657473952561981775943269306920308713943746258910221195840159200371461038796765299652596078484682190748753970837707896802603525581603849894860282672717758183075410327650700066041418139863737310330738514685086320147143709247663937668681302164261938601888986097343799048728382076995916362799190571741151621409685982908236434350061952505287480834915574022139441149213805043469121741147948913771438855970128406022232052037357014218252203157561855948131534813172378078525085537259912557376709711968444303759421015118138465992298721093696275012152537846421540333979413170649345678668793921931646663629797490560250945087353685373110523424560360958101844362510886192175081612225979488626375760548878580657959046328830780245581672694918628775026072602248541724818879331285189984062048433913650146221550910507552369189060239478200061036970273100729566262692880000386554597883702222411854525413472571666037179677435940214164903655734712270114415586574989677800015375545475220130151974079139757609602351813818066197459685467505474411169874866042782024048544429363460410435402082637734028117796305364388677141672671576750718387302130148894229741725525437279508289126948247081692767674906146911655575206690410708715826708833149011614378401931083309113188259629610410367254613820902026641331755050355248384763786293560216553663259603736048755121640643651586392875680402815161497003487921605334850687435032463815037931100731040876044921672546927877999119233348672528332622385407095850423711134612446914068413578168668034035257121515151574450227228727909934360093990346816530297056225688697212780454268174333366699849283366399399437877691843432354051741794373972922426428050388265477117574554700111432906705302199864389031513927851005)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [64474454488311732681366376610561138757,107434872860857602701639371836812190770645385074068946169883592402677452488826186249937039,6106150742760051676470359891590722543124451744311033340049,61523636466793884953323114829392132682309899784132442413730049474555835427779573112355235678912913660,3289468965166634491901171447592962405625600937380770193495984922042629,2525703575124884535462131933446,13600283149938443165700289700037708256871843376453925695859036654698986687977727861028,36601799413621196595494,5397308512775579376821839516798633331923755305,28162482013108698515685057685670631496924643889659468424120655506194276659,261159709220025824889741620,295009779743183624014012725,102285091126,3377255188124370147898277372215,85080734143383198393100473984323559739,309522645737434879845343548,4659349222482405841878995555032263821485009273547380891974,116241768775,3377206820907361338047855206729,403192009143312752469834671657701283640490081079063312031265235284,4269795122701574486,13114608503522656593273227126945943159823629651160069099382261116028550183256207008200,308309292032646041167405514,5665048123586844494890238071919667468988719565,421299992073399591773568616892126715682942788529176943439217959378,754321922112842629037203791959119402780121130507084247,393664624665048,2079920626715974224237244031451,305885979526585640750293468,504001629936012182629531376956178401904789122725803911418459933889416189145639661309675988210613135745535]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 651873513979877279772832454921965184150747721771154054819420778410127631431734323864860798855613411615172611151482844908713929870694211624991393206177724001866909181371511805805294892441712295465639268628628287273051390396398379836688028796634659528642096499161547693446670359220765992842434915004668984933684249535258241073705277809901269406750130612604797407994508004031530266426290552760186828098536003372106474491772424862781277413682403855876899954671054251218984511834040818468012472577579719370243473010709524715909037588300305802179290204700298627696636804058639363012185267243942943824857966182072833304389916065030327636104646219199794308120880211385361699428544247648213491040217248594516556228593510498774720874761116650256360067329544196753288294633897220613256217892431806399326054316765821678659377121803773593507615655489268695225733857547578292479147130714925166275932079924666772834649509992948992378419878107541184753152669470930605309412867316127910823938742571687468478757842974133980219504784432671367229854267287828030632526626688671654513306838649181194992876146296143015855322556062912753312534105637346704587581434673950043985293433344171727719075226057057795101534963083023885180557222126770438282523330124996820092617168810419450163550074945663524905328836800994472816725561170782711213955454995883643751451651452796734957322044796008278339643254555200837926015658179645593327454350782719828488971113442137095737197820371081548510660000752883057075597133318887314225793381103264967595840617478202817644071702393874869330928004941450530986949930010608526987766682757782128313725196631050947387704844196492293633299617015743987945069396551736934097833219449053703698815786043128996340505599483499628505571878548038537475567472114359960195328637452849112193188652522565030633778680681012756441210814904107975863861465521242823732095339859465976329032165869418265396598613361482123287913424490869395152080431577925653055211485848741363077290022699170535063783407076668860480870180105881032151148516070079402686290336553768769542163354854865962925141970731198315794511270664302930209274763508102324185043182251354048212093643468138460524024528830098795581701669123331329315432116095212711941259552507019467831819598642184970824225315463899324960980801149465544540830169672488748342383368540576975942079256098916250963310346678453037886815216938860748242573610686335232265317902032965814907284730279970601901024993153988789189800061844279814863748391602205735200899507973311060668654469111490608213401911768683655576700771742011313544586432810441406325944749750357134258033674531627697125161689550368139812355603153954500577702742520735523968868766912585925081131206597863001925331827263583281700507212605375659946455670871117112128908623273490722061770613132299594720046243682255842189774263290404350684451120)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [13660991552816080000621445310265992361082718228378970004103730953674810936130988810764,1393962083753946938481796895512651570553357,2139417920078073660926666220053,17526111601279579430322238547599895,880106478475841633842861689285066488996226509862681491705688721343657533044867568018592670654,85075865770822368599975559560033870783,85078462236198140273711217080625931200,195422894617645242232520239592665131092718715947835915749487470767967385592822,673538885160959855842153310956572584888608921573663743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 394909021439320172048037448051563185321560441438274374105957336399262828516346906460130865256288905774498015049228223966469019916407993268624491268302012441687529453482429116415032024926196479941742203843219412182591128241263993827809593499349161536189843647801330815599642968720490091444062874290535909650182110160610350548866838334479743064053585896265218374105081835124862965422175017594055464718663145256493730949782499911965708534971021462055237047124303220109469551907900211182611432413746856134182988141939851855089782081161284080307868331102773185825797168399487666019877923276714750482182829481412556021900307144870147061878416680263675476904687352000232968434919001457974908948312649709809334937271550438382342108085990692106609923987511881708186784241194172355214176820365400278718309980845806973067194286252970333924814839970904769123064111236571648051914453608604917305565734380126242180540517435227424883474152773531943765033222405610802033659496804079339025521713718437156907983586518118497769341244725209895587141248413787814510968044894403607126283880355691236029055624954861466640736197139118026734047919389700146988358474983774169430993111174988426607550944800556047880269116766485866766395855258125314590405536715414343477385069238573997341537295932232302434005123541677356193968674373313548909172609549800864996469599671460336865805225870949496652647931346708241691575326899006032744832874311753234296944676527829951808598953712536240084790097530739537828267958012695696603366235737515200494843544717423520968261075357884686380342406554496070898812823268345346969251027892837990532287597572307624190853669437885318107206680056921277008760968268864467011620273322976885892661373015370938569149693333533172843759497497784324049798628897881873647449122723447739110500223007322530656876035600410485641824060852105484863084019119760902592765794982128381760342504515045997991117551791221510781040957635804429879089470133915706520819409313554030885299082602057476193413145797958380108048060189524642072337315881526571578147097558712739305539777419639673521938894759756007197937836203073874858061556627673516718409344999901308086178001687280621855230522749140699495214867738285996627002821274027300947830326109671848411245749116078360642977163149138040950482401783662775288121075435095492310119699663741801358403147729967693527317132199906875648128505392715321511184851887432979062965945703586562239652673995328389293051569463453124309413508357199533972831582968462372265559919158091108777056565414871905740647003843352904000518746436614313481255715275517530931169770616617224855963867709813470144799235610289153701400241656612504090452331087516327072158124938095735238344443665277126973490311456848098079886998616007266080675539377703737455572852541505533)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696978714916476474264982386933970236351495,89160878097989621955873722949993244981464033010700,4110115690790947402684741461006,327668424647798,670544265361885827702475526467159273809818507465335942,85080409288095339661941498308821918855,2898441115102768541363058198920089739253415374271587277887014791455892,4053730089504810133,10385792148216774822712206363862170,15255065550300759433314986623613685945437201568,2416681425749963759310915151010,111409931429,80425352865410923026498103261363053736,102681597018764892668892988883378876855114051232956,83083808856980755362601536536185283773,82219102154352463607275593171070841758973279478980,309522350427347328490185925,1225160094902656701037130306925262658479307,305885979526554850129716428,203564637182889454096506513596184399856542192232543606862864616456636563072229,2812866964737057993547611251942,646599387956014178607503746195984622635181654176834791,730408836828167566109301967579933023911963176477009132,3763492480381246631094869959917,3763488851832684163550658045166,30505982130228542017157719531496689,3783299521305176830838654838002,673538884848477163268113016315054440083053513666077985,58492928645972421558100986090490570018,13660991540150878528523791839975788191822604581888627868734917601690598623259652662616,13660976718762904012338095252129244045530450947471224469980922474981042807685091993036,301054408372735064688076238,193450860229511541347526095,455773889440793453876880848,658861771611135318039917327314737299072468,3050424504443899282153278154197,658851136975565636971691910924628455466465,3525793482629349026009961342434,23043313114142156444537213973571044,116242687461,670522342837325863494088473302210593112620138337019372,1584749447000158551134352156142,4305947080325703151,2822658046391908618701372401136,51428123525117503887722220708081201042772177940210848244835839]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 260423809346701910695302760929523486059571617322421534325999322098702797769345358869772068694248365255371699707475200313969796497705130714005648261350286725233503672793502296007025243921643929424310029666466415368624459205866675998774150316451823917316812142247619696309876471069519383944071014100091816374920546238905911414413606213305687340910701125706419125392537506037408750451208566310112955438717150664746732127081407176285401377144870642962052642063938586974608591884548797989394332827184936618757766559456044816280068870372273882967616153467474045619917722605526932767273589968124069441091748726738172334610382623868187526170065056896059075584758275168131123025234414160939007177537267591717912969736461818163960733578322003703232218751242488576723697079692794925452683839175204892854545048907174224956452487920789672348341863399667204608403262663917748062897742718703451195010964557774720109310494399262662587733330804396068782603217313995839254294584352380095172166954700320647768238410968878040565518483965642966682751700197447164115476376320993219204996744695554102374211609942542238728035379184729650045992568462886997968902933821798002490786897261733815960154393075435124380047151276705557700292012487122395266398261911103053931886139117762210215513807140847736691116964276800141577812440531009461044530077771298142595311585874948099253987800213262314670718872075882900681976528958224715458517007665370285699005018177700649764902076895540250862614935524936574020763216431231092834299998130713978361924382359804076201626691377378833094661785355088447854030522137518604987788200778667012124075784689920545762967600976818310850098742641729980903871737881157022860316133388196457276980102118961349686900868542177469834613041261380985590380539662422665620629465214799984995095433242772463831906562689379337953801990606223349034436714306422812530727821835954828100961472008437547949123360042446156674089976698420737340363215968487384880222637103432881540763594046467643500412323724792114788496363265810577196167017882630870235584716804584745702266886737157775738977093133462779336353127597538392920244378291334939746669040090392449078530593153144542575454848150001240883535240193631928179225274874718359959203514409342459626844486547584731439386486224491008269674110810883355972520191229993263130300581559088582857948962629190973088357902372717113848735625670447957834788452867960774832572527890274802065753441536245677056888065670005483680325249814260934982672857950270922804940505035277509471302248264205071724327602282324130857891125083436611144815867364651671229371979061298056950642745123666700832323496406235093830642533695187119028144773071174520562824152551758139805392779565904294954191769019426759191123541334658554779527371046678295497188060487746534185522872165898522418950629611720517981804743606834970460340915628270655527021931018823580164599909598035009013032746635650308669734612)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [745374613014534941810648170234915868626274794756679172,113020544520,50021243569747207994394741403999256518382744407028995677627920,23854457614072429684674580723744306605850722400183039690684925298371602050,23854538497196610274041936641283252974305413727434662575031378175739471612,670524169714372527787350225800709424918298238392870653,854888341061520011152530276493108466820867,528176061775805916302382170417901932783365,229719520333741153487628038,2505856629907692962595205687047,2178993308330280545306609067784,2440138485646239925013252028861371861309494568558572289320499582478097,7003277990314707720658174286629980752826738465,3496049064678757844438171133730,64474616915991932551652431732943759153,628619994813569410913279474578122854447455074192598835,2783002856490740222604595636021,696978715159706898119611463301403809294141,61149356139072222536005628371969386302,3356883641777261672922963161965269869012068519398712065230226214758229,165506411576917374084186690055894607705,2505891698054791874441326798682,115168159579,3188933404172625758,3763492480381408725488492259168,1372093613001990414764367662051616830662570,5517624559100597844890418671166643060465605483472284690352,13660880339036502206249502024980799001247911322666693874147273725687906492021521917950,226643758835797930633300160797047498751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4451752116355600189388289585228920172862112827581991318851243592230563120781416919921108379621160631599211783149711550303291244757755679839910860541575497149616073583791782220291106911942294343822364194706514839287772160363625382865962911289797056737173981587230097542424200939269436956586879372809819701302300503173197086758780537252450109521016791937297417971966089688949854049149928316318588596896149020887634306587294189959846028719926884115469853622261239904653241850550097950914773588590543933085664034167767938599886793247454377195322763961174404723334898948832546868819289789623936974398220934658296994705666829431897199741051505630134389064300431413201877873501476629547307457325919763584219811836342780396221617874884070493807012709098734006991011225155256597920344339269792129955332477426993179143728302915099509749924594057306946618937900226781434551532259773839914751129324125568100239060219954895810012397696409694346219893346928423244608120460155149045282342018147609698707671156038715709200980623509994267495885588204507410332197673114636568526025152363879702740474040250333547417259890715495397837172454561248410521807719598454012992884732866543874634373573602409752080889334355459970956331524967121718490290056509955437272569342035986208133930019582658845032724914974716864855539149073005889934596387766961272009070224463666792538585131066658875214134921596822665560704904036849968206136764631014789228450220640710045439635213832080533343921748765361051873268841262814358836349014626433728629678916021397227033438211047185547324324920034442353503392586867074462841805906255274644038855328792188649182795247674351240681718254053461552877605608598815924471527592173454334067688427815995657979047048525230401443696407778793698902784918733898230791527359752832783159085173303423159902323040619743637407969406790988919263954557730060857161958970339734117379583626695123032579359817922754485330649096302332760000826082457546347129431557899012392588464075621950395867378870049562091340974972271739205668062027742018902576305598315326124457232155058442603480117006381611441277891711868334306154098942279236905391683583463069232945181476295228804170126068772553767622487675309102287978727158778150996399978730543592702985296696504917952620510969353363622842636279251616959877060992726962684737811394730495413570274773642941329178485949919711412273806677971884612316003832315079441938323322804175113108809348833126043110713349089098283517935739593768676653389786104602902467964423551123236500077432818140681802542916148433388661561732559090625119847362972288057683316311493316662176923751217143100333031988579698519051899206774188756503785701434703288528661366186456908294090333816535258660823504859278719390959425244657753006997179496136938753296485666149341614314876032585018567933457658065562439349454513833387514803448239011927688104)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [13053796310215961871587170179098449342922159185462900273756082347644498902894894262374,3733733552221550857218802985063,696978715159736631650144885105955707693160,5397411966592114127473592854693651684113655913,500954135007768895220402264462291083077741,224372021893881589261453677409097783875543486604772604838256541362369491249334,696978714916476463379336339181807375886522,696978713618332922894503631139159767918789,93547211785441432194737451414709401635160091404498,295010370147111160102136019,6106135768211643823853152101976779870358346291027909159150,2783043960411833435905317677297,1355848462382493110697730643467762588068086,6735440344950095704120754345989553524583311610,92084460778198031412871522014387569000846778706179,114094942468,123846600370750876427783573399534678035684495350617854790774355828587318357385387887175951,246848384074763436354077065479441837422348848475736168376689666513,3926919861924642884260077084980371584556227565645621066989082572136289976293409433398925996164917318069398015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 46560762443530086023119188149416366750465125431561708182027018260758792346625932588236052827228093343646818859117380703843268683611026978366870420436448619173069781000676101816102096605031325025568451955750038099928850009624118814722259337540736890369660224041291934331680194873786083330647296354009722922424691747031760631531636218371641659074546360261679658784307671151012833696027361811046367722891526503177231001701850984718858396456441170407340608159195747001337179964849441297242085124509245828721668741852746452512832656105348719125177462740713024817862977078096506990790279844882899174780021250112543467520418024270935608312638953069608023246762331371272791029869155749176669251507740322844346700419569684887348899973060995541843656297685945124485369462194053906428522797488741624743804630515241018034335928601413254770645172052356024460202873205029576095026602110528985117663024014865715805831071860724716418673260084369577443894672769395386432391306031523169837859054499416148456073237820434641921470587074893151300803929155700637116200273425178534426658939903571792048731672284545811822071470085814645694421750569042596430154446157813650921127706154937973102166612636621799729408319915383209123118688922892050038858493156255038404114569320895733323485825526377207116264951604814315212953572558721499951072030470051372293864740649342140209268838108168174172805875274991352792986656793314615897413871639944852628853888399630013849084551686537512312714741375678060594626364238283766842867367520311440496568605984024284872919029352831961863823941364720802902528402658558431739143762907551387663750393694473443538397857015250710341776289176169645044230442023096952078622891564835575488840269325921942970749812775628803240234489441594659661570259635945674490056292873632133094786935009495494910756525490510797279033930400773159456557117087181778145908880629400003738226457182227763194535975513105010159333692302921772041092228788578150304096478992142848457138714632047560111738708352201899793002785575323152188987601567541956274727384881629359030436466292324304428267607333507334549914233133753860952360076794075351530567373051144491554483085106724409417045334876498100211784065517722234105919373348290187963876628852078166653118663764133395737438038987151410230972656987505341819310293381146574279842246256555937893440539882767493061590546627548252773006329163798573534184907829871059349802466486724832976121348066548878914527268854808674411247080981556750292207455579277937966902916386021095994004015483037782819459264520588336001135233008239118735205859323890683004093632759887942682783455568210033219227450190269462055490068323399850786864347167443848270830848612551406058437918586702208807333893600757865536315385167007338559850345417807202100851391516881857215785569596950608465286093246984149)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [22700476582530030831688095839261674938468630699188874398313000,12668217218895977696164887063205692574668302894,246855415556812377859345996966392757104676124563807045338611984958,2822658041669001642297349122623,5272233687963763423402454316694467913367372061165629090370,28558900526089675608296515823446615,5223298595843566909157872245292767410844890266669100182104,153468778915926692635164436993195413394882715593324,15254194488525728526929091183094382,30506011840789780536712618435160687,4070614040667678711781740522098,37783417958417406110387,45198099753389030289984308064023094651805883592846432541223623,696978715159825771800767841024046118480633,1203380024952541197647945583918601238227710,1148890979368570627246405889747279896259333,42186513199007738012716960768879830610330741637820003434244872,355460524292497198847897335266386223756413864224220491130398354215,19658330649767849610195000781481285019622334354791263547312040068925139756,80426164181598483535150519161618836269,42185973751597887160077751101282834089289264968882945262234414,258374349217103783254798939010337116233095814288397955790747085629,409774025950262103470565507427768433128546149896402055538980563789,6106135773692274974727086013014491223401948472205699066710,3356868831231688735238457480320697163241145911187006631604207821138792,86177196905,1489690574455090806964499580952837796492798318079531454146835491919609155358600150,17850629656711040850307089095302180174679150237108429807919557436236012394383648487346116466365090719025271643862180626312191]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 34296296302603685703553103188718374543691800195931779629628448161910438936531294574172775247623224324215646953142587254209891952787877089157115970429811023373739789318017521109286941299421525517596353475540541354438034007510593983493174596771433154332612664688490672750933527141588415509906875076126473394121525417275388420540382213974106693058720530140917310619313702348942899948107885258217110053266661235604496452008495192952337519298325717330885983315353706310286248691296192427235297218647524441887493721553253273220795854781962600822943350918152749243628691379796424576764659109895354907622074115828625158536114707930855931866061856324389251719100331496450062436379895517042962160655237199248887214497716458443153331661648113840864497399853138785837630172548445047852168796565760943019098858308214214883739904037399589716630466775273049526913208831130000829052772967734098909755007690278081548384441674238199277077810254079773131518966525313103835386107238391545258496191223294360257291112898028775388921781202391122919988085613162965281512675686833728478130878223498300862264706950263115849196411239147256886210245948973035206007875945164825473018745320187932913727336860308942875667282863400700950950788173207462971933970100112328016167562808972584439901316069952782695916105506992004787786038035591158996942849706867764771376293640097764786395602642143877209451048257413176159100988951769368936175611460410808391891883538177609005034786707044255499466659068288434090528049824416375428572238520810011466933760547790544770292892037068360926945292833977002167919311912751233879470120777594497194130557527540184855226050914314470569988068570383028938569177447629825244843900356023827297854002598591982361378636750031556507223616376891238879127632530149118885639535956165709775587046949312915954609187594042402833993828393649001438092110915736583431474633497912946755134875019938087671200159215412838152139731183698185406379001874556344946392441301632798414779006636800511551834634219284497902955239540205705578188771684455787183203611334864947503464431248205491101777899469747261690143682650715349666828001215684046562135330713790191811043948340358304081927769444811439410228359863560707471387505761521771944601971458902452752611146390023458051696062086639472093086999504966393560693601213343839721647124791337823439328855661858587772316202715534437341245628787551044172423365516742291473787245493892595314759667162038672834854849692828738596646518628540663782258651976465463582171798950825983756101251835551969907046320441018909564196075409478417440488043146427443992798408521951503276987613221434799715241409503449268970723340990303670913414201842445042530909925396371598998717899205678630280069794399708586903959135373993366394295573683890560234283446239448061708930863804213564424113193254064626060542251790823616509196066139644753460097914576584425775512)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28927655850932153332659576462902555467828666172104570239626347,7847227307572777156875972429367208156514688460437712153725,2466248598445738116050577992831,4630248034129554560,2466248599036051936410014198913,20431339713999105425174209945233851235573410199279953342708675198300073091,3855518929074498694,1176158104351267937225403544191090550910127,101209517232,61523636462724291399048676950074767680685030525205632389021121080117093992125784485529571483959307472,1600899829358030649607426301926262469295788165711972721019152984094159203377491166,11106778446367742500895771396593903706864757984,43392476921829632833875131566439075205292442763277118508510435,1845466298723053779729949707768908905605517363024485732716551902100998317932948718,2911926032182365180241520110039820766498564068853465889044988959272192,140245480879952466342168472090707635457,5517346150706395695378388786807257365204095881446802468098,50021243390157886799173428704618992546269777805203960433618187,3367302095947641991225313733900,2466237713389445674113899212046,2466248598445702087253022092560,115707260177,4100212171067032228439365922066,370281917996879651430370842960261507696257740344452899142741142820,2535573240645593200704199011621,9220516915199102320636307003103454759391935595938707189055,3723878398533872664338930380096,3723982367187467326339911822657,22717170371062338806881139238251842,4017683700299804008,2139420337929748923379275771243,3260977809439731054,78433863750121253229365445259921337711,80427868003075456252084547428352142704,658865094681134689895133317838673648692595,54446333413431761558496597556983573950013584846203,2139420337929586730020476235132,2912005017003767404584511465751884342895852703944036816360745313119647,309521760131561166825893281,2505891698054629703074910252454,115708177831,261158970269176840963730856,170161387157154585189711884206973070761,2278068411781136887206225063350,1845458155434901764557547609959836121340821780338511218511746784742924587159137757,409775834343965333179997508055831266021909879668640411374290611695,1355828523638107132124878572594401634299377,2060181287704392399250813890036,1014555827057367375737655946037612643423253537876777283058852180667492367707253084148665560575]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5704050626255774358607706852628833542879960991718540669293720176106630323221479661743915897745409479294009392471409499373376596821564114491856050704666789569312995670457600590520653668904156548204058949269468038965635279645671030391092467002523809267390517595654522922885473230722364617062234535893423529827164654739567633314245190438552729296223827758965180141891481523380435949402836441248431801919517048382873367386050382066958184551924109887375862941739448711691437919812956674438022464072384755311411382988657152709487378452883932440208368720821983490102290971094994239316921751727672911261107111794063606752847261729697007492314415556145947919938943117786928350582769381411800664746892234798106468201267906642665260850350834103931158041060759418219096795297998468766611538134469895896539033511147112839603712492349328438748615226937198596278082822952994433316882088350917106982958200753451470075029390063577120703134904118592931738117317592547400821696200532113270386232717281915687812393626028397140429445016212383762017708739737808258361901108179797217193963288926846701712923724759938342480957274116287427877794765032526614153861564903250046132203941441558057929275793754225565935191564494068493937394241162000792436758271362753694702296371994364385833706576982959170903606302751809657227834290850165573297261786976172600912139773641871272742345817457391839683650437230911062032326560018914054139974960721302054768547854564968946457585489482551041957155439493276433011647736631759417524944277906625025060948564069341134263539023105159445237165017314187359016008822030768010727689334410689352703325466042292155669747512412883360311575677235361239273721287986517224147989549117230599428595272457429683976545009342939681081595109842171251802479583457197894850242172578870815233259177321382357597767999240860208278163914015299139565157154947935366067568737446912499241566220188398963452863367754124953546631066551351064781547823608537227995221182760505076038618505928227542147058822203930997042685431787342122343759087249447339445209536351625736179562931137467424545734188061302189778421032239018721460586255071861414952842933826228921905259464948420243186613228249920036924772380556258354750179663232982086887097585226746565272297592336524808812757726352698374120016285236881534662959589549536439794272026961759932502656810412654351952551754529555409178866148984968804841282985181844510401111419605494382397344692325537953657180730873406717730973732937019294051473565067555325661773169539434019569981654415245061990664993722062316177128607933134052081126229349101655421534919879235226338418571189088478601387186376683219014475718400836727390881260469990250640175064790435626436066417770382133510457022651731462501005489361994691331934755613857722264655376367739169461259511932222531978697520408890672860116776838323176250250487983749162910327978955164313167131380738565201205613191756)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [195421348653423514241894932511956533169621024669229276598416389058634728124020,3763492480381354750471275687541,305894982168248144163712633,696959437215928667055878524734971201334912,229723652836803212342013569,18012919148380612995316553119018626,2228553230421985696149980950150,111947460231,86177656456,696981374102783336584288512231770889924235,111910842800705513166027056965771831163789117063019332877240766714985733366303562169462485,15165862569506312342908983744811828898358243033,2466248598445701970702373596890,1667601506366060562443512052300825290115338987143292140681840304148709498809528210,123349823621167238133090281278918547641348127810891092811212786354293926240928484068569031,3356883641978177947345575898350336243644708418340399429606655742390242,252573522707659737040825641537372041196,68702707527848086814079032493675388585107139115867682208755711]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 413664651716248839581792829632710341611534369479652293495456877496102456432859924816222583273061781582598031539658960351498673851532820580021885461319411554497372499229430347343351871165040841159083337612344210019800630455312909657749193955063643837938746841864420281677967684609170797478015645312457126202518737810957601960958007989181705995319342694993815488430956315845962548298274955748189650708252342518897108521091680534350425181306763760812457564670848696454134860130324024268173951421997866639690718521327249260025189761615150545679799239457028829439350037580523693710062159383319934772790861507098402904982489301707058729998239461302490686300678835682847963917441757701179358896884818571587168324750561237930962126973494799502098785671919657971282782526307648639796097259053367717201468571080988239732895905181289405481748150718176474941483287403802480763141442124009475992511493611840255506829527041351573620851114062480340609871645931006198825806554767236449910665642406844432505518517184114944604439776599745962839319222715746624853821632738391367143384006310672601633482232921442115160435361712743257205244153266755683377917578008221094227664704028886366009432575002386675089479551602156282931921933554475407053882014388017335525629727995549314988056426058340559721107359458195286737131035286206342039502897481071264850984609611967110219891377960737314524238354915042856144266801841011639538435310529073008100126154340370168638033456984354354180657701078385768273430428153578811888644303880596129870020857688659771465666287156821537403576630139453488776884261054847837094236994033750395888781863238268991771358766468767581510265545975389630156727143118753266363430730307644386136258235267416902627325546409339904912281385756324627495358738415616525213089142623616049008398461129810688183707284621309247918269721373990670100547811952015649740714764886877404288811859564921706342219436733472936449215783688746425651248096667913537980324127764505582361351154133092341099961840289442432455844046246642890423571791102398621467137299957584244891267789885021646787963719403254096638350911042921138413011089929364745471601874967355527779767982318417861181582956819451941956691398534879536041283061193759884593480584608886178074480280004301144654826874605869474862551562442851942839062773973680684771671090937249766805758610733673788214673428966296114617725735520393174482449747520868946208584324301647764632950590980081215254147500044214691721228769748314235917878597619992419908081966803177530127371106724580836299126933333868934978794661215038481690792978497543100865473793891225130238004622826616700775241082310606424069599436123697012658000305211367652061591900192460045674664963067686694723600060125862902387637061418114618707895480121848110317545781752445465439703630645699676598521237703382402835627298614699540857597531573997848)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5296933206669608390130338323956056114736908967441739427864,538817876078660,628620725876609398846064231455205559959739484718379154,64474616915991933142380636037341393057,4630261234711539874,3405119383649792163,14686049306118177408229581032960165,1600847360957490619531587279727166759286386836812292661432294412912109997403582949,43391079178132535944630369985499549291187430384534212367921651,409774027249911109208299639980887883602732457701805587717543047679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 27322133822584494436596188905077308055219282061333321264794011459649443828099320300675954730495220735198723522759197708386317638086063427036621429467124390570468965916717042800129716486068921905334654463007627828132457536627992529800682781727267240451911491615785678660419546943333894362855807669290550273499425495037474864382598803373184800266650964093922632032390553947408842002507866476976582878016428030262247723920549666701281162808502566831620179782249393189011036053317010617104035623203436900049393213875069909147666817872407455342684378544840872011717101049841401554444734254208432369452598221056280352855096999839595950548401494899425997485693333031100422937142593690922324519677145002264054812797486781745514348614900471759397769900978561995089965691774116720518699880135737303275788109848718480286326411566418342486999563680667047254219622503724470674016826215256729201043499686480216750492316882226361191889644486579321749610641054417491370038366467291305233116218644254550762010813620117627995021926144445266899855068204084815128220671709845806911612695189648521307341827963563867150825693795689703263978988576568219245352230829836480002414609681340322768591457886625845172630451243465564618647566303597706418856463154618700458809558209097119711109465275281187540858545061787798145614204275440436767179663242815051341508221284833163300817159353616884187765793021901025881001969783540468788538004526984221536639405321210240484413133019885911699132903014575110804360848881149755085460585062558596649338166362674527118497115081442257526225691260277556757248183505747755952019045960280373230167484898005578023016667191841379898457879435442843228761201283520736266180462177582224993987223086203260987773325714182200294412063258804596349939737619790638341126510268402893653764571184386645040164678621872895146503297368587347875913238995120314935738840344597558063622856617669020329949831868969666765852619967334053259646387544109692341236255654193253083894698931031639297838406545813603310711392319312388357881761868685535799322376113590630205371543218297648542171078263374008766428978363073865782791647440014852437210791521664601562311231990029785224595900617620490384760854693169298583367468147949735186487714156732406893695221450596727542968328621101604962062310964183099109046341997043952123737752433415807120197382600538122087152432317490613789154068264448371623915581121813878577229797977633073601805310305480058211002669952429874478287615219718896379164405130361091021159132267638261167481610660701507431727322501939800728609533096754406927490690085888389559498443723587205252374517120981639680591546392214832492901056968345947189565643712273623432193300976002386025619819095615842208627168893278802994954034036037257814500389497545416008964540399210318857083303925878455580120523222876347014343613267889)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [43390098249263065812537235293973018890528493116149705757340428,696978712888096815043700384670390925538147,85080409377229438570808282338099344237,149555756648136411275625506867144962950,297872083170281622079989796140854016853530033827351099873142551432,4486062470865826697,551988664087435,330777754084479735111894778213628865800901520963012331292562994103,649588159116560862010562388431529675095063261749064653,13600290547962535710252366926278644228740070592065704935531498295869649260993787343867,5397422868256251734136976898010314132456879103]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 323304705501807820305387960767827256122267309751268457238891388728791538908311569668239633236683583620423673474132557085160253992048670169469543999065834587465174988700506439760611242576049643937604672501220686310896608857775850482951548241240379202638919740155366775749774240107536330883751082098219964448094839487650232518455871321111036525326704513755788107212225844666928814119503669466697871350570865508149588859345383610674122739979332331632045826851522837278313865842928108115384956252331016896009424415873145095158348569632431103353967975180013862717856867789963057826957003163352324007162175583828386411379964894125561544403899421315404742997863060603821464346694630497739505966065007087170009713916982498048793763558483600895041175984214156678195803631627771546712718785470760474616745416007739116865329101898102532973541636405788973683140681975099914612250385971370511414501786298338510372992988112434254221549355262752415317194108955843609069664017851147271136166423238738796563775430469934531574857864741658058214778446286069780938830972395359581446763872615969456031833735228071666180694751198971994317866947524941286631306284587378151742434253722829480795040470085123829511315790082988306080963588691755192336834743962125572730560275876627958485746965180446671808905725989944491970793287585701676774865576924099229775942024912115902229141970842593984878644393136993432957284831229792057430491448073584778707059359680059365378244512270416842941568554563521783893344131172547655648668924963201359680257842139888692778673980977778867449598016578801800626087964262876125356779365552425589298174453713822557827621776198386842669345789902704560283732013752020871453987821264391900045922185305806728918989744347385946081438341550974175675921990858445599151128938739983719371067985890923849705107631909411250574063085830402146375284871007767408676155578053060981963466744312083254705381218890318257203914857389720217447834246755958806194482999352741291773707288021991206753777439634617575112804335049005834783422188283305786764559663765575127141445907750775213161068673050841037494432260028378910532217038004208682182165831159517193585322401413899339125919179916390701600088844235188682874917567405238179806700492230118164260381021885289864212561605316412490705472215099641007024882679834365309918347675046722800418471291320968956878791394837217671699085179765706136480222309803401081676864479324170269138951762324038140798695127313918844905410707727867129011534498701151333506859698868966088894286324358302905750833517722669259823011409662549863759087928791786504266821980455471617628571588921089954125561883960459012404590270999237594033101040843109397951779428721499309319722370182417458413887732616573232530313435872739729711863095962697661452330018375288202497361508)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [30505942510100442195689713325323358,3405132584231777375,2771054270328372904258800761628622429012284014299204203775,34399838300349620723728113476449539,272040189260608449105835268,2062681122916541386522338576253298631020158919274733301272899185980686,301054408372735060392064271,2047364698541441415170712255066095569483025,205376111140952779020607747143664022807,35274390528624593089816,85080409565408419409273415886410102041,3723878398533872664343494800666,3723869935315049426208776008988,85080409565408419114035370538346460445,3763604910925408868345191478563,4129922732009773215860739912997,3773395996563116707419159278886,276875892503038181134447911,1600884451273642078566777885359791891430590692769395053142514006272749646502868347,85080409585204574687299987454724552076,85080409585204574687299987454724552081,370281917432846443411709653352695685814489469240963524094046385578,111910842696947662670113090406767562739149963762941890208961307056796985266776577608660408,272040188053505202720519613,76512671167,500940842727612975655387475453718418339265,61523636340477263742903710564988443237636591938457145179614572497955990068565559173500575363371283935,3033349472028859597446867261227004595536211401561787774063028407514609,24849198876512150735759084425375129891276390385459126429639523310831416827,46773628245196808956330950443673035603147191662079]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 32016698808274527960085342335566732930486549828782498377207486595098704283845698808252815272448310474832302082798374040636290439515351031493074945481424673606072630404686011639479583143883087908666436641712514900330577385490943151943659326454431783791614128432779455762060267976152344208017324370987556342537001392007040070490342738229785597805209690510793458552787197074175692767425253309818182725147840876938907014525890010670477006994557545048075470191635226329803284814598557890276718197996219545623472024509569092243902690334734530012446276338479677364143295036750428988339571277677973244275812929926749795249106616138457683138571086904456912330465478588799175501414541269225000819639930493875576034155016498096002135982156984538268857780542111862644615858354969374128224841935893189325169855593515991850780506990256416224908815383453599705322788321616293253690041419104979280184908636519171232333464566725275651879982911563416396667747556849366549777358119520341094129568607549531472364899208389036131492694033518686495449319256534740614472381731499250960610817755673201635506234994379725491038761035718047344319948479175613337074827007188389082095062052686015193186859200668257150956345478976317485222018517481521499904473814731624325856830296955346655358836513367006738408816263047745700793125155156696693352686040266652728766966518954679450224070508974520666870037020436444857456510212806709770835627024038868211942126594034278204864785009195269467956426375185300718243339189704982666606560910832592410028841465055089171972911014469265119447165472031701746388149023274381616947631031930636917752910960800259890901903690816495713135984147248339906275910108795414659117132656906721342040389881679090919139729149999940856743815287804905741849152630101905724400036888593537408546431796913978694958984006229133089023924131014730423581088775921370142723486485305412019693125513283539552852715585727714039029968972512802231857050919431064856923575663835345256105762306233877812880125118057983855574268601359289026919613046248993512849510619305917626498893506632500320572827011112306068518143183667879776477815645394984082409192125491809720447360154820278406119271880492363644432695199550152241892042697067178353330638241589594884811970774277395649088617536181433209132603752103229268954200556936951505068907888170044250666786039131457076476663219117951579459570826477284490913612346202228353123270270966588784641160111497391483048253457902297747389959304716370208736400325129708295679964206237984483571429114156963500476082243294713742629748170184713066535044670946758909782437952405838588307927955771388282388171637567331611909038061272807988976569445729503068578614591882428127906983225437023038247986580092703800919560830976058853755040503424243705639194482423031199666220422971394701799139022396222173520556361127478554464488075351197992851882552)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [261158970233148043407832637,464033369699925,3405119387944761086,32470161110855148254986,3367343204000643734258934494988,195416048017823285197761511059001875428809201949503149903204981984964250875828,103776251315868329384338292603204359471398482753462,6106108829813286129246451903668719293266917748903699429328,3367308140872104142332653877202,1845466298722878461084961481392524756034204229504629947437220957520990235538110431,12479719023704110275899786636306674197276996932670570897531112290924017634,33945288105427861026788,3783299521305050677263940040677,7209811892859896994194982430893641784968331301286549413394448220395185658244316603148999235647465,13114504739332271469891899359150523825893300990663253560839734228816876508073651517439]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 46612186069809049124062596216032729951007997260109393282439671252562870232333256562198927137003015589107847488372878468141376587844964204698818450768724648936041524121579558548798048222442669306269996741420432210057322839820615694598785136726757938851908592195090447288778990468784009572418351353150731972951404809120456855867446229855153607568589820507221782900422505727418921277738681688322338928084311893935316832137548728715479957324391411754396577342089602383947342183170551748527392132131189086559714867271757986042706134600508438003930189429153939625107205744196063689448065041559022964846170608617287320204074221496522390127455706316650210519615539287791024340404268876557132476851935593893299082777075070342238206977012564993365406506865345482830412174311392018655663090278116571302074139647466283197008750195761567723905635727558751039611786028823872866374568562336513388527373044996847934500916217365949586120555170823500580641884696188724804421790833043235517916048411650993736826721323600612916594155817690742809814558537394504734359457556064003751572704809936222815469126478265186427937194623980870389982516665880065547971120008514388543068053613903446177647761515487825797923235479831473667220460556964100814315450759637697519133873078854637355087475094605504566491821717829994408784420533032653891148767397975308467250405977808843571003037709915475530707672496643096084462076934650572842687039705270638744297899638709704731369134588173842317226172121979722560099703619714080800713090012471648493694378534819319627779762514107791261456854686832578236775791143139582323795512067190444341108500130934260855463488220231820184301034926247816503532366282528076269660992667304592130231278678677692661054767533104022388290939921820030545149079526984427732066098617435791388847236946367137768776893318369538822261301863498408764727724220219584015750998915126862037655019196139920841944431168016963337955841719350849725599920974998101768407622154419279467066208561060200851621353784032951938690492589266864104353807831339545428390452060082062224389479741285239718809690918315483038537090807763747551023993522354447163754599611339096728092482510594240795691629300085731874418487575713050557779821103802041739819572246492085516582782680934955361916208758010662761020011194880617554126417038249786311716177379639914736666023735825794579191328196861044941081801032610506414805160087993668917660980470380012780169302121813772517835554697251349660773295404909152095136664950182485867706900636742615406627321021911413346761334842017223024213801918379905484110116708980184040787751992372326890591668158938195554593601137190901616847637504262059840978229962394802383565276989094687488246403872371954566336106058947268369941666239234717538267704835932764225308257747263256442028273597213883259246326465970880)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [461828554846755164491036683,3060342538067312797524101576716,253902021312825652406761491,3763492480380868238557358766101,17931789507548154728430298143438871,464033369765912,261150115777978264850511898,227301668694507496554772578,30830500685095895031989242018281632,23854498049049086761476214429985776532072650746809187205408637163241912605,3773395991840173693419876530474,305890112173789270858414389,253902021276796855387797814,2178967920740494672309856385335,25962742186043669686324902279264676,2228553227175755047148752353705,261159413819881673613490603,2047288275071379202564536148503400390867396,1667601507360518648347811434186339981862300512586702589582368524722159492864686559,27389041430089907124365989779686608142552642150471622074753643236338874877,631625224633317973171051116414000811096575]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 102920830489391920227377093885773527650276049326052158629706809558722191403696062824165614500660625895439126277810234573798255365136806649728009752353845104372940930801130108570891294130628679706995929167427949278367102120954424490939898731201988302491497166463057350879150874352421129134702022194802964539402410782382110706639973778700801325768967487331121700328758537794063351306507705069854095715348606385310135900681339521899505885929414154255007713375892116048691543704514176254874256919884588177409858762632082850630612020191140137779631395317495794794667809869472089811597448723287438292406467510714740859826288275076110878355052428775990483008365043608214424089261319700776576884176489455378566395168680823086380083075763852720232188046791932880179706690329080305127786099638344577632213325766720593187755104763892279770245470443759474333447681211418272712523525920838469363986879667329383163201400519981222083604574751524010502267547428959337089967449467201532102375399807499110336961519363086318617199879867616158662731269947454733247209316464085332607080405723732357994575224020374063933175748694594469721885359443174484580851272608239305481964018946295222186873679507964402081136007910664670159393585157170597186914615064374605912282374371673252561643771097596286653800161708897774558048694268932911125009711927193842577420523549445817855378255499933789054496239322744535672414418176789948653810749833483928641240177139082984955553532115380398672445587663938054412925178829155979754992672820818015438133029913319486796925675980964251171392676681635832370121342265104066510221125230586172912722613697971235605791453344327583299552706658233412498996890806974820828480285355480517835490271566628725842658916392394929708060371328675012922756774099665348664230656742864619056756321052891777981038120672931454619825141017287237326510633567817048587040706008310837638513830485636548721249933377181534750324745464247377412643782371265772082982419159123386355008439222497500537055904296137123048496948912100507938982228475704745034811133236166807730674173085974569658880214734183247382318112489034804027061323487430221745806727374283569296210478181293349128181023643590330492416427529178696465665806068757976140583414844385292297428521681896175751374041444431566888818909493359557661534153730406089307496197076277511062717268696011845968051384768818822727226638056914664390290143471673015408167072928524867544788621200362565170989860151994068819735081319898403096864621039600531546603068864037963129661755759309499073024025159813452924862657382830147491687985762773549126186692035358805300986424569243576087207067889444076291646674167854490086444466599051776534213209639260547256171774658697045724656454570781082499377672736217120959136240891408560812021931453765739138710967355920046252137451763975405693015174816956414764048071851211461127495589)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4630248007016659456,165506411458017094789034281427580107310,30992789678532008598214867193674287,29517763210385475910274,2911926024950015824878518171371147226641748899528223868747116303268545,301050276302176912354687683,80427705743796209186721612236208454340,5709491709672887640525387193916657510344178374,3179184782133857213492353776327,45803153812212018874504323989431710922491909462046297550895827,696981373615767782922593417164850370853590,5419550830796021552959839837841738820487604361680977541903,3763492480381300654496773192464,15745023091536398202709564798879574753651931927,46773628223418737879296611076523108576694528326424,23854538502134731178396712293206948861585625280429979464345933065008364321,2525669720921750189614031715109,195416048085223151865638110545669413146361601865904176036631524791804663872320,3733767407458171298338079652673,203565078921615601787712429557238710735458193771513540874317020687914299472717,85080246801009736745679428752467901263,1377625204962054981138424988636404317829974,42186488679079084113773952592812192410001062507251257332906856,30830530399283615123716574652316521,9858089164411542059226198778671796567923637103,8609116764865172951459555762766826943852723063,40981554865097841283529729633281247967928128243389673300310907,3981527350535797628,146892432085930503468685570847589284743,3733781910583041524623104555914,696981374021653704218590987582987352161170,195419471391898801225397344009325578076145911718784465716725016272770368191400,896403263792242295716260869748078694392760895087332674754296801633581507245023953584671898556,268414002115584923433712573,14929646220676482331038489059048383,43392550538484449669894770918569853764650957164980901707398097,94768249810,696962762638974782829834699979537490394068,646576369171312822109840169735878347206398270505991125,2979429571462748640404384489830641260505847795691748347304076469353445,5709649634588562268607797672161985380414733290,3410795304575056282897055593897547666496423339347167465615398808861692,696978715159726711206197833541185382136829,8296721199203765301438211163163389059698539519]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 41092743939303838168691910192575638517788110373645791662653349086101723345088525942149831166317972710283286781993762560841556946287863428217509950797055049019839489915615035152390341711256515680302320477306677410897510237499111580658724157685627580575488807216646669448134124256679553963109120918809554862941276826996726124813611473561117295529336970818988335695445295330527758408551484660559823954036339155689440184862595569179523760922773248599488288111471928647163067901246030873109843969991329892832704503434127840511897627372343141217903979892638275431977546656833472110142015960460767020118903625893495414460274762432742897341288654801108768346207834055965106816735177267292892585377404843951581002401023465961732795407478723119306880717094563140779468299391716985209257260516416163269975119044231296562898218644493105613102035138866416595485950797349247921589724181154023503470973961599252058091716239773439736349191451208817950542713478157731411988248098086218960387398288407044395432009528971976673558448322261856802205023661812019840422375637698275568107919980128354021384315126560451571262885083337291077797732972511108238084510260711090123429066673692428297722418854057512120267573462966196006768364739332778799427625573703570607612794757855918923078057987079399605210302968449427642547322565423633875755725427557938083250937762411771261389765159240227350640062328621197121235191767695575659295674516020112498995789881722331372667148732192442408972361226895402017041649187575897707344473560939636767929089958240610417154915931367144796497552739774422288992411860875524100932684808832162472220717767861717332126367013201670943929159631518049188749070530835416965558468971994255048448702555325907954340990287405632000514095026522952914560551189617752553801232378768103634298222292149405679893856862872493918476452094418742683948053956473801417625752423393819920383290854432320382308795613417043517829278383221424315255469248279675065072487665156032602406040787050892836547875961567211419120753456908574367026186980209977274519253220157458274561750491207845371487620711068815446795188492979966229037207114514707780179670042551370519401293878316499805590482378229449883924991580864961144262069645874041842522224196726601869024267277417705888232153570659259874386920127516602883391487538709673967677033069365300951071407521059426517812552492763418408543976186918876032646608867048006044744551780531006522623997682565741287525961695923263253499228782162432889769907315239682477843895267064909138176305632890665931635655869477288009815767761380405578137086768210046286522391136679589262017233678005506616532905626232604140329171994576410936870535464138159432428551294202751841073832501543947349752653096357229690215605230165093391255791995635032168214710625909369080513813462760318192909259677346875455723949803083599980568986492390733490804767391279676036671451726617598)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3343388846446521865767332736778150408026445575008742929042675933035920,102823148945,168167706273830821572112055185643945367,80757600544266084901756893431337685036722810928543,2911930969498672356690131197234882876217952300096155754553217252507127,50021243569749765622178419335046225343554162525784082828246525,90988111940244867566954404509236828945992952987135]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 12106761365798572173409192407187961733550830959695686664382297960050055509989174971326809155819704963607925787757130790491944504665108276342958361732891222498319176435779980014993164635816279411827745530856932941641256231755375108281391041950096923609105676813551034743440770543934219071249864241634385973569185758996320623145659911457436427795338496386321955296614445297903863571070908271816848543513473729152518770211059649829836929283648983202449010842307687994222089524201917630486598151865419636816387100318708182846653613948582284052817885504139042011511912843435700101895532180372078693743728800163571328317228902173094643574053458102843966616523205509289474744148647928900651038503513145969102574649861884618905656886054142315555386807053876498827232940904056087021850098004258701828226719311630413698377559442815448936357271515800908532482796500499961432388613680135267506872740493357468174193409143644508150992486681035110332996164609890317726237238401537540505768793258021170896950687774811013737762742772527533921758632830483490546898283620279395953675929028560685146587020713555014931131685181227237658202882460487645808085190739568329559914114312854701000224252890301053564401551720825944673931584428810672287922416989221943295872664268828002593532467827521864393000844048794760915787823242908966063841060706486847080209610530049357197042582108005954072792303304636570946756961397855757173919786844756312123228458634485113047717499874552174675305194063865864228799665127806300089691035089785856114355987743443342669110459855460791707662001962177811336279469175025861494729806333890981190626247638355425683016136259053934421220935074294372619492467135768259177069267698304985695699284090982841481971215348029872529221464988326573592204610549326385162223427867162935526601252967055711756105948976957456021135547481785538362235242173502267174017255463038163569722365045079556167823743609541324808695947793157878440083879147722631253525704295079562601019611185192065827218153942498604186918901367841254307509984992327490831610473344968489300522887705849064825026791563841278355432202662921268160302622163990966828211110444640278802531834354464485652582300663861769573457290121047715697666445153225544753902076661187801504083211420989977516533076840084461692044810756466978921401759114237215677825978141577131905702993234446939188112675605521418891519637651863683814717636427804933838803585647640704691743580679665506763445244193643188199150707011738440176264846519696820145380406003541648189666082472634130264621203574813266836944488256005918570010104350003239764168025906744118229201508657727601244248150791815394310869587819161429299529193414211183312770109463095278702320100967271361263472774305881892251659053260064524224955681)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [85080734143377154207030551772196126249,355459719842531228622865987716204495439666613711941385828262133406,277818063068330149456789276096889241249,305894244658814945802501795,3733767402735228284338795331237,4238846938763663436497638014630,5174273838200919420804549104320636114019172007,276875892503018377040215721,2069121502376488532259658396730630276267690,189425375231147869802389764286326652592,696978714916545807370400921198742957768371,3774578495705817684469394217719537328975865025459712464780636079701685,3723878398533908695342758248118,308313424697861878548545207,2535607095586705494855033208505,309521317409670403855236794,2069142770024421090913625362110526580735675,275160580959274943605189786606227832509,27585275527173273435013798521618110,3367456857047807555323187478212,85080734133502650473727616095751126727,27666474501114692461457323891506895,3369037809536089808,9817686608908242480069699531587285,295011108088938316237160151,309518217924320462598323929,3109892780192054758674024447706,170161711527160271948743985524848082653,3909592909584809694,3733781910583041524623104556767,85080409446555291025315261403993489120,24989127030200700483504968248901346,32470161148255189778148,37783490024808610938598,4053593749522497255,4053593714894323432,30830500685096632955806379701878506,295011108088938300935814896,25475914766627096899847910121717489,208709485307637860243042913880676155126,696981374021683408729886701797839614033659,30992789678531565876357098164436732,24339961226686310250395827815464701,308309292032646041163251454,680645826567217257420647813165535294668548,3367337155829698741366789127941,37635573774458804387593,763347065094796080839472851092812182017288872358067990,162184477164676966329528653120705019672,51227354403185312182196019815560439370377219538961461190606642,281708053610262798514536257,1393966072005891313583303992896390014189380,251480184870609704674934597,20771713134087215055784415351226184,227318677565578017557153854616320655179,302259497341747723753045836,2476109802223597352983478255437,763347065630030307128725856108428278101422917235916685,763347066076110545310622924769632922364206088564031441,28558751937016744052366892516523986,1393966072005891313579614427823081800908760,301058541002001273374523354,3179184777706134175467579654107,35274444571820121538524,37340191303813672124384,82955780065,23041728506161468258095874416721890,1043089252669620196915530456849903212066059329074877621483379655575775900327931650137922519039]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1017581828619878464137596381845153871989355766631238985183191928589278105216280023209727373108412273793231799250615601817247431567571556720577349545049237860975614631079862301230230637864930362331763885943841573382841436597595071922991144512677286871417463051655747533783083626941156259882731818664246882996765876803699429436670259225780982663309999334623092382170438022222654995605939932356309206454284140693872313650941685941073446933097107567697032419261613335228815642984075050415061795874831262004858580127947509324933261261261656589588877277601361899869706576625823662134648679924527654769467580098262923823687352210490722939983507265372685013560761585016918830608767873973137440178465876927079748800126875608715881362398795791193007695538283129514498143122235463735207585504501759306407017940157746003286071395856886075976783623835614874288863558398885985406785338262944107438041255860921141995065391445012487821861190619059332262658787101178814733249697968721258238356897125756253162309269468697802652621592750413819158404424460239520685437494514574593050650352496179912261933738794406141189166522468586389962688578449542227344705204030064873171634726307601272361751467255635757205151081402116666505481523826282745613228349743011300025678979151775144942864269212254783692883039158031790294818155544235850280395010742324221911901133810778546669124363082249125462656924579587006487297041289154406358154410570578108870705914732538362176694580618818523053550003764427785728350127295115058619288213920788816405261999455126383132694724151174515516861333397841190954093395371684462036452166946429446245353372841373048123157086550511181360109129491040435820195663117894104491938983399616580490024960734861882618624689551752336930711181367801968166364970354344405258977718151624384505778735646420316099311758947990461265595536750035529046970150430567686161707674533544371166087622084910630512623092504363900093830304855589007753857142688768380648896531205365054726063674066360368223965553920176584365753759145814169134377817594383546458831374143570154078810651644892202086324566036736000547902260395322198263191989279166768140587142880448173899862973841792311437129445598418584000542805762363398555736822615520262151008801640133026128413638189396788295837957733563560990909797424994657493421177880426308726016218179869291700934042288654220750777853023684287612187502630665596554181595346532596805359693238319108767909046863975041624728078524291156511831874178760292210076725012445816718831452071572858746781375378585000963295275132259157930851531930895501370612693649837315109077897574823778017062733817312094906722947260489203460737847126292950646418945756597980996298762759512582887049634167453624370305691704029451409399591501209328776470483879509217107705107889114786800011399457060622001665143293337653755889333061434711649328024547285053802013370773520814436969887702745020909197063081767461965425175171450468749062917961615460308157481406085684160601694362154235728258480553912841)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3723869934872273547238477414444,696975387951878086046353748768245974450258,51227354412163313617627381498393264853281122617676194371748051,102822363381,696982703330798934589699265315005591994615,128159419940173977735020792,3367308141019678125708655870201,114096783617,582745994707267,4159633284097212339188403290436,50825227534324406086367703981138248767085308603027337232400743,472846642594154,225993748123297664182642430146966602093,4486062439458423150,4209277832177764939280869245296,11419337388782780924555013006094598384135029120,1524614557614944906539621125509312399688076,696978715322035523773821349377396588560786,115706872211,3387157494051966750919270121876,3152895787706761622,13738620298054461313885115237059477290586096027,50825227534339388217673808094343253331223389502792028064727477,691534195341860557127450378257168260022712,302259497341747719458079161,1043086765506877229367116427850268195477253436394162369296832707770251494029971236239727804918,921938256519590891528803029524159687668772020293353979,25070316153811589630754189825032703]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3904305081259169854742776879465051601080528346225619829524519622234300322162251408223619434573208827725741854637952310214729234848065909302400216521102480216668271147480833466554019838671189471504720507525282125697073921055003279073052391187573467143891781156565922781570158105686616140841542829981372963964240848302904198630655784965993131570591706464074906357548964309777229514886667217383741816334120811715964932752003828907948093517770809357042265984573245319692495921165025509241852781242022110172241700821203549596963402758106742432500188210306982189184785931982458794611405310866438093238779267961588397794115156521418207487457574267049511613575416727551877334524220037872688208136126801706433100245412753523775514000221261478987004359914419912616227076425787977076165215775593832955336769732587285676668351628795988202999874015955921536790531042849360264620734210472919504384692239790038557963744283575301455969655915771926836710556118318150152494099372880329675604237038664056818047298115746802097048547672157566932466107200643965750892822468902046332794194966284644264139315668703056452861477399280347232373928264599748599265510247196547745194516367282939229649366787817819400682938664436943487726283284793885023338691819445537935195739025344254684260525020867122749615747338972655022445073044080724659921229417837126454483085144031702681617813054866266294687316749195021600127530515508045840643462841322425654345443488784107275197373419969304691885799550365731725203096600031455426852774023282862549767951579866393915563845853860049076041992647927470931172494000542679517098057895572340786207809886477819115609464521808610360199600976269464458057168325952344800546141430745656909787556189925904238106570138015386527986565383720916818138928856958907303685473444977811933270212949047709799271441894783525961414932102082789446944501996206381667439607726652328449650634210341639800424438984379124158278066223340132597030551998869489601735128308221295342545174433486350144626893761921464757663854631695092357156076524920436922585887933600574569672078779748844686612074075880686987849473133617354103636054994869666386777094302818608305201588931125648251111332400459925078620412526539877971017960837379414695971523294648672309250507814588476259237968779647814266298660281052486524570106896953474235353918884949383813544114124387432808148615267647136134848275630203780702441239804896867416270015870236736096371202819902936289618169604044126415800885209582415786942695795354829880435439287506772057956610281351612215482933432180906210500039364118481637693021429485117905673500862535061060308148977804735455034424170784744871498156968784732482893647558141165521692070044763286611590959150414277368735397982096670463180520526440929463422025341719620421841671103323615466321281984985369678574019368337728076587664655450614889101225155681916140571448575822979406817643697960352487980)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [58441194949686898082343,512428528091691,4817510920336914944484290252481657758326080046,46773717415497865997893809079955547247503487943224,163513948826715592325604758328233837117,1889955794154136005098758281581500826903559992879408595807797328943391950017806942,2535609513438380744113234330208,35274372424054317793889,35274372443847674577506,416360263961068797215707141923913830798367792763336741422327284435,33588581533914097254983533853295317,28558900526089675608296530587435734,28884132119914170228036966392971992,696973397598874832533676277728827463975642,5709606073129982796475721409966271971029730011,85080409446566175637804836508893463260,4594223630059455198,4269832506096927455,3496097423040248503044232200929,3451289536271081566087060105192744551837918702124431898417284709237474,27747218134252147852004,3387150244924393752633693913830,265991427100954327112663784,3723878398533908723930865877737,2228558057861086761056303727338,355451684857963035136305031528226970751214253377028376911396651755,3723995678507222218809292899057,2079954478262363281442927657714,3723877190198438995841274102515,261155133526670056931214077,2535609513438380717723344651028,25475914766627096899854507191485206,733405280515422033159703674336358122374658471311786927,3050428136091370625695795004354,811318243473650799548487119374744941151182,85080409446555289696609179166680171473,2864621454982071250,237277583079410889398664550437978129369,2535609509748563508813944898527,1388501613280131897312077593726989168690147,85080734133502651802055275002784924645,4139817788514937198574881752038,89527011781622535554489695876355850764855205184511]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 239206971164428293330630045460909252753538582986172259273894204670003743021780288408632410427924424985233721783304854823938953633952198613276384040925908963986900833383172743886069402745628148504375719356143934976643998326823780520463044457202104544037971001044063385161944383473988933682625987439654267103454690808078926312019289948336547584697124374085215298572643798735329203188612240868287850953299938553218085300685634580457548295577363012380409667075611453021650413575732061377382765748182045967656479625692473273003299569586318601536186538115631935166707397399787101081536196380233190854901101131636136367123514068230236951625352883524737647217756038020313168248982446810049517572980794548953936078052340958270175940539703394011781987010535015440301319483751712370594428880783529432794916752433443718823893663833086677432692218107847296137748688932164979379128543413237814843181906880697829086821442865673929155443355814735664825938572481149331343704290471626940699360186616881265450415506522900900623402895834693947612283321509715378256970193089916028580762742521486532494850370771617071630925715859427684056903411203276903321373895583463371979467949451107309751752318821414935185072077407652214771915701463992135978748517376501019592237460454802269208242388799593326758146507628654167084290682489516995306794645910711435046790673857674969282327569079595733350300153706161165224133439278462528905106176432734051207302603400891861152930697262753851517907862938643264670163458411314623784000485644839393272374624366023154559228256482362107617501573075428360433927346475299854929371777874472457592053243365692554867500686362848588115575163512820554049069025537352870053782403935468474286115743373568034819199662093178033344065741391819463562679195910951921623107130594701428213110073521922914013216348107481817528362646710164470035155987222391144619284254729264245125710037957206872293514429098388884323663900579420218596756732920352988496691157350760101849989796365430239755348946628765448973286910947287678093400607026972647623475437512077587251668026923017987313186560006373782311527398138646418464637421228556995310052092776561751053147499110059440803495592342741496372152319239204168099976535930041587754266773977009927099482535065824692919469607952101618459030910792620370830688733959373310699834665204235215468072977616046768091907905229321194482916663372275553804440159689348519503059490848784815336914697653453954294451904273352215687966288016519026690277258903011060773843867347086198239619421702229917318815321284566572448695878155876804995816391033814288978411653004608023271777552757744408789268416855310714903485436020781283695218040999517926949824405405703228484298157797879164114795892688918833963226446895422182473640332629497317926809395828249668045373375262017263080971529117961952853568383621567523310454492802054819170154127579419492134754691385090211997929324362188602750785728354224826010503149)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1334056433761336782029968529418919460488195,3109892780929924521622406611972,85080409327713050205361769213288137735,2535609513438380735317409580074,631625222361430574600788342190643834668077,265995560126508718927529266,20690563683795981453724519863502181,24340010744287881665606823780435307,6253339157256301362550410659886107631595160597108888061436,2535607095586705459666366154238,99063875071]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 8713773587438167696456509377797106419197519677614322337888821912982972337033532893282592965382955310011776900994889560635054034072385323858356304051820551551715844985097359883784621162343849641122180960667644561072598899861608721388439992977532971372730643323747225493023012288070635880422892142661499100712815637675156523495344288642003971212628088084670162842526263884989251219337581408719855153339256522049733527506690689281438660339652838632422823631386759029995085638519938752120184840262630356411649947606246000621751684467155911044564563046679279184000593332056238682772966442827786220178657228927548601935380398588516728427086715194246831510584562082849934261564326252597957097568417065887627713726126372279020366165128966010605854156089918031147731001800398962003132262540570493912625242514329286910441283754169062954579695236954243244852547922235474786720838848309055200120531639416657104529465111700158761935548204563387589553514098148682534819501840469148846924337146418235664050697035225266495280810324837527714867050254328754478611029798329428652779331849713289658026640550266144659676759119689411459117322719153268613968740562468874968819070053400724028269268501722170756932434305761608438936037693817805839640817599918574237693690054129966677636764992777872100655364494891037444326359066897300312104968339494779247239203777851402398362412005154493307545925966572641884964608347382626926466165966258044117597294383844334632190905169219258766975823494251460339261182181450227036569859316307263958371238245513827215604395969094209673826621573604811932449206739074791454521693494320409990138483354404594280682552051853454952942695475881812219150998869314684726010007359922230253028586947124392931669726617626688401211407195561424393412229551469319514527270052381760327655448217863844612703523945913698161695924859590256953824593070329419351754398182619040009466637513476912757410164491174177702706682769957502578859762955434312889400935187888576208377978379417392363984964567387049699269592026918212521262691480493425718877782347961064104634036331195174551797946982551754597434861071383411314951325660551624447203886874609599883799499840641849549795876178154073532318427155494161532796964311639670148013396415695853807763901613209441121371926322435195109430780549763503096401750527624997878185046616419815756059882578523342305253308828099172547141710002008036012418086474527134898631896664531343014321102728481683574710969293894233634562043466114218844791121803733345753764645366018158490184296724811899185890587374118244841987313115819321256244897331144410379734792350521572022094925875737728740698255093786108015860530586002912638541746138514801959331693212895963247280930261095424933561591467172214527675664059705613207317845713151786420337037626758246067743394856693573724451738679947445149693)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3377255186353266526451082479104,19473341764272217500552294321604097,278086736225526344729150978,2535609513881156660471224092166,6253339157256301613006211002368222141101673767066321438352,631625224633337783838457141342288332080788,3723878398533872664346716030803,3179141250915274771736566318941,6253339157256301770897229253683669188107491615406771554287,37635916076618324101107,419654487050187777823921119965240369852508309255865104693813725182,309522645683349901532940287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 6856582680408297210380083318463433552765724300469826718845807827886460531633008127542522552301408419942915886578091941713561308690907241158720769416214325151214719321094951374853887862858388459751395684986681512310487487831008113776910013276992935927692807179238738531371856336827419873279440481715658934977528168916602807065893559918369241652897042685350251556830355215524019271159916502770761494362440140019183129903392061867936882691048278790215312711256615927777552329482356064014031244551442198386455422176460236122428179197306876298750120916549401883757956643759735188353484247005888404452521180599156637204140620842124540517192291392631517212890833196518461436240517218338095402394232010670588838342735487286143461048501014431883201529496847683823185525667643945428682169151729737013994929418530503315582906587928683472989631112815677338393983396922767972129174213720522606875283044322234275384289200299090754599514610216341277039622151219526066179799310739993089632969128080251408110013356301144768955435591033559569143937358241791613593024580128270170165269264342553207776225474253802356760193618247716552658366021320974414903732991125387934230018294100461769996927877522003067930267621648964995113356314026887410527691707253570718667640355472929456950454160757749555770743526994021387843193692830476816107737788976540545819543341216023959662474644990381042588792932564031882730453491735503387090740926877990543534832482213763831640068783310049501726811249223256266148028621044993266349733890277477696221388191594446897520093928584224822979590132235379489632379296600929808773532984048583303558077577015380900003733481625371596478116380099297424612912162567026855327764489623284521232094085149980335686476638083220439732936142553000495496481202713310060846317280030666166240971140808904443911554322719235254142544740750910116574162613381286322202893202375037420726712867910910137376567361627626524204153498407754026230347866274364663606266858332672650469521075112257236225319519978694903506674147153124662131430924810493215647124141597650745503363953507125579473924321668205559906547383397380634833041353586244321349238215263680170895972818046368111619880031442214373883170509005138465802194175074985935507186949709680682961639888598223139738068196612669114595801125443767934078567565777794544397712162654727425540161175660893069218676436353577062838805822000002048919836437009982320664301985132587412102944946984898146898161997717194335953748993060816070897846281910024616297566425515298179830480116539445236776885496643648150897381384117481370754789226028238544438018958293753404216955247580835661699984797707369040770212410091542818630377013238878579772329517896950591464458374739124098413731862345158385371027781442259431527063887200783707811948651547849132713754496885)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [143573987109859426783292477270082635957,763347065094763349920704426255628372997445128164886749,3260969004756781278,37635663806857926166752,37635807867068273150177,2228553225847157128276899809506,28272990831202523395643008119694970382773799108558679179817379950242449656,261158970827684766871898363,25475914766627096899847910121720060,2228553225847193157073919133950,1897368296564417099015828293477636812477529993852343745953390384815876687605942675,261154690570570116933536149,33751167666805282563036248387111319,252570844993723508733944868938359687578,1388501613280131897320932553352704697354657,3367452008653097039534465272226,30830500683886525625755345003923877,8430667247133718657670989537337495504469117358,11374605215990840502853080362509074617657346483,3437763481979703273850363842067798184990347852193044671380586781624761,83086567334034467470276515978724133308,1529994602086104729265390968916284338391491,49017127980445708872144522659086146641468634939442038584199624,28272990831202523395442440765804339423775953169388788124625919325174647286,231612340889211072461263189450945624021868589427656324558117782231390896933373,85080409585211832374846864468619250175]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 15784918489813875607629754338192802776425718712631521918676282683892987799719340127606009943744484035013249421565882077379353210895502566603448677564621475863195207851801395304018587626322872728950662302024374975479652815225253126336904777654546886167212387832364466860563645247611968588787839064275987752588934126739011467001911239834714884444957749724258778810994056181659128422539671603753553675342726457287177526009024984152533141582811494806394055722467783608192733202056548823665208395336280223180359461089172962304216805906906503942126990529728563869625095475524118773138651895826299555389213157431395099538947236631500569050448716982883739209492054829497522222477363116607685952458766627757819122778030192308527521263414312707498800479759113382484806836692652488394725196069036783713290228292825425246329602675638358416348902429776921579547881691775681401000069712950148397379108772199604923860769753215842325191977529034757619091768961824441718880443379996050381961529620045913231823043076245574001726068440189495757244836487487165989932577717142154609473407984971885492904423425533634909066247037954751192135128551759591583440868321727509331689731282819610126341844208487576503090656179075486542870810873539687034150459197110880933205485986097215707632592352120354386439508162470088054327079797242625635359689560204181679942477005791926720917814922484303904529474119095638930906769743111252507682193033814851765438584598045169202665688480963905386431108736488079592652832048414824918227862354394937797292528598905650013834548061374234546766479774554018232918238583155069680245871027940308659572817358135263481121962639882568133225158058714332079773685448418229039542972722627433681723705387598458067507234319135262421880852796469988052717046490647792231413986114969708161500984930430635646097648781830343939537021053123676340215875923865938033760540408406423006311400090883314528014288335218405783354630678848640164052470096462655952328812451911847188375653008017327456026327384802997525072985304659688167619322948190413036959582074096301979158980299244621268414528475886801748677681324506572646362834823821417282146396274485731404456363062054989404598931981300247871501340461024348761742970477543230550187385471677216632406965493688480731864623447398133670928638647685168110298551632985957054086922268456854680463454333835826809630086461173862231499242537337658575016380736175652370981711651984275613931494511605396256887301795931632755070718028210462115903712771003740950945666771846121962326217766807182497436620578136820398963723901211480359014971492518336461264659773041781004131052908013833770759398226280280370090078738549311693496445669683328432463207462064580101496291774729432344633178924535691210894371724845406028204504605002920555465703336648329960474942905259735124474318067228813360918435315248082965406163670636)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3733781910583041524623104559657,231612340889211071657769647369776420041994304453462997511570239936136435092017,275160580959274943604685319674408880739,3451292826074526781696164640878274886259155077816638344677635362540341,146889511369394916912506330647872031542,20771713103860527412232169717484347,2525686645587860659281306340158,2525686645587860679074663123775,28162158444377728508280300004714726425825173000406862417623901542396873549,1393966071437825365387176421834016080841560,3773395991840173693419877059417,308311358410295443220351834,27585225991437814761618774327348060,170161873994446093104884662605880511329,763336834404896072012032015329513612835120644589243243,696981374102783336584288512231770889931629,6253333170945594855172059320215514097218384211599457405823,5709671415985387214280922161650049456648637312,3333000207026244482,3451292826074526793677553681070814702416951042481712197850927922039713,28272990831202523493806522312959979371279769796458643578290085938562747334,4100212171066924124447533026247,1388501613280102180710785345195542934506441,15543241090885557310397063443737578696409491631179828141231050114305250964001295584233,20771713134085296324112199046679533,673518785632654044217973767595688514557817630984457205,5068891273818226343617786683897678630832765604862469965361483553852414,4159633284097176301593143823359]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2971290771992344833659846016614623594083955186104070669141882497953479604875970143293655906936463997474536618149985255711598239420903825340892723587746417759725561666785068840139158101470473785000256427921705870762026501643311078520529178873967656701836183685288309337859086032676327335339346647458710847137134407570530182361505081540833739987337371603777862124678874509066153038624462443492526337397671188319443110018955663108169728840151736689791923612124514694213804271293174789308029005280294251187779740791448181343631692977263901098959216247340639006841334903795366347209522803863318100307764954744427974966905506696780846521572334316661795085392672953965741031981849940969919982658146511948248221857916296633665712553876930920376563393171139304436945748207898150459558110833348372345770646775020853630243851812845978759651730947642333902042416275195253474819153116093401356361855662010291060484614302858145566591803115822127741796530708358964071692956885051349878987053960069525682737752846304115659282792113464996089088073491911158602809627614982208349522752558085865400773816380150106154912066709963925967742497865920837147862313247505194015361342391005743776846277568304496775878245005356119613010934656693683348940605860304224761398435923920889524508115617202329776218228846224076190018790791687919219093650673867185803265262496466861906959513921852653354312812132246451349372241623454668402153018634085925950523106491971519758655005679928109422584488410411035007165436238271809420313588828768612516745754655547145023037408316622814889568304715224652635110433678951744868486552156548114990564530200060440071457884293529410120316779536667682059206199692541956603221549336712645835970160804630810050665983772990144056942768391302178936501431319404119817748808037462794634428438980957139847968426211154712439173052609779992478507795259899381821228743666206483012639705312563604851198346473592904211633021183672422145280261913312345836002314606358289960549362551600004575171268895980384392512867030204408579896973909907389262168899433472467840677148343547784616276207814330472828133711210708069072970147402202895614000057627844484739640471222131132151158850672943242704174805969624729732173923050810063335970471093465930793540293597633966538237392958584615563051559376118704823245291038585689890121700658555450794615893075207464880611813850777713402229204718179665762433854735565551959116271774261492113440903254291975765606064522067839191156071966201808591945666075028880482037199042616787801238827215950389100209554481552048230424756891798187478136164332739387723507148951451947553537097454306295189735389716503649546195423954997755688832278100688573436241820689022137862997915242779002952846999930433032817729504588074729596737555869927469348129181948281043288973158132145283330854148124593491105924513866421086205903025211588)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [20771713134087657903736380098137134,309522645683371894986722398,3763492480381300654498920680543,231612340889211071657205389687893690348810514976150460361808091145651169414467,11419370059213399892184681947863272733923822926,295011108016880720856894808,295010370147117771401088474,231612340889211071657205590233687576881824400947520050000432490060626975411696,44796536908772758354309561788806495828771875248076006913527295]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 85454181101443527215895662116246471901313103647421174924053998638039300124051472207341134702932450515439180373867432591934177678378516480861551613981091270758134602163663183262134143537149111531302892209240532499028005514076868866193188335169980616640664851479636127258033093624846803808934308983681182013328314503826805296955083947233131914386206605279811759717985080710086123019028217703456033047850353718771319215986481899171967664230353353720303534657821315403158381929178409280182758166563318623400217115297644080662954268880567064851420315664062764210966052477598653575477865380177297628879938551549031448029898139377965075560829414235192022982772762817357089864665569608632642148902398657449746604349206718102456491678803966835891655817314437462563220363601980195916962338792992029420726302707613214544145996816442821535056417347496296078060521940143373710670173607275030238922670330623626841708086636868074245911494784960235224164509684092541747402964607815742033830495622201736810924651191398256260812647993491653233505153635364928863117741319256664976735285033411749217316282300521749182031256080592119918292741741141684666344083904719946649810018127176374026257016440681860608377308429064207058746555651171273836579055227993791012398942050144956442974898123481702827172266058324276436977525887360176181466152931240677335150648660584629481103277604177897534024618041419833626042839700209256057319328057046078747245127582066192965615418735824022180756262984301985058108754719574273028565389649276349486580481621001384398251347914282710209586426834058747568367079564814255491775023146933451880501465072751263967334835016101685333080512182537629617187257277804096369150241623533066728374315354105031933339706848877074067239039622830692045496615248617128751563976635010517883235202161483984842586237337934086082876809712891817387016048834075419217222408740076337042327503272341261774998426488681777576779814474609659462925703182211958688637374149248733933674011320642494061776388563203522191348016765338015960642931753026669923755267827660399722969314764972448095341760758982006523909369218844517947951025220401952963632993251845633371197392214459356578794559454112444417946052470335596351111418109170003256771532586663618112112970229381429295260733216850410620710875992953577607749064877472066666689688063254165725217621819146769431236192214496711681191685581855828515283719530520970977220225992341086202192135490705032448202743534151789759347181425053807018510408714154918374901887134706450599548669305419633763269753248943013727659809986208465684826311917436365807643442896882416818666555429151962329017986236859146249581919367702899083244938535113882727592930010158534714475770295558205603427563810602001660448639719618539050939146861241527814729505073446897269283071041493588824955372)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1361274370817997264504687130654354963320321,170161873717110042143558576968635272825,170161873717110042143486514976281906819,3405132584229162628,89161234958932730654191904971425666479394146504403,3333061792829820628,4090336455013078189851198181206,28272990799936128412741036229493839988816020133308374622977546608001306509,51227158216814392916647873122521724013553350594389473474531217,22717160465124173262914251029008275,28883300214535773545686455465168788,3367337157157936372267916513175,3451292822257828175358581210859620012564596910754944156121248353898479,45200527525687705569781853109470998168227925174788150875148279,681284087258504988789452342976810742254134279145027243914298413052,673538885071468252455168324742470654478876550013472766,30506853748820261082454145866944511]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 27036214081989775433497882284153440525869316734372980705449843894430446941789857135034051187930935643450486728506137207124595681472634225591589222856465950428429780744866555503225831024051825619581983843940528417361036849098023701541383773563056403544209839157832482400400818760996618163653688940751033279134817945529056096806384462075267813981852434324440639542443505314607416491649704999046328040320286873569739918825172795155357641963933665503058787815381453702896368009421553262627234386199325584751715704212006229183223185342838723699420146929578971902773251814788441967429888528662508128968560364048440943986064763703655021592097450096698145960811229587805085590851585607008052451299003171626472797626768375052187552150103712916132797784404834265796087227967857044641647043902007526000280593642459647924036781870118058155264969722245324500605539662920852000670579419702167928010914175278657835535931959434044332084601373366915345476475364344754446813572269146257319596280248564309069091310262709176174213980028243348560991040904692263489828515416813261706259488892733400069995622506647148209680251274136244918779165755826642400814853856583625474727716788421417791736150188999989951104277289647501000279090922480784746461115442881229262106813455969765702223359431678246076347290815080055855004584197953575376758289031420100138110179316946072175242298093651170310691387275231734143218681712309220544318769516753907443473321854187681320859111813975254513444128688175759425654794867782281268606373796811580368088398743664761766860309917922803182004774510548768135645080457253905089803890854802123444901194556274847549897819948465077865297503547658376756782325069319482137436711755131636129627333704011472491368851287698231198367674423653474294958585888058481301272714318248713066446842969439181157739075459872076462340548572481425207304901232657283832465362257754881135154436002887150160926040811620810756257078178114614130095418501996400982830404385730150933491502142942757860173369605091011666419383200235344145883911659937317300576582969823054206753476403610882899668998882651450840066853810684071080811514236816048390690665179326669166425874230952140504293718194028479478844414846908443111552817546090092892648671422353532800715266859668141931452967007163279255442747911977144544749964383849687092810543840158815125908051470328122082254087503796788659196143745430757496110936211461989633661257700613751815995346439373785545486279985066489214117384935573076551262196149347616398315993767963916700712658902105063491996579928738827362180997637853111996293466818896825669862814514931807485376591260249879602599819745465809494057809613884356088102546208452386353949101848392300826317705790780900656988990314133035197471498564304548082046990137866423909858213506136494052408680645930195754917167419681308023658)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [45200429436969505524800624278022574102258305568532529878683663,696981374021653712680776631060793294475299,252568654493521373645191966818897383464,16950243347468194056296515078833350812422000685,3621195402294612040,327668424527946,261151591571659518334750795,419648862546281641203279721107286339042424669750878539986241999017,3050424501049752422387882283179,265987294813891301225681068,85080734133488141592878647091749605550,2047343430893508856515712272018072604037298,4100208542518307598323219845307,10385792154261403776670171677905085,3723878398533872701730648805570,3437763481979654147188627350578793392010113558180131472871450128830749,1388480343036021127503721462058792428130596,253323357365080137438922435228641085400837649700863509800172689278310753390911,30506893262560675186602127021330752,30506893262560675186564740404760898,464029343240515,464016995144004,36011575443127452586311,295006827147071980487463241,3909313615108526412,3909335605877952847,3909313611885728082,295010368921859365391847765,3909388382436479320,3909388382434513243,3909388385120899422,3909335605878346081,4017421996933468516,2720464469087768935,543190959214953,3909313615106953579,3909335605876380014,3549128999011897712,3693384937729839473,30108635386924524425588,327677014593910,48599969959619527745202618936355396266441690403193,538792912638331,464029343175036,309521022117658833593454973,538793987559806,3332927621004284287,3333035391398334849,3909388381899215234,3909388382436086148,3909388378676416902,32469800785501563277703,295010370038993982719676808,295010370147111172987048329,261158675986180504375546250,309521317409705596817265035,253900693057180352771150220,3404994012745978255,3404994012746502546,551988125061524,309521021829217316309455255,309521021829358071515533720,393660598145433,2792522055609635227,2792522055609700766,3404848873453015456,3404848875600499107,3404994012746764709,26861179837974454260136,26861179837989486842283,340889142710700,2792563859868570029,2720464469087965615,2720363298985628082,297428516934245598341321139,2900529274313134518,2900384138241266105,2900529274313003452,2900659049165967805,4017487970315489728,2792522048093442499,3441091004450427332,4017551756753850821,2720464454055383496,3296967015181275594,2792359320372531661,3441027207811518926,4629977527157019088,4629977526082490835,4629977527156232662,4017487967631135192,543192569827801,543192570941914,551988661932508,222465965343991384744153565,261155133346521670568661470,261155133526670053709992415,295005647204097173703250400,27747218096864454398433,295005056800169633320161762,37783111678449780806115,309521317409705588227330532,20771604159083880686265386021048807,309517479982482315373728232,309521907705524752689811945,309521907705524744099877354,309517775202462693835428331,309517775202445088764482028,309517775130387494726554093,37783219778036588040686,309521907741557939702288879,20771663611648759644268030440985073,309521907741557948292223474,20771366387544971171058219896590836,3404994008987881975,3405062204747043320,4630186451814732281,3404994011135365627,3404994011135889917,304677201370982373081666047]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 26810887293990519040791417124719619105260740640014480056212479324269295624440716160626906002357412368921753298087117414757179006924522803217242347065284796909453632971504744006881797014330475260172976719759491856888909335522684867351574776152980384609078308869387787856840014221013750573015248085700593276268845364640417947604181716550419642437191841145021679698557294145632484709025566823922969854305136552186319573390830701250580152258527218644282449820116220948749453828775496349038598676221583363744821637891752783772612703471151457627582386268772227558076610843692564281875457080590769432653744916773126421780443343934988965208249984595094036786894449483874929841032047502914380734071125492090520872447375373556821822247023388222845319762603277361759775371650005278889411750338856471482905668222921650245563647643824286204682223282057181185753935196237333447206606963435324563674269371957289878237860617460379334845764556261180108704431633524912432281270228974928295155199222897989694260528279279305499730211603961223259538044757232052494323564619764979146516047847807953589729831561862854220934979665664495695399022777354294150567448170594778161710065517408900152002399391575796833016361889060111688216389079428509994991977902820100767967737993809170581611389797853057443556100920864453719320356940421713409981201956334018557562849402932650050601625893339973609331056162160125161982707026721115568816585469480767985418898605680435206434785492134883249562223919520559227484220594654216118557278371825173624262825303462311827747614935668535863969836336161415386913685455266954242834757808717345770912825053240488378895731010734980828637148818447266106561443360109983883411772161137345952400517920420150502157836773019114237059411166550837717941392140899861684205012177144193153962552078485462462909198575832631457876730778754103420114777439297537622266471392497614594095146713996724975132372004396489983322051411177855960515535231538541584853134493164112063635280872215365238225390473755664645243200255575112454793407723192030098349305317060383217786546387331142851513662463875499278258263196487296876256611865324980887929609482707088302317136144511195003584065189023755631877556672828347881912404811324799316111093785584134065021386844006793949875650832566459097225871809116820085780121623475554217584944599248112001128302206237740266273954200466256995881777195584702935819747336483766522853976805649678303677758022258488015347245940561472098186792191376992351238872623236156268053712200067866031521870409363712808225180252774575148352146206637771784499692207358854091313560236392829335592040596312936995136921065519000936048222025183200058686544029622523669804491252550258529805236390133934599188142844652328241148997776415546991888564980117573154778587844093400272758313776477788945809795696433656415300416757958369857706090207910338119652411739768544485613383358714101370434386689929210714149590590530206711888783484934692710529589057706015188936723023634685177470248677041978778558729064146732178965733544582185064016875047013061026163467451838259100013245935858660565049478762297920758167739661400232950435826758128591334462605941608460823554910083593874821093770731074339203073030961128060680623580361663668111585758240306883073434472925157563657356209896269)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [228505427822304283288064514,3404835679313482245,3404848875601023495,265987294922175630145376776,265991427100947726281363977,212794558642941571084341770,265991427100947728428847627,251482546378114711788474892,268409573888082164520538637,262354761052225871796818450,30108635455098540708372,267204780931709796950397463,267204780931648221076181530,30108635455098540315164,552017923559965,552013628592670,4522135253719863839,4522100060757840416,552017923625505,552017921397282,285334240503034159461454371,4269929250499744293,4233759698275684902,295012584026615990945010215,4630221644776755752,4269863279802077738,4269788524017242667,286549955228785302863794734,4630252435397300783,4269788517574791728,4269775323435258417,286549955228758911361667636,4269828109657068085,2540322667446686262,2540322671741653560,2468265085219918394,2900529273775870524,2139341748600321390945778553408,2900384138241004099,24794892297939217601093,24795396701117885108807,24795396632935279284810,223678138114639618760299085,214005550966207424289493584,223678138114762767283835475,223678138114762767284752982,280502669871779273676968535,251482546053851139497546328,251482546378114710714733145,280502669871783671723479642,2540322671742046811,3693261792425693788,3693261768534938206,3981522957050466911,3981536151190000224,2540126954376942179,30107626648766975103589,26861179736819384504936,27303361114260523242092,280502669691635288582148717,280501489100014571170845294,268413411711666180753937007,297427631382417280946885232,297428516934219210062254705,297428516826132819005362802,481642737193587,3981663689977647733,3981663682459226743,3981663689977254521,3981663679238001275,3981663689975419517,3945494130235167359,3945494157615583873,481642735620738,3945494137751360132,3945494157616566918,4017692487531319944,4017692479478256266,4017692487533154956,4017692476793901710,268409573888082166668022415,302259497161586142177219216,227304030166014491901710993,281713661005971689616757396,4143764709392568981,4215875087505740438,4143764709393027735,214005550966207424288576154,3134881389465752220,230931693140413786476237471,230931693140550127529611938,230931693140550127528694437,4215751927169667750,3711403721937441448,269622632606906276981494443,269622632606972250363515566,302267762383909433500455599,3711348761386603184,2576369085911159473,4017551754606367410,3152834207538500276,3441082206209921717,1709724839472539217797954163137189877011127,2416686261009979831313793176249,2416695927988831702742238646970,32173914026069122273981,267204780931709796948562624,228505427822304281140056773,228496573277049315358855882,30506893262559937046592414670410444,262354761052225875018044113,538793986380498,3981454772028723924,3981632903649841878,3981454775249949399,3981454775251784410,538793985331931,32174922995128408396510,538792911590112,538783247913697,4413934498418938594,327677015380708,327677014463206,327661982077672,3981632903651676906,3981393199377568492,3981632892912423662,3981646117386998511,3981659301863248624,4630186457182524145,4630186459330007794,3981632903652070132,3981632896133649142,4017696910007620343,4017696894975234808,4630186444297622265,3909309213839217404,32025871844267962454781,30506893262559937262784987995099903,3909335605341082370,3909388385120834309,3909388385120441096,3909388381897642763,464035518763788,233961733657485314798940380381366473486,4629973128035980047,3909335605339509521,3909335602118284051,3909388385118868246,3765464512067818264,3765460114021307162,3765460114019472156,32173914188804359443231,26861684241140236866338,4197792511221322531,4197832090420269860,4197814485347750693,4197862859295970087,4197726519854125865,4630212839019926314,4197788097068684075,543207871763244,543207871959853,4450033669553017646,4630243625345504047,194651372802360576362468148,194651372802360576362206009,310712679712929322119516990,310712679785004508343489347,3909531332636332868,4630177654647837509,3909531339078783814,3332995813542220615,249909873458461736281574923807824302921,3333017807532872522,3333035391397417804,3333066177723913038,3405128181887947599,3909531336394429264,4630190850398180177,265991427100934532141830994,265991426992848141084939091,285334240503047353600987988,285334240394947768404562773,3333017803774776150,2900529273776132951,2900379739120751450,2900384137167262557,194651372802360575288464226,4017564951967126371,3441104198589961060,3296966987800662886,2468265085220180839,2468130931916428138,3333066177722995564,3909456565845644141,3693384924576109423,393660597949296,402469310059377,3333057393710486386,402469307437939,302267467199971058545218420,37783183744840985629557,2972668238117622646,3080825021809447799,3044796200899728248,2337513710559445538330243388282,4215751927169209211,3333066159469384573,3333035373143806846,252695900208876776013222785,252695900208876782455673732,3044734620731462534,4017666091199189896,4017666091201024906,4017630921591051147,4017648513778930572,4017666099254088590,4017666088514835344,4017666099252253586,4017630924275405715,4017630922664792980,3585298547746296725,3188933377059738518,3188924613448323991,3441152570391614361,3441152570390696859,3729418120178455453,4161763684406023071,3441134978205569953,3441134959951041443,4233768524702372772,2139414284150363155545570825126,2079920626715704056644019049384,2079920626715704008259601814441,1916636463795692325614072309806430837298090,2139411874859382312565744096172,227302258882196275537269679,279293744088092273029698481,222468621639056402794042292,253896560878381844193498039,253896560878381844193563578,295012731402221048802202557,309521022027578026697708479,143569605772624238988365413941470876611,166828499292906827820227497280958911428,261150115507762287208289221,2139339328387931393361793930186,24352170440183073264588,170160981231656687144048347234068353999,17931472532025100451799034669978581,2060181287704068120257170527191,261158970233207414619788250,1328608592659095868902732495505557891371997,2139414284445529079530338079710,227305210361248067991786465,33945288105393228633059,2535596211121753634608466645990,1333981987906884943908055821129092934161384,646567599135572892450641540223903670406274523305759723,32470161141624292922349,295010370038774063212286960,261158969818808070590878705,1393942805972002060325963785051956774327289,2535603468218824695829374129146,5223307583713439289361948657997697918509699836731862897663]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 291629335874680299471254080636011326973957557651622789153149719426331284769328152372887644863455751285052774652943925783391721238381653228051828742185531205641207441649506082010223455448776036940503008037310639556899412740034979177712290083955279017337860356271044711999125348890924888822116293857181367064076708081097977706365445333238135919529091255415029722415189665281997215533875776824688554621216327231909263693819280630590452152273171066823067284024028042772811792442126304831245419775661710637244195940329780442845066144965658018503544734363071090046895961708052313014686014951496751929379527263019365507143711115659769261592581934577968317196235779355870508097826013062109136679745563106399033242703506168676101155490820596692826374593846499929000311953420964943325011165334334328532550166482925839990796548320536768014209053551407670325646756289090734945520686262843205757103571322399819721383587446826295420186282269391098152684776996862755012533040239078897651985950272838349904641210873793517823438431776455151228351036879212614237071860364944316803337868994349342178483795509371310792575179908152752106549627339165708344809407737491957791951335892865494158711512713188981277750409835506305118448476800064956058351961521256570008538915123872936406221550920344800530873463586834239021599510546856421985299903144005546649637266225609640408685971863575550665102156425902985168247223520110614764712584154272932221953250668960122018039401419295472689133386139444461682766775222010133194033815703128649848712753544694643175547995797708918729555773451946796730821534129863512186963517984886370844124358769488096887824986637631125622497985483724096517666607382148052041999743657889839829870872243838773047812704946114151649445335658454716968145312539811424984640153754671631109983105348199959146024546643018799666432263727826163093522769531967229270708554240891654344656383044312232230834814062260396480211442330025888658759784701025803623687254383088681441448711950802229901031445121244850766074039492364736427084626603065635454975010382775672643432635639712995481496596602117226053297286745453500731268401138692399994173048582783870739636732214572622608858835717797074327541769715692904099250969324652423102740062272155669038390856541666337182594058964038409762576286399068117179495018752862934126244556848207403042404691994553954022240834498856233701483710786976232844691793540730737022609957758885159869900040507546939592554290012010103604140111383131289110277712500750214816816684964076748543234349994439483445837708691000571470018013232545513688573295346727277916530840927313884179359391343146844891410117773732596708292854318410290275831182480687141927245417362480294775846223503888709215272558768465141897390278570199215968841077199568462602310494443152899434627025917068141578028216320278476379554387023513114799193169113247519349030631537971228595485652322697528853560280936452320244193445031652367524063292074060574241616729131561348168479267718248905305185541865460771361843736602481320321061270030706584345673671216512028539873252889591155954047690312383414085692559400357226455007708432660255578158209586526097256065802372738483313917728240784932729150091189059915189107656911996302870785103061140698154154612717313442197108048330796436548130651390272134828318555170715381335941908917460376056029573301290754675030984506958593309433367163293945410011877233567226344119528197735382558571252703986690104037540537810542224993659876291695610075374188960683977839786363224786376175765682367113939848565641567872406564909583527289309174108802986337405228090368683907091393117034783447987437422359619474958910730140136870818373806390378839042950170504802157144352367329275183175518081766921720736250399536679532992930839414955215165120561745494998663276065564846777151072759110349533639839491373107518924)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [295010368723722972020102148,288967954964510066754933765,2367204931050850553443844576262,35273904049691459277831,295010370146974803480040457,3723985993964836054261940638731,2139382852079269301783479735311,2079954477524385385892320924690,3451284598551642012118139863436328542070687716247578766281184628855828,20771663609228546569633141534512150,297429992673586770173776921,390028974789407903136817042906656954256159121530928780394128364570,261147459050506075830670364,34684058707055683261472,265991427100947724402316321,19960030464274294592935722260124711,2178953410826303723212551115819,309521021757291681923486764,2535603467923172352289665995822,163513948826649093879038051512514008113,309521907543375366842176562,309517479982480116350473267,11419310151569971976482688010827401681598796854,89161234942557969351495042643163097972023280555063,421292557091273013376859788656834015224109655533268063042413155386,646562848229324719778993205799875152308168511598449725,43390956527603070404484010062359225542452974142973830734304319,30830530399283615339979516988216385,43390417044266585187677922152285948529273931071618025169245252,355454296426631865858304982923953818829805802426158675230647014582,77099251887572134650174473174322915149732374992055,297428516934113639766054072,35274372424055123104954,696981374021534866810227271243581487502531,85080734133488141592428278340436251851,3723878399419406515654096606412,2297877871589615669211180848333,28558900509164714133691718383457487,1203323530166492663154808820255669158434003,3367337155829680722555200918741,28558900489821163078004112812987606,28558900489821163078004112812987607,309517479045548845933941977,3723878398829110705291095987418,401532843307442696184387073790116049043118577647980044163098432735,10304583310654611597380836070151392,3783299521305050677263940310241,83086648750906405624236197271744304355,253307674925646302794984233186953036332198724931079969654433066530157994857702,215211524946524076824810728,696981373615767788967665741560503438693713,1779567129726653531998720408679588046528987510835096443902344664012278,10275098298520452439479272915733880553536400570624268981759]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 11649460008943058530632282613764116571791105852397036732276487676359440436841422096569392036136964552568283084122618560711769688257561307006598344942803876113053443750753879762318759004409012955717517079474625850316106898789396446616356543694701877259631024273955467435718728109998826017559074750880454938606592362820878503331904224402748203611944125530933026345796783824242598789535439246460908722472372010683551989796701295317291600384481076072640595293217885715204926363990472809319007597051732554441465724181904418731990294396225130358125854460005060679394693830479226619579520323575086033852182288755289723388881784812649002498892987277425081423408366338254331127049408339226066083180453516127927519133933671200514906858876395190910903021618661087898343484681561591578910732894791140191787523267719992070363662489078542126382609781601629612538196254369794035358685660586993158053835101979478368335978534917825113224282283610165908563886431176457299893753364494214826671673951955861717952304133969337741960943812288597046441633817670150946216999370759608830030611819276177150411404120209138683394351404999439737536060091887312855295684156506823707841510244053216015063629325526273009742236189947733390880133544376313051435220030353576305583899600930035430619804429912980659835781689610948235925010970997281816460867018031061071622053364329950578994746378179034174314725236758943556955469878861837617212009828679643327647295480950395079284621961556446879647367297138992534464349129707105713117140649554905323277536431460486525662593903722473971869184065368819375881980064827269362904309861886631164170669450633172730850131517573344040539897723408843544052702618977089049491363099650049597072631838078740577296436006553232743224423171924855451398377597480574812601530134204381648901846212594492159216403075517501327254743568473488451015951259354995463038545967923848845936570391791508015852982357386956066002157046004132477907926270069145858255812686946574604109029915665822846568156814744458662956216889050339182013941143793018033156986661518750999753313353002338743773005238713118144020311474414731574964883632872889819062368666477299850599857956089342499886402423695847285729250150009646153450156164160340910002508767187737721633122611200457073346777709130524065544579364250533931169855330560250290533456870508333075568729002462393608029753378510523207919851874172624155139515825460878106210563692114406337090812776556958675696022922307237212902028733985738681025612762532659695553674328717866175104274326013902099875232145111331847054887106696318693624540043118239608676177839774841349933543615199871949283507790128037917279521497328666342560588104674082910979974991685803876009852002920669808711390877272782611406604346158070813269471621243552931519752885294621301886659957075061490067678648504095891693443636275246767143062327449042501583906962535659554516424776852627790652232489808274804512625481345997151235116883181137328659792273149)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1328609252161371889694249463030917960193627,178940502614072778361296477,186182250858887068709836385,1725642297467782775926056687975987878777189827060266606884097337415295,340153398596330346580203963268163525158304628585176272050979569702207626827419,14688641868267787522341304464093915337345765778084370222559185350431233754,15461637459108330666533997120668942188020289982967453516737388063496755011,215211524946524076824614725,62868275123024976572208969,139326493825346903694699580897845214325713620113273815900928356280226483165029,3763492480381300654490599151462,1215493095128696134069496248639639400115689622640974059380097562949429657858365303,1141362637417241835070996483480264017800232942877906501147534596292186638274418638,40980549473182821007151454875036834954490537386421672435341280,231512341373039957893178657775149130875403395692664701517192724181727640236233312863781616749773191782913114609440767]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1604663629856910961255040451824311033076089122798312767710656831732853507701852708286877060002147593077962213158224793827781154059336663277068557001616831259437184567443903077103555809991249553674219930416167730507362700306717696606266039922715382468078223119651582352833006275307595468728236486470176129758180486948427717827600166013726753921901343062716584957724597950740237694187582748697950641716740058717602308939936742668773395162022773424120618132893039925517650063509508920156474929453351783314040535355294352633655354981774372947691931020700209291563769306211767898424357354939874071166412517963718022527153994540835386151770608450371351131025398429383475869389478189609355910866034357785691949898882239400386741999295802663392058296614774179546622980911719502771351511183605747465646734271020331354057071572312549162531206960142992258908517411473953780683695486876947275724508410907554359112300508688207257747351390735241075805990953518398376630089098174306741277077311497959697954119805592572021931322467119581190591551230359825200839866943832750831445031063972992813755657991599745796186420543657087334851704372294960603526076853664668745633758093407655704843100771625056287724138504218742771195703715560957885218704406258560730493071328441232721582338093023426637106339223139782851199599958333084289028559150647126529073710039108771130997664813333613207707174854613498958426420800379734995277949336817803676267292463149703026238893910702167297870660289197440527888772469928826222086661014587052402317117116239240981994367039962953386757352451158514423648158448223081026264921238339223212888500444470495228319471873661537956098077541270289163919092151158056230069862871385467652118702503032321695590298097892251843385721020279589898382600818574784353398180685825703510068220818610940333761334573308368291425347276345648781107095365045100095511246793727851033173940580551501545609646846477833723370434421355037697486865871588625213849800426724424074637919103598290461939350423975350134851361716497248959636566074983588245914427179263277173365569264783915143263988800479612256777878802838802818820870215063350011192236494790946387528564668044148328118956010192289929182591473420061792542822096747699533339094677283266793529845053718949756837883562543757104287422566902694564113900325673384907813184253093054953703525121770958652041157293816084385999572450271432570515578416767679490649356663805868195788389413803293183137412424199675264372306351293461573136589791461464715728685297586938574634570978783694734955716327332785558986329340664178415426353240871516080508901656427821972519207133072405881382522720707234911291460957718153663309486091620229221300635837511461156781524648588476221103508117146211602058163352613133760613300393815644162510361804707282321650441039613837371286847116921949879452147618640290808770203005)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [295000774993570393043654694,205710770141733285300202835918166693108062745036534543171130382375,696978714916476474264982386881187235289244,15254204377536866687000707178322211,3179184777706098137872320190772,253430402304048260522696942212329857752562085139908359208240044429,93547078084425386124579238983620977641053162789276,85080896402660028639841881043818797480,66717422236024775691964542378563068492192220712804524904611001337102186817301788968758072695822113279]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1184678077563154534485773074845729549489632513733386486591308357008733647196838365962706013333498198639418118018280980805035684535729576287621726656981537697670979632601344290266316651932529308115098325367289073024327890113848387281976529377180573070356983917795051865879168453003141845876675510677754234504660861382706753048971506414713537458073786230250251900181080438197390611169413034574648845595546784472767811134183465724540331791425045924318976426270687856070706830916115236994356245762274493098772985406056557176447135159135895404049910722752931545515445992497735134127424742115897284760444181919132330759573297131065779299109584253013291470456032613282196512027508346382708009491164583894520432921692806793302449557973542653268766726027365343040976388786742867967115790341039155421365214449226472751998912658787653168063696547905469321484945049319416007091327525864167949629346794713416430324318635300856422977265364673445595439284273551990827744333961182522829390108278168844708393970213064141624220960301976022561009945024189715852156641304656107835376682550052863293724191384883496371011724796145656304971701557138271682306175158448811771132824832759415368474084731812135126347382037664333486366718301947894256586527749028939817498361812671568437154098421233503369531213839042264821708863326237313271772412667899580023308643672029913386481813237027697244712972118316334233328481603899897060239660653047149170008997445963744053197441916333364493832071612566756967371633785016656339142706832427507382709160003243950509809980601339986221370885160392760885129781152389501323195984176203628572127786669896889102702991658222035850638636993755855466113272896865047286412660144612689018055547085580526322295019600331146850005745311484054048948536209394579770276911609461936918014159361029769704561316542541541506834315797165024453986493233152351408822692869981460494303309785543754475232245622198884504006702930075645848104860438752691813338311301973645939559303333874910168100644407769738627542674571611413623226061547622319979068213542263239089820120609411500149553572794576174939580334693852591891271659120530243104189736831507612908875573198736358123951337387679409894834165748817406659350887761294506128090039142200502280706228247116088854022675001994026164647633685582557668828629480767853945014055204630089152279885503591417648179784514264511490136886636382971254636449420037096408037665866266331085044636680549450488985628074773455557056977812534768181478284961802935262973947606050293709586665534611552899130772739040149436588383790978965362571261057210585136176601810167761496711452289064959785529853449657426006924991047002545485990439353161093961096447762411108528405671231261074428215754747853794494377587134593913133313626699199046095910656118620909821246786368710959141034220392)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3525789856442185996880531577352,3733781910583041515824864057906,2436519902286258062873483041362,297427631382437072156187247,2079918205322091903617055218489,22700476582530030831688098497879985220761832337060252554255186,85080409446566175342656931329540643667,143571390723706983691033610798794300246,9857604578393968964932700748899857171341007705,46773226782778588182942700253644522363145855228762,363700301232320797436762449210940309011806025470803730886801775468,20365975771641299059039754670267254,170160980676984584779034500592588053370,822207279377142393703076369439114132216711,79292173507505839827206616954188084152587726379913,3179184777706134175465432177548,231608584721417297948198092596032951544872170183803410534093835066744487959498,93506482886399492741629138648580388146627142676593528423941144921680292440127088263322599,4513963676442432764743923752995338657472705517583727250302405614738918212624310993276762824328921148406782975]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 52246847285080065262268658966369314438668073453581731912846423493218563375503457084800982615024521228978442645189512362082634712302752652170661839171126022758700867922269661691335994688799994394264090585214682020964529081062663953309700476583513967231522944869526333808046701540782312395188040434097142648470693777019803213291614887657794267846966646418358213661473781729804932114254416493012730310942715809295810475807297362661247317318028513686453023673316901177341030157269974860591464442334362578036772825825928539329885934389839918437152754923995069881483132693623528576681171536875417245646107427623878688327348712175683557498721116035257672546171508923155103479482097113140278591707631819823072679397497812057539353165943187994020693901786505360375172508515194713785171699695330592073924335897328838806734817420748167355833289764224885201354352590743887294915603453818083185181460673614783661871197366630226371842100627080957559547040115813208585179979081577069485382316902164041337694627554582654984838034288101156418235078417586757146040266790041728369855108255146796964675515586618214112047748018928392022151571358648854488819037637712093748507656066637748852955741985556552125327058234059353360909690309312002685036251742082165929717028384529850811418219565955961727652136933219945313001597638351425581975962598429884174573683003509659036870540905946698680186667638994342667050434086866488259357905077797460099170684818623633794652513721131261991685965493058700480162411540996021001169939745650424557470241130750486735464068985032672721610735908070732525386202826259405690020634445551768472033252746495325466357916555676732563848000496978387420146125671492046349751249431853899810199095627907735249457981483025717652548581112443348266185111336687974698587341049198338724170137059146687396301252274559545152954141562600681779343322167199071635485110330340139861694216144686900702822007078023663709317967337638188874623086431627919121785811268631439079414288583564893401741094506557292329279403316143757411704769970095410516067371410693640812222869405371165214530242065840775272685886714277296944231882161409297984787979184696933522041424581617657366485586965231613286412940755770134118571107056807094757751988906987358885923639187801609773824231193912607097841423033815748221992622595868143443523762961839146769966082843951065529399574769270703768179410484960047317189260371482520195862860418628555197555937938501727538735347762607685648177944760039325984314377820946676939793685625620729631044539475620264874508008743101124474685813642998536830241875982954903767183314966122598423415855087128240486538598664577187501605499307443039847888173967405147888785558586336516157535949144772948501395679665548654111788809674987923815261296139627487337050582892466912843491805282693913699359213884630163943282175251648240764017690841560)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2535562346734827625166914182222,2416724941175538743136236756165,204065265584412079258047866732950724332421470699221727586583731537,263307447483628403036290680173173136287759607764852203814461726040,1465880602580131108274844884315,696981374021416007640461382470852866137439,1685195795448827531417561410324730756719480528193484983132494005624185,506845536587911304360067529740454167592300830678075542012798000512,338263462116209943065016081108709122154040749405592981,199128751912448461131582959185278672817473263102320987996537904628,207357681064190127820803655369795689031413923779427350586029661685,28558900489821163023960917284543990,686239881930893866063799702430856169214929890360808527261453606399]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 30733099874273082794529307778107944940169290561463228192223407252894932428855410300863009922115227040309327192086366286231083015493640491968056291044170414225063214448493272381892950419084221698578740919934886194759257335854574493292803558681839628443563723007401113358861718031128062468242654097590763073297156097572132289375858795834859439883005336571355761363897149155768070979856872423396355961973134353660924002907328604294076469174910369678113272059603613417381305530846875020912615870378605840158011548411338278926793036927978347155485922392245984405309106327989956977552021303485498881059673145488076439540330382714182717770514029602069164623225917076599692323988177381951359278497446130642204834593771260678361984739282110253391147650447997540765746340650981517722339513729563347339053906341867170282570893129100204193847699842085740429918008226210210772205404672058858525742354577804763425777021649282383696587564413863040992785297360063746287300325994151228742095501296103520661914754536229175454225736020933934008794830786969861308901773883849172401974893859387521208180793612215736531898302670457329317880870974157260563177230147404739492616131969894866849114404936396248121096393870115287283278805218333379790494186039347216506352608663783900150712884914982759056219243707774895923523444971703712514536721764013566456210417164460715136171329207765809593786988622890629199599113552583065488115910261066753570144534536127283498630676540570237295370198058085856354758388327564467008245351232053799234678102768210565327837753455440081180320694839207948223920387046220355088929800529120178813485418783887459601600303834418910338016087815185257370709434428758359798897571260705440929313277611849832508736862610053844015541163221032916815944915872377461502920657097680127997587248325345986215457102681788587768624384429459517503515863894185058628801574168192802522286290276950673436817175324094289276134475591677586866585943385653548668998232598569643177560097434164597241070839819964877139741428050417520979379841950020855320406251636291609931244444651541064925723802591533699303936078290430785743090767884984839095772873435777533054030696502733738448825657634239149434056075550506642185405766573650924448143461071319342591314038344825057457922306942837387949551669012697215798534143183356187351462521843580598476626348669473126576220644387900206405893872299986298260510743764032851904470895224905705579286005694513045508893271738486784288335475075597953206712355407015513535195106947292571065815870471127264093169082335182015599164091710135270940393307022866627465130000731820925715774571361463868404345557040005130071348400076065594402740343032853825827802094705090075998542660040430905030100139941765968043416986884297202315468496075413476116456473337517304221763339445203537304960036503101797188101880583636708)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [212295199244106828084286419713656742326878212585342824874252852791,3783299521305122719464814534200,22700476582530030831688095839261714562223360657824531356212803,696981373615767788967665741560503438696004,233955243335930953367348563517127810632,14136461700856076377846477321908710577505849898962289118665850551896792655,85080733846266708632088552369308720730,227305210901653616742784608,421298182894696425475399643041272813700523194217262648204129099362,421299389471537190296215869258600910026392248803231513160800689763,34536322565486463114855,28558900526089675536221329599487598,3387157494051966757516339895919,265987294922151439010520689,24989077542822864854470064651558518,4129915477421837873158001614457,866419994680954,10142403245063541571758180453604988,9813504042794500927569129015747376431374982789,28558900489821162807697973338234502,17526081796417994928203347501473417,253901430926938898808397451,23964885522705764887641850312381596110757113118181504540639070861820255888,208698694233674632574857093867522317969,1257898213499503969488221265555,2060145019929353439854069309077,359219934316970558836803138209192180379654926189026966,28558900489821163078034899139026586,1822441188097977417226865106587,940938405446855746217008324252,19797771170528532677318195191373470,15254194472805265256936676498267807,2139382853850444941256790138532,696981374021416008845697781199944704384680,19797771156017880778713777266515625,1053669613641259913170790741251963410240296709643853485,85080409327713050205361769213288439470,295005647204031174551428783,309521021180690184077532850,5174360963117194696409209141979780315047681717,83085918346450797260202215567088705209,2139382853850444818098602663612,3763491271455481050865130692285,3763488851832612105955277463231,3549230175824273088,696982703006072400959157512361247574580930,170159033932141247012686231631111544521,85080409535697858466352200908467625677,19481311094466365251279,1198462580962195445604309556947,170161468306633891232992272972762734292,309521021829408666232446677,170158709324407545182366215014141845208,20771534851374907582130056791613147,130944211620777494044849686628416282333,114900826844480251318997275102969779333603625817670360875107278346696014585587,17525824338742845138919611322621685,25475964284228668315065503156461302,2139382853850480939254598360823,646566867894072487116106896407099430598627783013392121,3496039392091609289092491403004,302264220284781501362626301,34536322565478410051326,284130480582260752565329666,11419342833299028947884925535744638070156746499,9679204061322215352506456779446945222878879508,454574999820965605759803157,213351479155282400882130539420792577821,309521022117447692461956895,1709696924710913595497599189044768573185826,85080896155065975563353873184518594339,3783299521305050712448312401700,696978713618273499355357021874203723980581,696982703006042657753380574843540115316522,1293136659683678087144961562232299833111827869521174324,730375949026714308992658120529732577150866873262300986,233961733647573330970902385238375161663,28041825482103433355074,3496097423040248511840325230405,2535603468216824822681478061895,3733781910583005487027845095242,3763491271455481086040912355147,2139341745502133229442694799183,85080409565402373894641550811883790161,35049202243182610560976807781359444,2967249630577094273739799248952845823434732994518191595359,207356274699147280254524122224896209232661396206681257794758664045,27586226269960476249261733025832816,3387157494051966750932156604275,357097189415377030090626317837615105186090359979337025359482085250,1523403201939151102276884759481031287850885640333011363489573308358564,3451274720703361169879170510484453269396821533011155066773868775497644,994180986041910559585507721605892488354787790983340084557659616133186054063453897686339969023]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1039569522663509647769465883034484586473363989099968540996297881739578776242313274814390908864838342135492007143337889269319439664101490918619007968766845526905255076541451495914495305472199732114090537787572466495543925144925937249422925993072484651786571263073714419700685491190561670464277496934439077532559612531625969762800763178893394309902593642925493507227781905214541135945405709612962832734197718356265753525938052239459230030324001994993013862930596165265876317866018419426963360592769049786289769598310802664342849248447355042718036868502054077063450669022599451281712748256236152166769574996997251009150570297161780166467062542226760647187793512264028940585573086909963983926996997400483542672135527108333569275732186190358241485689062789364484771303808034577284382402018847242647432334278518165977128893298088136450892182380669465456224343139327555439062367760004842430748296560938400614004623532333911078659324388687970654532503391548895303340871400224611711160332462526845080329696907028667063296972639436723563223885677231940341359708539507986922547978070908918550977077546124992707040662935093296588888956269702550356687092295566545949769592017118298014947861168745428497516257033552727306834899596192266755206059264059932226090839123403517522821192152169527336863414913069184933045066597543492867210775436156398323091960600148011223041401565786674483826437533276322150316439266022330776815249158333555511296365041948602914573396204204693940339720930696622714889040940991139894659340534519738928717307094834042318725740785419882206124095661588766492051658781394593667893105157013061162701138287170118211005107027232539022192878201840392676110450662851804142012593261898986519046285955828240303602122891517177283352689148994399821594008248897623179797131135872552175802183441154424017285277537739263113754643991025425954174268302048890784183588395367152044154414339621627001809660629256970418912460132120087112869778135659567926357210812022693722054860050247388562051400104051312273760092814548101475646367958515029226913949190725525918709735057853633926747842696399574447261102141136010924647672265810399597906883749499182996246478606962005168984085396664481660122751916486603989786970737500427186230303514585351621721122274428552224990381110089750472587373742064516473090124700411739029605922929686205605153692985785511258548057876292084120689155281577180948748055501896771763784715973168809703422267093723971899231647000346976440426128601210911693916947830705223318643826012939525041698641751389299957355349285692717515120355616285307160706421726245135874657125784036892624982617731185706153115240559586480289326508123718416988523334160057074782135606754316285995727395731656154502276533060625304989422562176768230533330734716698844742180407644647428237449426290073303208646069031238036010616339163897433444719951877393085326324121677510608679136609767342791716569761710819058420077063138051590476664978383771852285515047119175471917485566462002556013193538691795160183053945685832009642391008272074827398610539784652814699519062104770107037143296075399971029186528720097025474361268860244023636186376147937686696575059002024290188650771650558307610917752328603246694817737081565)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [11419342834629717435670828586998769538481217547,4305953665045815311,25914941293021410704274813472459937431281709607043673388113936,2972677039846907921,434435903609401878343431780877575031403381274920934972364090040338,31879288692395890237460,37783165745836175876117,80391956981480696559043253092403170225087346139158,28927161102461859160087,27156814112127991046168,34241048387993196060697,80388701072681711088064588877535363564307472998426,36012007788691680157723,37783183533699854131228,295006827147074182463676445,295010368921936332549578783,261158970233192013135503392,3723874771755891354516119674913,454574852319145377717313570,265981981647278481251655720,411049685295701477432811561,261150114426746624975331370,253904972629681872006570027,261158970269229623964295212,413471373767621662277951533,309521315283707463119888430,222465965307826231103479855,3723985993964926137249604329520,3723985993964836027870440349745,3525804364289945213765622587442,28558900489820425064035816133419059,3723985993964836091648558129204,3387146615047755792576671965237,2535603467923406563660082733110,2436527156283483226676721901623,3763488853161210035821708501048,3723985993964836065257055871033,4278467070700948196155867684922,3367459261469784698387616653371,2139414281789306021509197717564,236618567105802037540882517865114787901,28559781940611000341638938524409918,17930848520775196220440383373336639,23123214749892437849155330336514112,28558890586300848794992708804436033,17525824365341722594201208133279813,19960198763676741543545741379395654,20771386279225018552927245278470217,20771604146999492466574563649806410,26043852017422370636793523790078027,5665020908972615375894433034490618513646575692,80427462394501091991190860925938229325,249922448552422044208484159472370606158,3723869934872273547238477422671,11419310151569972006240404144317350303599648848,128621779008942860494481291656733814726587713347665,338263462116209947717557475083036010086855633216823378,207356274699147287927541533575022560059378257068181053293975724115,3763488851832684163550658060372,34536322565486464950358,59621714433636843151447,114094039128,111947931737,873017064448090,881813157470300,59769360522993985806430,32765308862096431931488,610644983990280449661219447351039780817104313422274658,193450859274640665521840230,5296933198995163491502133193603257261226569276520370102378,303472260372298475667939436,3050387024349236269296121995373,222464193483615634893594735,30831134517649564064307393183244402,44394728801999798873007377534383307360287044035545790994079859,1267796893830773849479407362165,1198462580962231474401328521335,186766919199930102154062224684907028600,615302306143272242577532168291425498751097,680645160574104676238666171266141550731386,249919852403992775761147759165726056571,680641836936118580722468741052016205258876,10385792160306032874743317551571070,61151384498883296907039192653349937280,357104622165920698370215994932537900851731230160217685907326197890,588077058090127572922502725360445660225667,1203382021391119100291639982768276772774025,84413848218498642003787157114675290362,295005056259649692946292988,27666464563740175296339029747851517,128623027654649400329207783175858785424408533033220,2060145022143088970226807103772,28558900509164714133658722028544291,1339513579948089040129841248959328083927337,297428516934245581159391570,22700476582530030831688095839261724465743674958883328081944938,295010369642650810051092846,295005647204031172940554612,1214212566070311123049417687951147717910921,4288379048182891887777912217994,696981374021366463438832514841483410203030,294999743326995349807456664,10142403245058523408777011075539355,84416120086069619604328332739973505438,33832327020620519832999479015530913,421298181325388062533733079519498203329531428431112133052069208482,5709682305019911670406052591537007417095119271,11419005193429330775497247862592113586264269251,10304583310649298358547690578665924,295009041476857592047624647,1624356272192570948028753011169,1685182629001544960803881851062037786686241003605301999809336686567911,1523403201939616989901504978696003006725131717663294090850109319700979,1832367668261582994059498643958,49017054402691682053728969473881725163469086247594820268515839]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 8189273629404548198874408796034830075295151024868689023146176534757413149647814933027555002085011670388939188584301532600456476392070358186078230361021408335006153507132896979985744583185895173106407803541603139376593890089855837329240223788990207326886238306583912334185776875175056672735954273459946113377084899307086438350259091335286905045531821211491618492075368180830472870820659477817765701015392635881740350244102242451831768969263192056779899146820444475018947329650538500360340327256284963993274748738914568823095881349527842877151931418037077766849675700828561374434046082746455186238697888444301281584235720280460860719165721596291992898508092952708333664498332820654624636627995373256512644144861591006155136956172656466142326663130315494421133004276455572831431490558356636213884086494174065975031607519458228579731405624864349016471462320118346637872405841020280971340910649463918731447690022546932401530633122680521714439873996394971384755350956822506228270500852965299109282598018203566208490393572153191707460187536588246104576546776187726491714129395583544329942172823553370909718932728588872930285375669045548476926697447063111606287628084593172485626470746225600965797030212523340363286901183214927518906994178707511145351163174365741864390865434472497883500508606539002655039389470232955580311815357075175310164661740029046447879350347012389412642878758986881644439925451882606573900356167552844715690000775164008982279387748753510759644638584544339476313590356679213228754052328569585284332255397065830567068238960526151277121442468332547633099164263398632497804388312029419223293007532087321773380181388608725246264576698574905563911834882428585547937697601477604138847161747624767006854919061349827544789756049691403279944993763368533298831522774425516090995966734343779215022356619947085164091133096821255209625325580199952710896122593085301820706845102776303491966162604521363875548428676523266618755597230123839770945313815056363739646040814753707902003826759841022076504899667895884588989449500696513476843338490787164326107888488927554878638752323989882785704234616214953836218185395694778797219103537533495808432866499386026972566792516676047761983845473341516670018691240914864052309626767780664584239449755309152624029224553417045097608526248458459724441960041228877726143985351810621299550240849362210354872825710585380152305412166777571877510022295249119781256471338154775345949585753841946679248569196550178817828111655117180501522686806679906928967414595815751122590064632557016780555430287686723654692493387964954835914515288181779988539343170885916224086891348942731153497449770845500802908006072633049674644138675953779940216589223694090316954928440254507538856075241505683081191120719777236718932196797668589429945611144309749290985290424687299038106622509903390993609801890481352555957152061555925185955200937567002410209108845931184600060917870590997557545741666396552940981694666529088427079542349374923666106207665975778112250874650369926981692888840076486771213383481595848481163740544620787190593665055940592886300599165785013887441485545536104401391542217859032286206125184729725662513256406913300279526357525822395157602023794026806999365974908970605748129489753295741914354040045529011833026988928)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1339496299578436233903888876517266375565944,696975387951878086046796524675807601910495,696982703330491886769607320324698272686817,525619979150089,1181540805411853203137366059858648229765900,34536322565475725697928,22700476639401078758960952552271846387841765359130814657749939,10304702164987346168193954175968180,3763491271455138766296455209911,696973397030898053499291073124651592475579,28640030157249989430477396732699583,23123214749892438353622262155469767,210649694515110190447264302783834456932077029235358279919200527323,295010369642523277441131485,4477402093660563231532079998922363193938701565922079520157955880741985025448446668157384072200897642860274687]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 34193671694194647929746860999225071784733226350806145711889591483700533157546277199363128913926775851441974255996140961846531196553308992100284304135409047528812990804250617275375842622019129575635868797733226716583226791396936897331350022524186559369456437096741173478237339723335545404645028060366818402952491256598445080561081697968148282969053317736913354769496978617734065530990753589537676354923021955917239488640965099862646075926585707293578865939226903903988547102053821087925307627734237943996287320394873754012518952797188053920784778604191986266101833969873129178311712701343015695188876600053615812770671156562215020867489796098399419228025944835215111901192650762383259276881181934084488277022515967253379703666081927378361154162712412363191001332523512031370935387215559302292006867057811084597040031604461947271674741919476738117307679980414675798413874488908372961325374214972864867393134348816100333176608243502391681998995758838908983066693774951349098918991627743754901144047834187475845351623482436915597711939729684764825035726145049051343249391459423403701242850089148238859686142172870463519869188981459093695306464828495324980430329649967038780597142633998859926592468908217337114807789293694706016784061993831060310573674293088493445437174181610395678586387028258205329655991330932183243984747689685527620904247917182409509825687941964730756924462533481008869982356754231902324640689278974506360915695718832683780178887765440504177871223707535842753428597829989387662590498752053957509153901335283091781506335976365870157073636416063579652447731986393347064852284281250157199391167455553986474359803005928952650814510958668952966458361168767420364126255583394396045832701366126056661475691968349868200006795191314553071415006102283668214357939563556105431212954438849063497454676579532809678742714143981024706823404283202130355978383875203387102628892027306033219232713974965228199083122145593381899298404537962486058750977407154427633050972742351777961298490277263292870388974550831083217514197791838752668221066705769221217927474982585539759413356803791317243897791356727829121503708342494097694229583724458927956638357962609307330906744850319815188236985883735140992519621442425165190283017576399207593360706462506787403789467562432024987047854945155286203690589785590664593380255786433314632189347715022494696175047022095690045501277533184154188908841859335249770250122599401186516462598645395437053344128151479119904060843758442929470390320112032761886001060570915217785205983435509717384677963677267756539437856121970458506405912081647301288472706841106831213057193580866053390768952913829891506547121908766138310241515789098680207700430827378696784406768102435963955427052572108139429621929120048802249087705831600021005518759981810901756674431845121240468813202825066421375306635455700766433308550396114924371550685942008186288202171396159248799385109)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2771054270328372904258800761628622429012482201272526988724,1916614522122050365728239021614737618953653,207356274699147287196790714909571100957535840710039543466009454006,766316466541099088505119747005441721819919221948966329,28558900518836120690606541751969210,10142403245063246333712832389965243,2198811229291168968606778942908,295005056475738919154771390,10304702164988674459927425531798976,36012007784290412422594,295010368435477202705606096,199128751912541256986015868996784348432622161381871655144382686686,19797771156016109693227671639188960,680645160006068428930598648413901045032418,101557443125555262396720611,2297877871588480788506247718373,730410663794313753393846797327318275078567845434254822,261158969836807070031832552,18012919142334065363773543466427881,1208826540965893476169986700489417403688426,1685195795448827504478431632778210289601581849346586657681321239143917,162180744805114668380779995450946643441,3179184777706134166669339158013,13175087105235533650670561212658538613371105906560208800776141555114519202988562998783]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2604098104348130673753224824218170603910323861552268698842810824915860267551664514854838422103019817738678652625980452285032842167410648681581846130634603732300872680595672092622132638628194892745257537453917509364301373178632958273696442776111047862422500819529225144526917519363379480065080669011077717680825064546729014614985470415114721938248534099118563408341527183451098336891890902801565097027591240639945101783363111879239876589876186866430957113399879836131622154819901619165007411346287834470716104489489587703581294507490087272048565911959549374651247890822338258479183581756581716939613068476344794557751994955861279627336407555641090786701132275527693544511940708146331320460453375840184348817207934030211189588480085256017601717222008598184063826322403520970624511401576100687794475200833179472731290958289635987396951117525243811168076085959849988773023983027225703839326406479420954715740049329831155066651026966710943619098521751219227671225667259783742204562355464844815583459347944439017043561533336917598475878351262276779361018483123232091161230107655091184552838330372474686785232046958882902663514661313789402514636934487791275852602369435617146811936810965647717549913712912216505603655161157848409139512646985543478521153967136062944979091383053399696461863874242321552056383108435764200262371084364764594914793026804636258137722576368630447410754780467572882058030981316453577421971833121879205785051695289222597235238530450054134415047494337871747860681797764662479429286472032458023409191230592371710159227160412327164678057541310188932989931991728111973195060571747930071156346098425910778650718244241204213448448677456680066661346134413817548294466827555311030971976001213941953158848908004769795667713527574676979753529606157662004771257550499694762904002534209028385234176263195822722605439032015277912348383273244016300467712069963648861674795990764412492714062703635581748105728565195792186328521430832152351999360277553874404591810107444588450105324237118323240080786988377855012280179659844682004106864774508817194010507012830935202421883008115132507138254518629393188941611345526175245839516752189467615197891530205063153623168585924276490542729785814018793922138471168821847405211391656182581044298179428381011767019952263360572812070910545554476300356800282663526219021546358292507932906723144142225312784217051459697869217303617807135024816332416296282100194155021854169686695801890300388752196171692752627584887120349401456343348135491797033190473061281004626397112872860147579682604205050485053907689296904361697820390864195435437872531695109608460776108552178001139255471826353294048565404338894389471175163437758308305054622157548321094885230601389307079120188231621125263528745989240520068792331290172057502056181014542949579514474687264492489615355414994756278842194667711028702793884084971152525277069510799734522601150116)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [19797771156017879625717491373467153,1808404685000782326967822273122456599803136611578787216788975853304990280890869273,2416724952244666249195367851546,253896265442083553451730532,27156273680172707112688,23964494578792505007953694951177907717469497206665393757285421459901409016,5709682307679584487682053929564520142815028997,22728766788543378646852,1822429098544362923278727669620,696962762476675882247957647502127163008886,36962542267587353431738867923095692703834103590007549496551414,121354641256355731716563911847030475614119365554561815047829265557598154714131486623557631]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 100421678876262058761794281206107865523806362632357300652888144700608871672061010124982330893480239328786015899417881195019736472390643211557105421812791579330399365921293285753204881509706330399474756534219804657808482314366366696801341657216249376483594535803292163502035698427562306537584872140260944491920282043447463029743576600727177099952832680070677243259629404096214122628178159475390264514583447293466873620336391275472029252407298641750577751417064158049874559469180649054342369209202533411139231328579866827196796990033176787876223189722584155775516949808437769890447483311078922968450633292991056034583015161628618190217215736752694846771600800986022443975934004795270630660252950296279651612762576991117718097750999886502441336123496907942585253306184736850051294898412031327983982928688198661811715622915151327800611016748793392405186808922120557929204298911926677396153954519479769006853270158393551986945863642599611035525008093975955971880247284053014391096304114945483144616715615048839757484297485517954456070074641144200319959810780628569515985925188014053125114564932272664433575818498304422163554165978823703803181991082322802592834642388771352225444367186366334816963856945065287675959195713958525415854552766677264994322687385143641995162863463438048931508173389658446534470187634314553674473640524965318630224974969197738966926046648135134347447723758431644044431163802411340491818543257413057463118818317284484534487527663402379496381369981964051475452199509781563558963713325162122328898164272268387005239531317034260552323205861053150529193543427490273099776039334979696012776695930120190102086690290861695374412293721893804184379051637755795889814362982079718755880161524555944540259145022114029866626583506724849347397056600774999094114234216365840718394575433222858333174599066672283366281471583589155911796102201673512904794150178317582450607212961224925291590680582644097414069680477075881955206769337797774715322807394546823781913006289287657258823262936160476743233256778079287247525229030965783919554316060041692053951743566078703634591030923781670976668284675646216105318966138638448808890639385791991971854391058804803105416417646710970955120008901393680502612798674834518901902099239768395470507552134644231235854799931253524440380227102323356300913581158305035351922817248457676620444944202541503617910271061570505822422420440786369083631264596275536733681595517502817220347109138311886337043994022581030901284106988901818205884595055217201376648012020744649258516803672769109129581830375852740937413253625409907883507682028503349308835732087136331300821497837367005814122590945745177672621884975154455907400759046634862405332878549323542420244412340151517316707176554425635567199019590441851331649426812021946204082710772610663206824435362617872894621193344272672925438679644698913220887293188330664828618288316423832382953229549547951796973279483600)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [178940502578043981342205972,3289299455697326871476188477589651117022305086460865824476647462955031,294996200885657632695412760,17039175239502735727575826860632099,3289299455697326871471073221858992956808592189546358833907851699054644,2967249630577094273739799248952845823434733003314284620127,23854592356203865130531726814644484844994507498851855696677935561918802275,91354424166015459782622700260050547480682336020869,1671702655668263936921442521452186828370496462674103475703027547400602,631625224633337783838457141342286721214968,185962304924278634476782908061947915097861839964416610071206062588,5122595579336862940969239954602747606389814388811203535333048139016702,18986355936881597591146811528014335]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 85441301330190797295074010522435245970619200649182830919879052971502907519223412633975800871817348591619213618653544472956959702504946617785155041495466836593886201366786697320630854702628808493451503001699128843603440947381537623462886732190462560992153903948125930269273178711319896253544865638584307311950120723724189351592029749308472663829054535459215284629165346080895825384975475986008437053262617826998960793846215345026883333886328245929210468267691249462574362302999452047783426069268595369763489447447750386367076991686944336170906187018824465625847100031284504368981867843960185823104697133149883603860629211282221394429904020628989167445586719738223912608157585644234519919072192574101499561560101633903680366767548405149759059594879845997440675357738839315460790849871961774319426627940347939661150764199238606319486466026742939601775714498946685825525799834771818711422611316566899619626988259106049896422314768957688916243126531417933913900170140388366641994148706211075144741361781618223811284362205621780756038431465594564030520544582249192336134496936134257502186429925463496875281299111647023788020544149810121237186688377580077564971642382802694084308671935637579089674109363659115335541478529541082269061727813677323572715161479715895200996679269935798955382699483166290922395067561397626492811452806521896861654036187947562079669098273501867299240081577905176407183364798541167034103448116032836206595834747295834965164620316744185284951371408968080215599638671283403298968625190687357210399683592152280486972492628287908475068887410170365800657118841165762383519781323083452068571937411808744790229394999301195589303336027614731225515590074727932969230854089769316989828158048613430284730470703041345361064223228652198670876055319004126472713857954296472108422907371856102466302096785739465411596106139517117773158376224814226798203805450282614181585178393329681623422407075753088219645129587137642524917805565517173471394150998829531197660441823308870270842697019434542041894721258870744032565085539856914912103166092130450730227887930048357711875820626688237783118214544596271612991645989833619945685736329386332943090333259649157094519189306387450800651587905536244367665534052556367290939929818613266777402802776047085290065096353566429015204243965259037678043496643248764706880459976254832446778881939517200348512872989292222277978126361295860270542492565639850584527243999056045809744323637124991198495710817600105998473389514797626831052257866084726338704839651334350524168980853206718581023536055941977943911844339154495854140375862863877681884374473788646046541969343748533869728486756323171851832786685008759214245515699664321021394595092057471794177227955151442404695303627748983165545613135916495564905452142180153910477209960092494625542171773419744379637173439757751249643117049162394209484737266975690479847374489328375438980520632338845549108)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2771054281655144408936184407964551371664689556906691685284,25714074046472888911916175302904481678032023113797716765404125,231611124415773461339979829360742105407475104401281531578235342768798437895164,1371094142464077166792767854464736069982959293453705158877500071326463087954258943]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1419854799678269028351358309877942734059874344895169190393926413852307375461663119375822058945997347094678293447409103091052670249468751171165330368700636439661308654305115057981468736139432958893350752636783033454941470350525037714769521978217892376387091007304756764893025958020010263392580361813543741311019015866695170010961348665348989827722095882099208055741453963397767842835889390014776827897417983977441005175618661014479934003057572187421655381994026467857670128446012576850792158115893197210294389180404414091435346648535021929456609876002685866664097299781068101322355180787125865038566958478315109855259122177413577097155455689671089904452415089024881670075124400585444826589254721041906175192871936078135940137214627277671090459198547468493812936768609184081308890183891553680462249457449991171179509051810400288607743828879492804603051494115120758669073442246906037054726761722472753817146614937207041491627887372838107567745645705717683708390608648586972296561995010414084599462878415751756691366783457642738754353547824266770813927599885922557029283002911121028011738417612665073857417841186982730888655272060802705348817540603634308031880784219828806165157837875885051178576786819468977283062674921362053147459150780367446613257207223656114818129777941785735319970442124315769377964209902522017130870272195884948040795472697419411050907800147668821021403407006774706122826970510213629993459270535360119505883162202553648986957822989415372811683514355780671061980502334374983902826061528421306368198459050155900254031710187088504394543397577654128791592053659079224447577961470591019066433332877860121888740545941304400696727702756963579103349405020361131323017838828137991851852205835800704669818334995421206506891407684570186686195461304108085918614164953755046485946186373056929229866000929935442896406193765682288906876657319639498805807820415701292572858580245896275432125276610049465455489296490883286487739239533080627821164098685838943305907372187529059877898835647610969177189386777793051847601893994531568458064639421486891362161671530550108087487607261583655373639012963966644847074913038878789644225498301133245148481814899947915994728300293860255062372386176549446656849356720354328286952371298845192999961386030439605751723092186922090934984836681182761749141518411351262188007557411927011530417247255666826886081779235917949015987182383191812851050949127459169586613464096399908550342484448058331194307174837655407451130593114094484891923151847018775480366765180776545553677944862039393142697988726697515965422805814152085380490498647092608094611012648082578704407656618336218756795640821797260065214126234033440389154613280735289437988775284791759761326028458540849985930982084019297106796468386766801941518398583620691793425278277927897527748773202116796)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [13738620298053406123488049383899975463304064057,22700476648380544818722020081715286000050608249920058804301135,28272033537509831835784166503309853450078216715901885743059371180048149852,338263462116220844728666919823362075497135811481660783,220751862389521295945213286550852006103016754613737139650908572271781379403263]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 275574585082616582921113705492057477610916442046196599504724540862796536790383097563133858638492566832000337763769063542216444166901472739178559824927591936276479821984956933935290490785609360998683178298879731604590988087031919848944792258330321489291159584610075499865178306405697169495502103996571578122027252174566554800932898413194432136975665731920200378927494212246451429731971833340545980097989533258530345589953592526744321439974252513948188889721016065533091306821805286870906528701979766511360436554198346036973473975263306672217201279021211854005916687142072330949727676792781803343714837544396547090221685981951674428144147662879146929157535634481624657788087437119014584382629112606619153624626901773405250103344171687733251455179907895229397122761648179935275871959650971084273225805492666349598950762029398428411179487195076198328373622698222740629135479096538367155697822181639020610037989289518501106377333473774539299869960338846258640757006785467906705124921010744941312546192418229177429352442929280654440471670390640062494107071129685617010372518514803051009360868452090326055868682026063899085064553387763867867447085834152278986118468807648326027005924019009420857790064935860009512930690306955467798632880860799953987116927699348448103099401780622158026997269081279922861288852191654549058960217981277108605293326510017216979178694546442910039844372392193654614485348098381663800571928004533212334092582378362207475682711320374706821265388295870674990033298885874539559193574994726822535381238636938270819838601053496735013116998206883662109361794951986727935527841514860575262559251715513322299629625624436350840368778496313733362915998286210882139050979583275599465312031624549605027819826208562578254725337492393979544270468862652607876718857600435903275110867429504233741691829754028127798052022776991700859939611393086951595737461760080616000599028413484411849915561250682314694683163983285378288856402817466968846021417457112918378260382666591274319576023282164723739625055372501699303859268041932281811669802090881709385879941014944705310858952587403581650021165476341723994952867135060247800034621818759806993799347964930108184520133245001886341325395956346218404749010775197690749120590426968239419775344385142039220868888865752149613668281571821245382099448831069437932101453844276863315823708443742357617644602857170790858004817657394249184648800711906157138071946512116256218802919620192248953485842786808272981730429419447867753232781874946355233448415258376771829754297018506860882906432311471986406532740253343421465265081902360463695250784551916608518080855211286241083237400902977970641432110314067509053056944478211912682559647783827310236513459419324221519174783518140375892451864201665028496539531715255067710204686744606125580223716248743094447560359139086174678811300)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [9857626359123907896564194150754422115586305545,2535598631334360073257547165355,22700476639401078758960952552271846387841765377151810237001473,680639843094124903348364165354460185390854,994182975334833966650942684058966388079947095488618342804439259483096617877887856997826981739,5709606065818417434142855213630995456699461539,2416724943979443842336330510255,696954784917943419850766515666373256736701,185962304948732709693513005846747147256464052162325382270246350836,14026033759307426695140603173778762785448465376849227226224650416210472956,1181540141041283867809062658483018682494975]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 5591790034164577789833000235051818361673667807961985708388468280398147282823278238812210322128512131537081929519689917591858468350231180310280312003264693666022026784062374215932286298296775879908256124598725014185037306874076080201818396165978252661083246501007243988366546799979135778189813207443509878614296681670016457991540966847313356514842739048592868928380085396895274269543832836832830172092224792909518835486773743097162633408855893292541174367227223041147228863617749707761705621942539397921920209762802018379872417231009763298048413974537207565150210171463959761903761094533787464047677774132268699392202282510488519110372972472945334743812371739655202878960216318996561725345345537411322202970435305328203036670600013791153745705515485414150260044254076420782256881002445937894490299686497245548406383868550542386991875521166254067081108165368782627600788778018785472407656665369828120696272059726737413046021079246892450131573189567718559431305485163029495441633423453093563564955851729161561963729421525152315816880068209259058178980024770826031378810732958621643598307413985641197492202641025264407497338275682861954759166502223758922624357688951156561765681912210934463518140574678167306130292853757708965185716935356088076841843353105864076730039109141169294951429563479834023566790496136411418567671388135489328394557903755170277203797111627864558106960974109927841241405257876942356105666324291837901742817525352385936892628152962295985322819569621195189986030483017178561540401207794294168766198762111734662964364879228576623728733138339556016469380845355506767034846515709356115251355630801307418288215226270440563629202609000409110328934079485996365765179817348535872734161265307389559785977486502447117852806461567055353606363310373723019678113215861673779377732415194377948799060268864220023064440162815142081925667912672648558653224970094363178326048149428963605421724949530048710390716496441094495857552703689628021405420149666594786904836836190232082378748419872047216871550344907819786402795634371350081425832309083579157206776211902967534438464194285669267375013481655097478318051680652653187221535892292316526841268587025161779727130610492120301593177796325061855196001280840003701879629874567150294857410367016525351613470813662392854579147498795624359740584080384732700929202538488993486484367353418834019637300403087166485121233705093945137976122078234372204017287892250003975118964548040000573632303137272762564382304450914581617074241436666568009969467039609063938967849498176916129323552124602452657940186041931679228644048501605073164341833985787474919870872759006644875310392927461512209229790297430193457323157351493022635955344260789630831089893346880234743907312599410603031167139615366040542296496977334761107961147897427434117658461440275170564441563663166689425746875743662839600006789997666412176665858364321)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1712162324737103473742312197436275356622106239769277298310605930131470,249912469606897050685832703600873992245,2178967915869959563756218249337,22700476582530030831688095839261674938470401820835720857022616,14136461700856076500446120591179819246173612070987023808164980326584971417,3921930668718287733072125718682,1881862310573575060661037985951,128620351630573748646313157450943194881917008507040,199128751912520297956276500487874088681985896245161592024658768052,25111177995817051428247416493592294286838434278078406157824279,696962762638974782829834663941942230937880,2076113376617954391444449589701408636008104865427022336632738390896951,17007615152588560592993454889536606467431863047135350559185449120090714553,181356583113603409152340417,5709606073129982836128491982981179417375994323,7343082905728853063426188464205232893068613655456937954707443756713556262253295253261299258651135]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2335313036551290061889233350174724000534748355279523065441982879968449613957332896820917553426717029154871903649826002442450620375425145557204617981536864499174959503525729675041044497123790792739769585131576791003374201463002978206232280062956264902865279461716008540834749446143814784653875920523901618493017640789351369958207002238506142277678835752870834218576390158708220399177482268503097468119418794797628552583739872214348073968117225266095451231434500468361917372138261748369169917279671163025066174468758435973869283759726311918942175042517727332969661081567522167221129004302313435841884554153950493867137712179682802411904453848326838688883936762720556362771411059312370735159955478598693957984276227307310785975216335277698003239813187490722737561909412917919647146983465505299472967589382045900769406480665350995065589296769862351889291191057818700648166515633615585547469764760223077072004901762498351804512278187642658753132078223827323075366441136960104778702269790152381154717070510828341942914708247051183602898149258549570429657474281361578937476690127030353593187480406166849709555319825908856036390756240874332413219609890800795145150048198989477456904138742625737994428746242294017455497722221865885353996818227920883697771944769123886723045272736831757882286427605922192228210814746715483136865425926257049428822094622861197179744263578845696932682937237475856851316669426786208941811232302736505059442999536164026887354883902279960740745383111350250632783127847363904889948904636506869553035240574010528339002377341511174686387053261097032224869546445854249400874087412636132631335283334124655656869289364487158215933383763421627882713112937064256054003642153348071946775842648100476854229807518299856573923442829823073075001080339882621500604760042884252328375619267607315278225049452495488715319237749671138214494929818789266771580474966951414755490744431302592415467841624646236446954484724267181446692358927348345943641438210204102804245849071131987237754001326160449581473525001996887733377774977853589164439971473383111706073921601767569956319281618908925531496897016603990809394539816833074254137262603557754705713718807409891866066556157047876087399384757804660404642198474166608275218628261088562574870312730707117435875365047001531575224197025829519545557060730476786203095153136437693294910467812268943940821540958617914542765756639518369392050978818887496895234104092002607302014379998882801186574431201384758536893986786572969717380493469908349113327284639497948173563260952857767970415302518208658789759905017462123775753256837286985026226019696169413500952202457012943885739006654504303652999472122607764846144190344952130475606799428466508256790542384158593409970819260265694310492417350777312056987571227084347992578255625594558108928664107165562149643171721819071275259175106983867568077273558044872)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3783298307951453974819004871300,2771054270328372904258800761628622429012500222268106240864,85080409278191818905044700130189013866,13805110476343461562046772486899550786202793600919549070519575430727889782,696982703573880802013427365412065288123265,1725642297467782745994503155439096113641186085076409050153816301138840,5709518951538156753835542721259937385081795482,1725622549002565225490242611387293619161210363728027457391492176704425,20320898284244376635670273536329768192190204710397806327708839780217680857,2157006380655864946327301861738957876470895344044655110591064110953443,6302004833237655009184744467171351956615999046630320436199,40468410887802170201175898532731342570215742426778710022469453414354055068600736100448123886412133375]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 3182254026413740143440399735646165410098072209845600133632833277523902561489473792855619009384697524529688696556494015414238868644447602199894787361333508433257417786624826151740111497171600479499240050828447076187088656097057898086548930497962076680190670048648720787108887468898530111651055879662035825144519026192266550818956240093923340846085749161619379999575876506960856889243399675747593090387438185248739354037484967668105101856529475001543195855514684407100964035100417032587742910491228978544377763143623924968899394331752798637780519772697087483492052396883041356235793037648574544086352135248652700448619465030665437680781858101435742777421884770483356327280569232982802078299712392317350322071134136374249322276113088518121697870262543731413755233435941080715749721097478689802668534184506682713889510703946829358776566590002037714317878673377406197601470959140081438683760175556325065835037139906591041539632887867243723527777339668781625919731006139366231588657015153060027120981572761560128406967205116712293093064402370195564034114471534532577577004005627395542362305828614452166478886436826662025170198778961814779678814473202501328368303155298341153657932313737708592020138760831509614695472994660368786049240180889262138387574033415476658430742135493068043637407405311127593502384814129265967221220366493054779198295080549496985376414964432460394809274911751232983894691683696518691025432266704588959317168634816895332968146133712608140526694384037633651577576114481555922147156832489446159525235724327284595113069004738924426614506553052737816417095876918565652197997583670559753727023274148133067208887866576033197823686577174316379188832665958972922864247487101391331361256023783903383857369885869033245872670943301833150008427533233288112202279283649627415306288928717452497451458986865237631627359202449326483100414372547008432379356799214383465478757601054310060451860593589138221477956780881922396651146929525356825753367121037883853243050539739767284822620174157061561677694099529995325386538848014980739668915825806281802136433867142996358976875608625556256924558746730275926090409226114267904221641444156546372082449655383519481603709053556960395932045063689521032658483785717256864019934789297314054617974129431226367261239243916455072771253351413751769014577918322290690517417374675702053692119784391337956735006877498108396559811923488634757427338950291005702651112616034826099886442283501198082910923018153520607694491030388823481346186803289320974288244668102665199161599041613100852074361325696546894879293319168942869259622083365469801057603020992457874587584116916517319210486031207298948099620734878919279840945636928982350349996593970399422301387695737759956182927254716265535070255832852280737253733909805655465460857796073424079363578166828532518996553375044898324165394588569087032512412871122419029259358788986039200621618070752460996)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2771054270328372904258800761628622429012464184674994255120,461828554846790351815931262,25713779762421480423577669678841506058436942811775339218761197,1725642298874147815777909986390114521344447225773256937285751948080627,2925364862076023250258353247260703032643264179575730242679538666862077,4288379048182891887777912223230,49016907283105141369451711400003688500883730883893120168130047]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 2272246717021069634075307676838285975013982664030275410961001909571010867571351430270495940310419660202920802093788996800832270729606917658356857508895556286064466079986010101662861992771588436053695060118923817452537807813573763779346438957460917016962317427536042019185692595898824012731499728487098318301202410248113216236812591791466242901134034893018203782477229279117566408276662589807985755069133470695908001122054169274588789331696582693379200899707145708122656893503184412841047908057394237856534486727326458393356270474791084933540311192330443794620791840767609414355064858383333904170055303809007344388814782156819612763890225532759625219869599813673530445273302897972664251666330775466815116799433530561754209333959763383332038081846769590608267396692449278954313671755477374998149872645774129041694478597858885444929397079121884817990673785951530132232241107682906708208920973411710302057260638757163404665646801608238590389468671916632445087912950936105064871847577395170498256818597918324067724403261228046343237122962276227430558705449997761257564391666153796974138929244999629545570492826285688228039554333377513839883694185592856072791561671657495182336171686622202673902541103327376904362211449492183054703454049672949555257215121458641534267826171224781425591490182641183658982407016872060773491824365001483452561607185856659368931497506054575726888871139046609285421529026843469105406820790556017831787308367879456453902189909619617348674450068271664545352795596322771549588779627068255769644965117164149706246386598775916313785636184758374999473633828449170933068201996396103525491652715582072370621638184638451537983145250496101822546155949137931830583842249052144887750501347462749387560412060354630653741405698948455614146261547123831130788343091119750382203064684973089542099084283835220636176543921722583390307273978314353495984128560806135929322430119358147074576627665807231214494481196038325331509909593592458181998902543144996070594810160946812429163963644566816144488442040423203315228054065520272165406825909567216569092229302806934834330143239141291817799840360546875443292677306397192927248971996799370711373591648516090259664992731891417269896618646436071774345233035636990127654826342958234368631570014511768154816273224149709211861283702516265594391071155327999489950825076292553790257890358300078951570516901641855948744767673410222925721320639774481142932945422261411870076004577934883637180000874140796061311903913864982923557772306514654775685037037108874992819477645029315257848373254439822554751627025778366901767748067418060305820395894462855240442800322532036630007541556731015153629069830375743828509373715855048730320447505094216346186373832359057600125423812953549389186672369126050238583104279808478594961352473048950671608071933554280373177538947037948692702962389631742114628615927175924640)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [338263460733443958039404389847243948854060567807555123,338263460733443958039404389847243948854053970737788468,362213089670055453337377838006939187430997678115681845,338263462116106495231467823237860274861412296474129974,374185711083070210043302424156550977928019077507741256,733364353473512911221040008644904692838661059269523018,338263460733443958039404439367264257496340344349292483,446021439561158750278849941054221720910147473860097989,553775032278291560632171216400727835383340068388632520,338263460733443958039566728354654413708858519938562001,3114369202501111650285024953283552335586141044620422182906,1328609257678702318797164299152058117421052,31073562709207529745978985925736447]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2020354974839007249487593823759498736297156177419446323164033285818378124992300440399815519035850176500118227233507960852978079947869565685147904677185291070899817038666876940320584207983632070837641846731808635616656377613766931651506868413734606499819672993778227441237917195567022526998201943352504054189014357547257793760672653136196334935720908753153413468104048132684008688798461755803714865485891344493607509421818157248431577517460954270050267946562048526796464605834777183889615377580676784313809606335056345370868488667235255589435997653615540220409761710833006613562305499855888984923996130273895842304782993251434754519949780489997438734511032573296132177689100113408604983061121831202295703446468309481710439896876105004287997545603477200818926411441856038598442288930083843781835175318140440864569512114245361704755734113957769791504797559460051720878611779339008487073291465228480440285104712108540554526248970134326785219987338006547010499432875798337618048096553697467786428509585493821356044709089154924007716033342297884701356357893028132516355381062302203319643131877092430029586439079914326497075178574414564010585748899112811291401062075391410842654143092120093758280780498095467377353253452939247031860029954352076266879818310974185403454417619919357644767342730884424666692423460551348522154703595487496292758164255164135291325736549085259257181751282365346810390159730973972445011227060470073470618935242476313722473597772780213207898725526361244214333722062985064709192171084837280275564264355726786398565157472497160037176629017699561016725992954898073830347443704652714504109251064282971678161723691598486700110742487363507094516753193502544616651131864459985726001672164319209470898813806401734998683612329724849148141836050998335060566580946579202335511614285169280397077037814377340690350396370383299208381193013636708089521537362676783664053505665874912328065314366764078791896024661429837071720661105412021865915990623437737502078474867766831379465780806930690297412486121131075665118347527024601229967959675089038712996472742801940873586321722314739458127062578805732212945521311032512592240447002736164219418419737476669338221710552726204954063409868711321343401056638467805904100414641847201827388051913301732892490151038048001214910471438666912473637845971439963796101931690859297442737445296361480735143629114564183008334118634058447275938788802764230697103354555727063664288937187406516614829270033990981143497974411692612591583072334505205615567487586803190690953436957417940648826687391042873545131035751243713248935642275866621807010290156022450970806024520253766522877066777576356524377894802647592444452059679520590953650708624580659297510217883972587440897283934620307035692385812463906719877198163472015585018887271116885010861927216243230927306257594857828243444)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [41291926359062983159106981182524896100346505885748]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 53 s52 30720 (Replay.Compact.unpack 53 30720 21896838089239652783865027487104424379841598504946456512470143040833750847220079305327571612322704500506594199473865703732906006780668616954545274457959889449181579149734296994421390281361262266657220206689650340798725204003660377747077579217512996032480036320768865543810163946729785600958829168413201)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 10387129018270154446370198083866624 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30772
  rw [show get s53 30772 = 10387129018270154446370198083866624 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have bit10 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (10387129018270154446370198083866624 : Nat).testBit i → i=12 ∨ i=18 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=101 ∨ i=113 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (10387129018270154446370198083866624 : Nat) < 2^k := lt_of_lt_of_le (show (10387129018270154446370198083866624 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (10387129018270154446370198083866624 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=101 ∨ i.val=113 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
