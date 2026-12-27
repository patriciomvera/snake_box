import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,28589718409219,81369497767940,310099059052549,327691245096966,362875617185799,433244361363464,327692318838793,362876690927626,433245435105291,362878838411276,433247582588941,433251877556238,332092513292303,340888606314512,464033908625425,340889143185426,393665701318675,464034445496340,393666775060501,464035519238166,2911758290802637288882579902487,46981746712,49129230361,62014132250,49129426971,62014328860,278079800105610851337310237,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,543208410681396,402469310664757,420062570450998,28725121079,28725579832,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,239715280654402,204529834561603,239714206650436,239718501879877,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,450852653797451,521227842523212,486039173369933,521223545458766,178142092431439,208928955142224,244113327231057,244112790098002,244117085327443,459651433074772,490438295785557,525622667874390,459651431239767,490437758652504,455251237245017,525626425970778,490437756817499,525622128906332,208932176760925,490441517404254,486042931925087,490440978436192,244119233466465,226525972762722,261713567125603,244119232548964,512434434576485,525629111111782,543221297156199,512434433658984,244120844341353,244120305373290,525630184984683,521231601340524,521231599505517,525629647851630,525629646016623,31947657328,33021399153,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33020809336,33020285049,33019236474,26577834107,26576785532,22281818237,3664450022650534889795930886270,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274910391472271,266113224183952,266113223659665,266113222611090,274909317206163,274909316681876,274909315633301,257312835670166,257312834621591,257308539654296,556419732115609,547622564827290,547622564303003,547622563254428,556418657849501,556418657325214,556418656276639,538822176313504,538822175264929,538817880297634,279308438048931,266113761120420,266113760596133,266113759547558,279307900129447,279307899080872,560817778692265,547623101763754,547623101239467,547623100190892,560817241297069,560817240772782,560817239724207,543220759761072,279309511921841,274910928015538,274910927491251,274910926442676,279308974526645,279308974002358,279308972953783,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017925607615,3723878398533908750322635641025,295011697808224143180173514,398064284766416,398065358508246,19797929666750622442888318721102042,468440545136864,30506893365331175986269552153202916,2416735833167861125340178551014,454574999821002989960433896,468433028944110,3763492480381300689685440237807,27585315141255268490995351576252656,36011917996005155180788,28883389355891336869634975299932405,345287726633211,111413072124,102286266621,36750057930947762262273,102285611267,468434102685961,111950074122,102285480203,3496097431895766654288593293580,109798592781,295011403236843491831714062,102286004495,111412810000,3773395998924552176819246731537,696981374102783361978077160749058582122770,101212262676,3733781917667420008022474756373,696978715322273238487904338121409338806551,236619865813851644096680911161841193243,32470161148251430588701,17282603826867026243898903331508523,295005647095979992025796908,3525793483219698919142050631981,250568889313218673551303019961871634738,297431763849446150641553715,3723878398533872666546276143412,3723878398533872686337485443381,2416739461273719718727813075254,33207976841616005435717,16771336546733791791863159814881778714424381774,4100212171066779974075084869968,2828570663971066194,112486027634,101211738483,3733781915305948501027127824756,11151728447728343269381988608708802159084147072,28558900489821163059899554081837442,3477198968457204099,20284875877634163164006128634532233,3763492480381300689685441286538,2069153403848387370242970064074012760347019,110875087244,94768959885,696976719776319439693567222224401157886353,3723986006510153318635075801491,27747505070471363116819264557584789,3763492480381300689674971222422,1137523998336065093253887359489991577975774741925761432,3763562598521722343127789736346,252568979091303194586183087567119716763,16949764273098238051742470418896503136633885088,646599390230951556295536828013596454862237511537660412,4100212171067014196448670388734,16949764273098075703309779417709434221706023423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 554302289172832505913793503332390520378584632042840025183404286487907996040995915383275281120164868566326817809694207263767929033050866319534238528465974340445044584058291786372550786633035963269090567922474316809131183711997287960466416599580329064050773715020677418325263361720535987162566922939850075522928405884371624148509906942370207782551357018418596887339178517896667228141095883307540945024327878753508352758926675727400258560706063871422667306876075946555713086633633075374135551780876190532094057206170235413678121589417963652337073664949534965571105902855301737704184456065484388338409220171349153217907063244727482562055796086164699666625099850597881799924364434462961107407190599864218558055557713384492810429930372131076401279389450296012606395900461474904473443363256119904540545056129032451051833911619644059200767725179380209933203495064732657702290115751828203133355118034761911768794349244679447837485862127243205279158646855791969246284504101727355676885291186277562269851871977255218837930173729073381176759928172551334365679382152781980159952897376003475510869113275627465281834348353949884563986724584857604958112015902044716403195163000975061586616257637229587244524033572714766038087510007060259146676873313223635550725396055491348366684928788665299283086370868155222145865268792941452526644043864366803179164476916195060961270659429581408490628785697753146079413726508565455886788921210669468570478381258278495954751249959083529433713959103313075822727165254314155563073479732495687723043938959977562220477333635715851067116740891041299898666471976304794984679893345831089441557592756334169282936004241853273449327243631644503974906580975350506967726139349979679341378696565352357807177728679055678133720108231407468690477742770225238125273488751470475495516364896294167064587834688784171629355960137077485516031470146005348497446640387390722515365032346035805606320134151733535469975879153662139998529452704003746955913156945855629858198189860235421215946772401614612268469210466635762303542214741868045619284568839056768788791461115524241342809684850636818181925528930269688058910823139782022788599561556048576501685657107381850043795205702881614887861017742602288050393453118399019833475363568270445771352857473778265048528924337684096145737229286954696868350704277258389851568167074345324171132347018576103546091205358055725437189231954919793458255013529604026526485844715717192847003963382132705961523365253820075774695102571822828018206754236911143395883329187429067175228495732728234447471572042483573829980632693608687384423231538236898812246249444225634671253535491538052148068003348070994315877116123585669868225664875583764694124070424110386454917833112949421958447368448076710331592896795734599367799245260931396311551087237217564639096249520544613570701936479167055917146457131033655308391802092841923554554645399687014596092115888409087420960749973402715160215080796384009145243625959838555613546231282409068633423205835465913093185697961370483923579650459204023891026054333479110249538206910259292533763639972153252415479278651854436880559527038679025521789838310717707680736075783599636709071107708907530454254731189086458573266944687531621307471586838420680710631114928769962397960920110472033878549501013386335574124430959009685983117752881438285100022580806127093621864854010561765890958792913114171697195519464499108542791691531266890852658401619317928912519277915029457682504099387608069497580659843605910036596716827828353730620057211850988225553964213140821313566748849120685348007022917741135830891506190182715468886364514652363827538153948267082081573233371810553448926145935828081532573085920046648956895700099115905899525233648671397034311914270364253961899820098968465578435045693211566698458784366430060799852544002)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77833928154670248612776262283261611709693693006365,32470107067667943395871,30506011840789485334709264214954529,30506972598331164416485742591906342,3909597323735077415,3723985993964926163634930586153,3050483746679072898637832458794,17850630138011716246702509595726386,111412286003,3773395996563080669823899800116,696982703574168056091517481936670884893240,11151728447728343269381986394721140575955849785,1911606726309908463647973577275,3405119383647818474,3763492480381300689683561157355,162183665868291610893845926274540933927,42789531810380843132880948829216450636045536067068417093833571,2416716486811801264502432109416,4179440331810156906986159477610,637615174067818147227969140177505551970589131085452181,2179001770811017834515887461270,2228558062140731386156382589847,82218968284568326028752923623701548168118575010729,309521907741522755330184106,3763492480381354750475570647979,658572011599364819281330178417845354784299131599819746,85080571636512317136627024050283910116,9590480250613337358805453007158454617520903157,2466237714718169757560147809270,2972668251002508280,538817878299641,151274162161747977901788235129334553400145211986943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1366113930729395139264043898886913504955677359625011447724235194532388333907813052230616797759912971607906558480652578426508845496350083052026728738161291008467083855834650537203559755458585912916904418509087026946821652198200634557949390156041169676682267913762445770818154710881816849220319801397106935512484546156140482105947741063843319743830440436371427483150659992841648653911315486032888148066295609131111705727516956554740117439812729993333911303872048084789344087184965000703113657537168114552186007127095687605117598006451672610165572516224943534619441452536023677984808462191944063649362059960890284655431731286826549088452758559341319319777748390432738953625030868317555329711576006451418118398667604831736050993573153610210456649388727605972885937060524580632949582777683427390882114042237332658140157578689197092514663303741478007212317098968629131156386670430652259303703056253874990425408926988029010863641299362040895131789079601649243059288959657492100844202056103804669461490164701779888593514347693122906174065585764610325631845366239221213573348845876774937879171384876990817985903352173415507662546485437539347833895389882826670642578268980111245023012570689425853107317478432971374264857426414784633534918204774900482278418795759610386421956846812006656441123366817987814484777867176323931698910486704128797104307537380604709178003491465743412949194891751759032063028859527414282175534851401402571669649399784162705104817127032804282842235734878901667614511854326932476130232354456054010113923754188198602306946844214403971344987214651029480042289619009121826497166720252355068874970681465299337793518074370939497214160904510977473317511166057178962052724574997446179234891430463488224406258036898033071415744161800269605822850136266384572586984867250822853697149423006450854698185083915228216510713855044394729880771558247212209541788036196976224952633410442112588780118047957876403080839287373305444097664778278030781129736516532291400568310459453714612950284638404312306207528247706230943843712605876377552014237977252142157360331504050484470383017813565171805748003489080439139877087326129829936880248906314205051012730721683823921265648342741850576557991050081856053694755580339798570008444527050447679009179171959103983194239571069683017069040978567327780447229050145464343816884321111027605987994039650467376356070892131206195239827323133728290627784497052515209785703977058048083318070059233813232637239528360384415736046403751047918199075680808560230133477854953148539905385902982623578014814771469427939187930033594303952709468755144858972566705989630992439194035191159842944227638548052767990982186717153570950449428128592447395972949904783033271356642159629680750995682516598696582037746905731027625779826479385620682583826536272674680368038298845512691459418758540242222208603145722463589137099766064112657010549286346779280992)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257530126738967899341624357,2535602259293131206185735328806,2468265072335000669,3855294611787322500,28558900489820572764194748761085061,301055737060873274921718919,2828570663970149512,2179001770663443881926211048622,295012731510465797989471407,295011255230437562432754864,2179001770368223919152820294834,637613710826493985860979184989807271701859820009592085,3603145811899356438,295005647204097169408267543,305893801522573226440398112,33207976830610420045091,567352831907111,39195907371,319167042423459685991585068,24795162540335207421229,29517817253581004346670,29517817271173190391087,29517817271175069603120,324003335781555780356019505,30108185121534821668146,3134852824983639348,3711348761659151670,3711348765417248056,26861305980577678693689,31583672463447323907386,31584104822205959607611,31584104822205691008316,340930363327552033328272701,32173968282603196323134,32174472690159508329791,353021097515452191935173952,26566410312165588342081,33650104160455031428418,33649960036470056162627,33650104151658132018500,43388579648772437710150,4143711926126646600,43978947499132458472778,3351060798986622284,4215751927441757518,4215778316257695056,120960507811153,129756600833362,129757137704275,402469848454484,411265941476693,398071264023894,411266478347607,402469310535000,411265403557209,27452034198080779261274,391706724319651455163307355,33650680691584670012764,31289353326164871091549,33650536567599693698398,33650680691583862576479,48110946184425621394785,48110946202019418051939,4143764709665117541,4143782301851161959,4143782303461774697,48701314078768254817643,4215848693592888685,191337842972014,200133935994223,200134472865136,472847183615345,481643276637554,468448598136179,472846644647284,481642737669493,235322603574646,52243088967314674128248,508035851195769,516831944217978,516832481088891,4215875087778289021,20771713134087215073809799312283008,2047375332365407694500056957029581749097858,4486062474086585731,30992789678531565876379095108883844,38223563444901229499783,3763488852275532137509664200072,2069153403604909313644324564816465576990089,295012731618618168333964682,2416739460830457272853517997452,2476177509891185314930331719059,2535609505025602480425011156373,2386981745581888718978416481690,2416732202847744546635873949084,27747505066844585657975389919942058,27747505070471363116819277444060587,19797870205724148533510801257305520,49017520290318493097999774412903930128315252884600389406102996,101211411925,104429884903,609134273762793,101557443197612856434628074,12488896484581893238355989401732141638922409451,89161413364885015033610982737504077838737636726259,2179000561737624267297036572149,1053715655224404656260171102906525287379524951521138170,90989227080956615411268460605901684534510002378239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 27214778349095186844425157571182505630720572781670676395296461568763011687885761886236264559977011513241340882608355623976867399321649134331389295979391218597588870200943540429267914891072274934211950827570662136501677062872662942129475431843520666667960614513519655264544144182177078080607345599442534043962928941782725026279062521294387539907852668419142458423351113323667040922978473590202712546372865305250836610061455963566938214950334442900562014896597556757567955104500535263969858095841669603491897622530139871891200702882251916068421790864641210956687752448301832680834735954874843391954739834892396378602353801702173439634390854181090325320452444183429940963300283481476284741076390460111485858725737647422950638462738773765345883063510984671997458129205581717797060155717476972633465786521701325061722436721353036504659564517439999897814759636602704905526927035211987771957905862593765266359504073883745913398830643656366022031415698679518549702937733715143674341951245643964707522099036316711269346030617639304721661950036758287685686172113872328324710772699699279397934767316600191219865944918901434227214344504980036030704713853573999378088335196247839567996021545810333924525595197809448161689065835897567456777127142464180152599798746423351644329403794354187418222385278753750735886324533798098564686503410054130567454838411505530579531849406146935018103561220924183553393506761223373965969964424417758727755343190611932328391951720100240740719977119431557334042328580022290211586978774360045937513198246206670160955671098023437111082128967012487115090744093463638591786217845338420552719580872406667498325105906885673049602315757667246515318250419787625784262995568558064958339589590090466956936438409149546420440135035506098764844953602300320184195919553595683223753413304055846273672869675029223171417606963896130385627022581802609862617071851485096567491241115702076899363690297171837658221296139743642834842820684296603660632044534280116201613574050251256069924042973698100334096389023822386143969006213950987845101240481220643195666642340287820576705710074573343296007535652588841423139695754982445127343104323355137160442027232326951619501631765913720652044649246439377523043175866207901399598567897898966883268314118912373293411836126643611012183676932052279943754091940978721576647576806778013561119900407495386671534993165114711472788208572944342706346630013525305585896619092499862540312260249859258755487343855423628483822761431746889076129675494298334704354980392025970965317620666244853450949816628479464999059948114292216984613913705350687132973368688282729510996091526372173301420756818872911804440145187086487767966715013805201604868959734682150817151403983709032271786956901778803997210807245365387423455533254911153409057691822995124506345303616484413369675159520787874957308941629174595729533191346138233601556700778511683240098050994486414912991048874854731032144946987983241245187461493699107581112627436891604154376002454372455264395502063970520637173758496437822679747616220532352105473082489419972001312832668335872828644105873183781663579965109432657637822039095994361452287583299938034913465718600173923299242806681209867989097605892736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [14720201490731832251157668634328625695224043013,2179007820014908451136674862606,123318403422882315544696338,37635699906033354151444,92082574870,20203696715578226576055978371225302,2416692306082340262381890442971,2466271571725911845520245135068,2466271564641497293737410828079,3773381483992414502928971339571,3050424501049752422387882792756,2466271564641623431916009690933,2466271564641497324523736405814,301058098604371898172446519,28558900489821458297997672529565496,301058541002038669656856388,1388517565720922941721298563271670229899079,28558900489821458297997672529565512,3763492480381030438512956446538,459410703171527897864083276,3763492480381300654490598872909,2069121502376488532259658396730630276781902,1125515574950397651098009421534073988658370132133549983,152215024104507052174380854883442562983,11374692338253528000999674354067571808320526257,10385851615283155049269660640614326,393640733710264,26947289294740845543651116604692407491386019445505312759962713603189413865,2416750341606096250388237948907,1128507634177183750741739691325607836508543430019651572,30506893365320402961618717065877493,50222920081732537910190412641117104513940014585999953119451134,20203667001391982674346471602001919]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2540220969950202454834232668559207046014527985194898164408476979415734805971539912501363133065435165947297892305572268609050387444717904285281195551490693541515376686369361194179390054709129864066620907311992926067145046201484200950971382340980769466783261050801753208138792327157054318346480446295678308057727478099312881733358218851424160565430382861687059321031978904296748693529355778122680129633129586264343388169917301934046574911427352018598330865900602982364496039921551817655932823093736218712352477990124585643361942710514907764055434094155854020503390559410342155738888169170756799880320537936957039816753241105243141838355971019282719133468435352132182178024876308486691336498834424998078944831825923140566141210024983826768021226826558936027692269025397814039077134557909237896805622006026655407007098981578122124295782292740548320222832565827690381828904663987320773230719530384668605978649340903116644851783316204548271401803877998376093470111274192855590903153527531351592098855036363706590902462051654139371433871375288677979736413975340777970677524047117746370551023954493415077809778256469155052998464195303456166766311153113616489764566703036852901835463534303807567090243436086722936492267963405521600835767326231954544600369786689510848293308880024013217328571579677737064374777946549131711684180531225021411873226321060476142690692462429080621116816586313719016024366019480954937090866496981856722223052740701620365197580721012413903608925822133295967138910620867351796910201868876778520924885270716098985189314787954781699892974700740759609210153056358810193175222469954929978190131569989352811592689229089804239145385447972020059233463508496975820773724073492734006886776958466061872698494654574729429958585358130339453011374319145236976491121692660270573665683736082663100316744988759728787788238482459319342786333341816075556183691237632386265425445196862151063625904250506384101205994543044788839919316625267356439451841055853562413851653936995517003198852639331876910807744592733399551763914042648823599513606034792284930693558614121824886336978904284717538935220256168373440255977872481156492234824408961197430214467944259684397314444662570721476279433047797553803315875875235307541293645587613250517593941366373604093617760990474545240925329028469259658589458502058025287833854636220384922580975443765766627658075210749862905002813701482776119007236060175362595194630925864964221962739929714441665091125932273356193639832168112661278343393480794322329504075657789015770371142942633688137732340044609798095058312653739689628227967144456065435231264509072205925889944376773808471981141706185631244384368328525178165346145404873157201582543721525046857389286767458618957588471820042373568490006439197074482892499566949864458258429352055075482509452694575667052343129570817105211707701038766480080053809116562967883339068248793424676987470151887070696473)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [547623098325007,218002235469401622465695805461166823443,4060598090105047969224826230804,3981650504696469668,275160580959274943604685319674409392294,2476113429001218344078231378172,251482546378110312668207357,28558900526089675608296515823442174,272039746142385536235870477,113023686926,3496097431305398786334775843087,26615735857470217368373908220725567459778474271611784911420824641648695569,468448596138258,2846466286233032980,94766930197,8608964318364792093695503382267157236914362654,9087618921352024811394728581339448,1137534236876143166746162554587711680593435369649477957,696982703574227489305465317472948042209609,1388496958548881500465190639003944322734413,20771653702083816029053481523878222,3289464025236919622027724194908741148850832451843172235131950702434768,2069121502376488532262019579972065099389402,9679683183549491135212634941420743557280864737,19878910733006927731404794047666664,101553901350693110162790889,13737890662200313272906749523541115590641064426,221656819599683539872193897839001396485391323937605369017992682160437464734207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 615283502897119404484400688111965894701625448060420391035899894657463449131648171105101014535660106745588886795783440282344001008720480544059997184588944476194120767483528567251718034199240576462360962889271383716804880215282019581427519946278746243140946002216213531403132269149050805990398550267403172048937510320995750773034324945382822880663053713334433609462477043362311897924413677262924698577191271197302361324677675427690228150483981130203365377294298800722640252863308187321113968055196683022235674496817406867772365307900335642299145847488391959526611467307627170625921599473017665991934864815467841062882712875817159400548795039782014803021355358231337954485623700242308769482594990985445474804400810930610715260334026726212100579189356730487866162168262891906390078650005914650392993918342076373445648162276427825895926243004746631534197048708894689953557038633228877743363294621294624117203021127425469518290354969254689165841956030378426967002814920524953295838846107678306546303069513425528249692615107385178426971422699611149613258176195850472289974621817905103341096689716018016787227083622372739051325839936006928808501176595748034986503928324928957485223653566448187940152401280682008269023582440301305119077216050684922752579896089504522593158475778692202048040174343911005332397393210080018853939581916118029075877321243321775336920773584897611760725659651722590137324571660408789037277910270362073607197557519720141287744965554655576330316982694981302524138990792983092644055565062714213849487166693790218657528814677916373474192841130172945752560964592039034858598101437466852343199361855920112264696468652428798251517582615993423257638083633510434031689571180496923658416496004048184024886164119515218751655473310790433973260852727979247442542065745630939477141352255681770129265092387867907590847756533760526104526990228282626023391597252751759882060497493437493999200202813799338863580799958804425605517716937423883795711871997786744867022419898973240751250994669382338718997532997496218420973417870401953490527591790723260867581121681578438727575598930787325517895750198518497829575919542620242717576700092960196062659869832077466535877364157296719402183461526629875027976001007125739319770369554545841050018889645230215091479552702268451455063081222167506530937266299268769649718970869812870217465243890523364541036276003562070778466427149429747815300642074784987966207136133937723245203811421396291287627543949871552996954173202852695952704984547942805026961779413086063317722493960616440921302505736254650806969917970581288834574051294586320363900219124701190787583071299788897877130082260288923466589787291434329423820768933979133810892834348093979342183487859462983620586218363006170710482656425551260244939661296378094919713904719471588304680132886589367225344901412804514845462282623066245511393175823964133757163213706239477)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20284846161028591721209543445682714,4219006047621419924979259284006,4248716608564269051576838265383,3405101791461775916,4233764126655847157,4630230433353636598,350531844541567078348354292346206667100832293222392437310252030878,297428516934245611226209183,295010370129103360006691769,3733781915305984529824146791354,24297018684409232762399922773791805965433177508877574335500268593979235264,20771713134087215127826616226356161,309521907705489559727774658,110339333065,110874172362,24297018659726664402581832141467268227072919934136536350996570643750099916,890609250474958,102284237775,24297018659727066235172611504453040652530214962406954653344320161709464535,2505892906537799543916030499801,2337513710559841927693408279516,221656819073946475294397916803768968850943024005349692353146559628195421133790,114634300383,49820572500606946141015398403361924548514487422669877196102635,3309224695988694315020209503240619117234514961018491006837872229308287118576393383199168822600554252929257963311685525184489545239905937238012752953268368743423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16950805923795595696427546382830420414807233003651115432402939678664537358356686196293111285816879914442899299038881146026563481054199208391324608927756861498250521443521894205961516478445685563868344815093347878298854392841926455819305186808915352576639526346243625516330514244218489447569036814062090549513578594146131946132913640152684949395172530080671706529876022006719632878649809135219537945662620964102092470253286845420722455039293396693565315592095112015449553888411185316496154706094027863895822059916009162192112441538168430891069908172134497990655793782623127090793413912169230496845287190535894124018530499354702838717677178514760477224984080779867307100318552985542567927799587430074764854917729889601569732873593094064752622387860254007043611233172991844427667903459334386873308492938769430096106711359057708045847566785852850602918359378069751089918973263042715030228788540817753731217728684873202944143204561583602339907469872555873829887466526522477696806999414651206389307528186525372927244228978428018178785860107800019747531553463666553338380609709421754394466104309237879457045327096537401878362817168553879258315959449964168566913727309877748604264261908721111927992120516245290075530275350025947588553227666937604773240730647217787555442305222719256094328189721271051968926831855761897354157201761062747940639372447021199488835526170643420856295819605828458820052236195137758821199453391707854596212683682551881835066432386986293469857873927099905654807257955093615801271416006812503238086090587375408005797174251917633512188285991510838414642437023863742722834170715844445366642934728543486156106997267196369217834341945934785040576950242049994924874998634099719346657846324232678550235742144775101248154321991377624431395327036451037337205825149904152033197378688471324236421963422732571840374776454166749275093900034604331634393493363404096212838680356526082892594008096935711240538728855809776895333867442639214897228286138073312426499240839596882803791002387548008300426378145725413771910969484361270029281143890576459688140853104024658596329013241029342566456267747045857827765021705438409346863996176155723534920487170194434242478847013026100838619698209471455606156580811980532606659979158760094753156078450751638506226168167630342476853190590613357542110809121636562268128435417518234755648742422073654069087336085623577782666260829355469363971299112627700322398457619089716930314450090951100832897569924246776196021018643523605867998906252435932608571228698523673379913899345791122720894113596602715083554454306029819291551287259914863570712404674354464294519911366125948272287654071262921737608430241621662404047303200519538119964858397283130705793349934827449563059335757622456553717345426173507378470677537692215209538778655733826946220029829854071601782185429496113700165959118251121252399184722347738798256)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522350427347328759077917,112487013482,115168025707,101209381996,309517775202462680950512749,37783526058004213341324,114095856781,3733752899757895970849162534031,85080409446555293239122726224929234064,85080409416844732296273599627350252689,112486947993,3733781919438559667069225147547,169494257635361510844028435956245077224,277818063226805817298431785350772956407,3050424506805154587783772380408,3773381491076774974126438882560,231612119709788863677863683803704973641841287559651216630549708604044265037083,26612432974071876165585884099517730,3535711512562530955135843835181,2416692303573204730794384956719,20771693319789193640304440762834367,2535592584787088904005767175616,261155133526665655663467969,95841590723,237277583079404843588110059891242180041,113021459914,102284041675,696981373615926288814909220071280999538129,309522350427347328489659858,3783299521305122741461758975443,2047375331797450693488095628601432407678421,2416724951801295813707712208344,111949290969,396609386889904897883028956127258706210879257141494461918788099546,696978713942792046971073328147257774087643,275167477691614204853775309866681638371,7109646766297022536467501169652798797861553349510401732866704228391640278369108635422063463931391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 835251254882214928692755703300760982910165250132270111964696860532937066651900428622311354218436784369919211658142895797353354735198122441899154339762034089904203822781961498096466730532066885266450986749421775100132042227090208737270835869129325334001224329175147674705268693585028328953225126057744273314471544820107013629951112277662092298998431934793479591919670846178151240776811888061086423408074499824008737062298058271310922539365602910074874804312022537006639655431366852607651957833930361224453659409357354925325777404639941085214963170876185789983146038157994499111500050877170923964181572936748685548150775813529467477074682471818881437959735895397360513843954401300088292446413323185711283046431696974300324691992737941594705086898071157462591604164658052106215804684807257202383599878382435060654840579561307550515518987484209140040279303459433055538751343877123947747782046241262522656870871305180695925020395009322383320523758255459210895122765172640868758579429480036654142290408932660949478361014734750510611095806838085394259944114788369804907144985494263750840111113347979741552863039015039801189525389757915410533201986753927128198727514392976051816667731533259335468634649498580786646955740057278260110827805575381750753084641183757705341398932900352962203051412442499418064552361443335353817157695518929122594809480353302957260224329802881445253703787395711203540683775418125729078318171844864291168699703359210022054399173844491196769988823388291150427746803890372471401565568217989972210655563257252270396451958260827771101910941074667364389331209976490159417285889483193929734507852442969608999723486320008397057554920820609425977505982995507528465456030100902468297883487336663670918951406926980674114147885252484809877364797817149786441070077759351327383647785350866942777167263485273736395395300289050291032975201775374316771054474769956610222444441247316346051441827778998293056974522214754492502584945349253821399026400678623978517864339580645323432007131353075414108270030465178761359841908352362670269819605525846486076853360745577225905674231208934289462238264791138145077372979620238647876118523653065934691971211710214017117152048348420596081271343549613949759869181789903059600311764616439723294820941920572606975223410312658385650605154455750523086009264421073927187869065913834303693966392968777917864849893718241745112232908632925479681042494510163280541555263905745888128623406744790162874528059783849443908590870722069762242540784949121770320339391292747220151874169077911045009103028669189220652330503424800057482166163750255500377175436271904970589467422658116256699649179686589971050327842184060919347318826279810944647658400324247604556932644883079139417280234075391358544897306802302115551411390240965683534516769926689219595740131182492959629469543206935522969709626665196127096543872785609329096831420811005491307966239304)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [167502200840368185860295686196086316743,233964330687431858985564340726730333905,42788575494241723681383130937234510039913523801714851773325059,2466273990020326953752115191568,298635670749404501880971025,3083048529988687057898984185770714755973606425040623684081799431279022906469162802,20771653708129330552812377542401843,268413411711560619584593726,302259202013680962824380223,25256333554952122690756952320805677688676078001963790138550829149133315304000078651269,308312096280054001072414602,2139414292858685480646556491671,147559967137095173201442305608042389401,1911588588438081488895001272229,33650194232446772453286,14814540134093923707407747290978930659709572785589949343174187065788775698359428489131,281628354733247403803245504626023270739064593857086702406163624995801595470709967465863007775199440134340800419591380915433414619,3289478839198462001976083132402327527862027352217195793027711506554866,646597563576939567244064424591787257884204039175151610,9902707023593410633371308486684000307936993279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 337580841465611158272036811584601167733350202462711668339876883481229983407873348545967003378826104561946678720081455356717783338288657084174287723183676228012943399003342824320500327598524222263754236102748859087442179406340348704595504105561244528839165166748573628945935387004732198561786240003913365592602756884869204560913744456641614437288090892736981032927693619048703037495806719411596091783452544524499804505972146419853308981038578637686465138249219535294107078707040575803772541161587753299444444315713284811154251813603591688531833446645312339011042864284178920291593802549290126277702228185816167099692890051433686286820895555046549054550091414067613487817756974557290362616884714819188084666119372227631958742095065830861865762604250075367814992554065259803331147088244091429836910051903011005519498695694293326436932546597877800486610370784935432501000362035524603907473751644583772259813704322714223288014869949230074827828009085028597438753127807150419601075454085293464865553481488067723959984833445432946918749544936457614523509768344105271382123332582114516292974644469499756405928685094059545794951334003183529643015595736654149971457170601190031899333745588883129474819766953047359652204205821071920755293991162782504664491021983758541196703816155352475014304458200366942245742210830631509213396520103924475944329891509315463308203725342114655493036991063763505656075150654936767056148852655538570662944671602611572295340473949032378645565548297014251736455285311083429232696496007746285101399498829293511639406050594125932191909861276537106386173176884787300673863534909010273939410924907822840400653690023808462319524526173531594264605797514314078801851328747453696589916797160925126596520772442274189735811460257501359083337078899520459364162315937470885710124369489726742075008359586044544664575932778253029971143591075686025705474840927326669976529675620422165511197490779460943545227834086916005594734287155309785277445137737762485377500994773434729723902924783943901067838257881940097516848330404984742469930822753014356129155254811385855032327009166900740677402727501483582326651598391503632035608941101067682181329147900298680194971665823126583075420753861450765175724644082759922205687972089088369395169555735448056615923032197623251578942114713429019648998581207550615729039603161663515523130182196114255907555872483958873393076198017127557604806144192404434186736303791896187584368687565893680931566871454907164432325235231799319798141668190847512470596329040119204039059102731040320728452669466965248240427323365017055244513332018245498320872725738347288904814355616057879777151675879599795594453497291543131994140733601299660358500241898920558624808310052930921462401961552119976863741026019116907502792329633557079118526224485765256668244392487209788731627807760623584122150116022290558559548255557390040)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2139403405146746744934171713608,3083076573937438993984316246040778179465905472031594939841760409319108796117065902,301051014243997462827770031,253898207106931418862277404904256020660,28640030164507824100883262135345341,36750112053307322605759,295011697808224134318661824,2179001774795568617424694124737,20762974029465837702807109372654894994801322952384551205962042176455483591,308312834257920928134242505,3763492480381408787072151331019,301051014243997454774673612,15543196623104456148915644604727365846124726397408291068767399066490311783767664402644,110876401877,92084543703,113022509272,110338547929,3909566521305735386,3441099793833664731,3909566521306521820,94768898269,3333000191993848032,4558164037853520097,115169992930,91546624227,111948767460,101211349221,309521021829358088429117670,2900667845796962535,261157642067684695001964782,279293744178296237845061878,111947718903,115708043512,3441099793833468154,543216461881595,268413411711560621195206909,413470488450011326327759105,538817878434051,538809288499460,114634432773,3367343204000553657863777165575,4053725690921361674,101210300683,2139419128709628192471013138702,3733769825604958437173826887951,3367337156567550485514051789073,2466237717226872897385677889815,2828601454055203096,2079929089491877701312470163739,278081423725371495029711134,393664624468255,3367337155829644656380692013344,372358007887384040822153506,411048357058066173695500580,2047372673909416101696358834950747172675879,3477168178373075240,3477168178370847017,4630195248981483818,115170386220,3981650504697389357,4053699299419365681,110873256242,305885389230775280165593396,3733781915305984538622387298613,18554916981897254793004451798469615983517802806,309521760131528172884664631,2386991418316611182935186612537,547622561390911,4053730104537194817,2525703575124884535462131933506,295009779743183624014012739,102285091140,309521021829358072054554951,253898207106860092090805680271099797832,308309292032646041167405386,393664624664907,516230216621349077870453070,696978714916476474264982386933970236350801,268405146561409287078224210,327668424646996,249915715753162150311537458599251681622,111409930583,3387273555357886358417650164056,305885979526554850129715545,2535602258555117275268959969626,2535602259293131199588933607771,696978713618263565611306898575336460132704,309522350427347330101256545,658851136975565636971691910924628455465326,116242686319,113020543344,3763492480381246611295070232945,15659604967093457588579049094685043,301058836167914263832043892,301051014117890070554485109,301051013685478532941750647,229719520333741153487626616,2466273990020489103136084238714,15659604969511309119721916924141947,3733733552221550857218802983292,295010370147111160102134153,2188929472002876404135522214283,658849143133859179823835915022408790712719,28558900526089675608296515823444368,37783417958417406108050,146890079326416481350818090228814717333,301054408534926234663264663,2466248598445738116050577990041,3855518929074495900,4125695326173929886,3367302095947641991225313730975,3723878398533872664338930377121,22717170371062338806881139238248866,4017683700299800995,3260977809439728038,309521760131561166825890216,2505891698054629703074910249389,115708174766,261158970269176840963727791,170161387157154585189711884206973067696,2476164204180790063686679863729,2060181287704392399250813886900,2535573240645719407059767665077,305894982168248144163709366,229723652836803212342010295,2228553230421985696149980946876,2505848169197843091267099697598,538817876074943,15659604969511309263837104999997890,696978712888096815043700384670390925533635,85080409377229438570808282338099339717,3387150241382492785279350120902,4486062470865822151,551988664082889,305886717450398385488667083,34399838300349620723728113476444623,272040189260608449105830352,4630248025539617233,2047364698541441415170712255066095569478099,205376111140952779020607747143664017881,35274390528624593084890,85080409565408419409273415886410097115,3723878398533872664343494795740,3723869935315049426208776004062,111411503583,3773395996563116707419159273952,276875892503038181134442977,16815404409903687393688016553646282997443994088,464033369694697,4129922732009881355036944900586,32470161110855148249579,3367343204000643734258934489581,2466237714718043645774659854830,3525793482629348993020049105391,461828554846755164491031024,3763492480380868238557358760435,464033369760244,261150115777978264850506230,227301668694507496554766839,301058098532389076026008057,305890112173789270858408442,253902021276796855387791867,2178967920740494672309856379388,1851340786573205404646491160347910930571774,2139393737282090797440181084671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 155136700945410316169861282554179117524431148796555971252408734166087042803373757708480442969961873088183494636273633993885591998500906062844402089897128305907709715298205985768512975772506150581829408917583563688197215770820198478232685285705131312901483527823544847369912310626231288153575017103867570045690983965653369616558954517443622731957494103146958305800644391204092523568887706096538103724324839138346663608218716106792835660474866789184917393826404697648275754230023155613109863410887634078705950680340748105081918784845116549845773680972827781179699806662153957978046503401266675433817446456424851881251037954966615064123680184160061853612532373424855387503872828240354322758816588907311567173732920527350917923022745400444139998332445081437819750186916585726932730031266732238931545740333350316492630083147374197228305430329549051777183243190926724472991780769064508568558228852335082712158235443914228257133177650848433609068780243747818383527763991174763588185335270743671269201808640492349486049049026329534798845714487348431176000804949468272530194185678558487470629539268399068151588537584806451325145835311855136599641608364997160035563192197991005619113230487488358177397675208551175527414752288680366670347839481800323163101454475440875786834009716110422544416595541604413949697250440795536019757744287912730979712128574694800201206980427886258847785551899745311100953767268445184380414849063975733100151007164860853629543651543123134685784031447460121382445336995088522265077926355550526429296048811696066990773331895858284634514004335868978817744064944748623830155967283998617248553500035270017783270690692606848922415692407035017463515605106431028864769406962791454550191608408319852697882482539872434731172048383086729951888294461315719500794528782401700709264637091107402759274803457290704703993290381050824380824843940255306047633428577595800647838064948595850655416018292479334460508283755046637125023493314408223633582443067603412767566725904700566821847058481124917283597048002656217892086823739381132494889300864226811134927830662917922851723068237855908141475911848891770873946641103589861771932746719919394370535740516281621038117304244322458749676369271850237606269167882688781872400737925117400667673860059127553136561730938405447066865498004409285397926183171552610880864845033450326664749923762195960603674815761035435202506857899306383068031859540069653973259280352471825078891137953769431373307243394570363885547778390237937326989328713420707638438306937600969117878938835018359594744179862474431379436745028807077208545138325747632715881840204208987597876997900665734064514476302623880726032931742616163334841854289386057016036529153679201690577707761125079376255234853909469635901295232118991026684162213131381482068289874453528490539910329364249324024206633048866797129232452600610942156296509225851771232107472273954588087170352042352295304248456655780579723378783097962662783302111882616590592877538542413522879671291843309439332276188556645450248224722313478288262633297315633165442165621734700272518459337118573156473767159172876395544325993611107706103641097688869806553054211565762875958091064901255445171062709382070558666095139037397787759469055730300002682471195790363054261938335152147982789148008166840214046301395651719198760012579488707641972975295122864167760171371086944754278636712989229348622905558511372836272354162196768701416638397532204490902464216993616759616)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2228553227175755047148752347648,168165922382542031209002784850960851473,92083495443,3377240671420984715371491238421,4485992089236021782,301058098586432271553438235,165507141783267514213567019254441714208,165506411458017094789034281427580101155,4630230441943573028,3763604910925408731990448579109,2525669720921750189614031708710,8609116764865172951459555762766826943852716590,3981527350535791151,102823141936,168167706273830821572112055185643938358,508976661703661302822216248,628619994813569410913279514215174440094128969337676347,85080734143377154207030551772196119102,295012731600610368238527040,277818063068330149456789276096889233987,4228943418449380394298445013573,2047282288190812301547500559860902143992390,241813648884704646470443592,276875892503018377040208458,2069121502376488532259658396730630276260427,2900654636356608589,696978714916545807370400921198742957761104,22717170368644487167638683527586386,3723878398533908695342758240851,308313424697861878548537940,309521317409670403855229525,3369037809536082518,309518217924320462598316634,3109892780192054758674024440411,170161711527160271948743985524848075358,3909592909584802399,32470161148255189770850,37783490024808610931300,2535607091159018465829089354344,4486128434318418538,3763492480381300687475947512428,3723878398533872721521858093677,33798488866542830002804,19960208737324494452344765805175415,2387020436816935488611519832697,5885456414713423216697465503677988405023490292771730629253,257530865419563517665387154,1393964077190173596047091837218573157540501,291385068013400438760284822,85080896432399607344244718279998710424,2535609509748473419240485954202,3367337155829698741366789120667,2535609509748473419229479871133,37635573774458804380319,251480184870609704674927269,37635663831053085713062,20771713134087215055784415351218857,227318677565578017557153854616320647852,302259497341747723753038509,2900667843649479343,3098698659208012464,37340551996411657495219,301058541002001273374515922,51428270743479997838819843187676236007865879743506146632540894,35274444571820121531103,305890847160848200053203682,82955772643,58490900147502390790198005455852806885,3367453216250228667713392878310,208698694095027766174269825506937119574,6277847120962875655219191857390331363529418504176117883746,3723878398533818651938318459748,763347065630008483196929464869096269256593120294740959,305890848944425402276652003,102822355940,696982703330798934589699265315005591987174,11285532918920581723215765272898383817645663227,305894982150216148364567549,128159419940173977735013374,4558128864216097791]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2586403203645452683016054193818639103467359055988647586033317706820549444535434085852584221710936727754837579791841431397285086418263693540385164620005068939069146965547849598193900858832380422698867358632704146538073691580199819551898270572384590877721554125066277976457519620105114027407532984944921521865442021785390580539377620643891890861297262337756902518004007617879957476807608734169496533659349137195038956121307518215072378634062663394764419190542095784927533251302070726610837464246451118938979996688397393264281559120351102253189057027666746229250408084773405049424878607801853459412655138523131394382248014046215177101303630075250809817492971297052385086611855474914841538211874976681224609686395276533324720560099627207640984946713012070936988767467089600898616690503177087196810561676754644552503591181686702076987571356332540061795087731052822044063867640209381028203464527706753050391090269070586581524812416509398329830035987269148108203552717931991945973334238791358511965798098500765810852422893817015290719386330887899720620435977669393673287021269934434388897976354631871752943250262333052365488881715999055327721889670309498622001715833686291802977456442931003273656908144702680275037543387650109177667510348827090240386795847829426085904105893694776493020503953038976729299236593533642569287239401717043507776164668219313548757748306083945156786668169212807353870251520320911925961021339842878644609437239648125173133492539395916032750194319350912297917907024737315071994307159908947681632228611170068857029429868527500147897872176693212415143280080846772125188363135975944045049834420862735054557022225122025985602523486926309468925644078212780143936898016036110475439255425867191890861024847581299171484419627365616611317284760733337655422177529201117346448890879163830642429266430337419690558849611619414573653255632562918535470531463778258591545753012519094418221889583249507432430183944958219180293451580013949634043308236170940104834160376346311045103169863756385692597065975649274032763541089474983240265025052110954206074476779783378127222795788973457676067906003126734319746683303485488457024241098182762416678226981375280775487436066102706230301888541815297501950362412963645402510983215542102322253440924300105049955869120783917713618849763814103167246642395227705173816585455518276116218133141273840585703544580024318643266100177784984179014615991736349005848105379444158920127673508603486776906042312206401778324867540888229524167419422325973989468692012768286480037927721694232791532860478976967025002774348523011491626523817980131383712186149142426828773666759773282393595290207062547905625572714863838606727247707635148666100028424990218582463444940524432957395729297245651450993067197770503242022009850192750260523144875720380808625312321166802010386155994048515986234145652750518563759361062278108593658127917272983901061741219898745901342421835946547622769629910867233018770213047027490233155201991946331395436971461035111505851114786133744416445636146762154891437752822762476885473892851326846076553309177429617806964671041043699788148060248933346027691054384)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15165884363526664913933218418854405305583412227,3367308141019678125708655862788,114096776264,2436534410725430145578361463881,253898207106860092090805680269757621332,233954513109755637540777629268199646293,1143497889088565393482041514176965710650688576665822295,6204251408000324397819434540088873963841783298061612491888,757354908203175513637917530685531664127978906586719358,6204251407998584809020867955858217002325504147354171614359,3729330174547207320,170161711725259698357772349279891399912,472846642586857,225993748123297664182642430146966594800,4269801720039974130,1916598574063458259509621684160089956558072,2535602258996902140193845060859,4558164054496519420,20771653705711036570010122649642240,4486062439458415873,15165900697084577683212991300057834766845224198,6204251407998584809004914542610920870759607316790482183526,20528264790460131840080213330142569,27941464329182333149525312488578201905332543474377095903794988977293272575]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 491003782371362245995048836909964277179650634295794272628619409254078605148089309836996539472388622890614007469271553408484116779647285755021014357887565003491988078801357777330464094177446337588569008834279898236983241625513381059203048227828656445529451899522751813502452451242879889194670095238800189893964381128865393090814470638882892842901448730431479056582911637468124075236050113834711364845118808711361391498956598562120396525683579948793786592190003393992927521290845874960751507354820122869077943017816881543892959058608024654351516644032303417676734565171567642829912111971046876131722491475393856355443104064228775057759377245880400044643214942980556839959167085129419505710967522947471663347517745487077425492865107534618749394493600116376627850037444591654124662164040098113086193730811641610485275588532818197158488638577951100560557535510559938864534526937938392442590957151520776099268003414194450598695203223967138618044177510068107292300152644880372296664438201726138315117681354325084810250395138122466678660278182557203731806005764876257395058312363829041178005163654077418647777503184897357875867656034153446192942614550877702761552978609429256946213055572255445502264898897538408427456667007576970839792258086143490443504629386820702772808104348875506078076667966946897913387935507333923140538998316120096052522966764510093615048904837420634089999778620753916019222438207162807896155030450296885322882401033018781629913553772696413268896769026875613045129100528503988913474043180216712497711386293554589553721194399077448790616608681864071798728004522420100224132495655847714689930097720936765932307648703752670839496732251802574054812163087510350578594490217559925621629675007369303444512980802619975817832249610231147091375822185161443792072054955152775380423000933789194845881667291564738687504695660414480567119396518229673515574079111157476012254414939155025358540945580268466202445958723315184097124067201704655193465613938693795282630561991978390432948650391284279391290156250058544943072101311974765463908263209769642148379876112257759983033331017877765947309659885193066401709149839889932477941710423082240155260509099279042809765311876658041533104557034969384062427823922291892474206352770235417159516880445964909844474000145920055859646063047529987332982055913375711687570597892612667403041528456947055530788846706596159811881418186113203560894245099466061086419419430755912650224047913467124380019634490351584991636022708092111669002674070610891910707416193447630328058973017004343017257216727264849195511228718835390503757298689020451007325913750871756287684300236572812802686758225985715155587699738899025124099544746088939734912308323808349732523186348527185082453580562147691674150686240284741168214834202238293166503174837611101851492885233119805805090461207813176584628532643582163307998333341068087983863368702)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2476109802223759482598521218577,20771653708129330787032541903136362,22717170354137377332263135310554731,301058983327531287866418797,27747594227541633876106269963265646,1393964741804221002479084519859043618006642,115706865271,3050424506805154581182138689144,3387157494051966750919270114937,3152895787706754683,302259497341747719458072188,6204251407998584808982982118401381052868674607452808193663,58441194949686898075264,512428528084611,163513948826715592325604758328233830024,2535609513438380744113234323084,85080409446566175637804836508893456015,4594223630059447953,3451289536271081566087060105274387728937613185291398382175064770913938,28559821554692257059485352786372244,27747218134252147844758,3387150244924393752633693906584,265991427100954327112656538,2228558057861086761056303720091,52243088962916358268572,3723995678507222218809292891810,2079954478262363281442927650467,3723878399419406515649801627300,261155133526670056931206832,3733781919438559667073520117425,403193816899512793454501486281000170188648950969249710480799737632,85080409416835059856608916077070034721,3477168185889269538,696981374102783347463882910898697907349286,2179007819424666690570567657255,3050428136091370625695794997032,502932032605588156948686633,85080409278156758284847949072724272939,85080409446555289696609179166680164140,2864621454982063917,1388501613280131897312077593726989168682814,85080734133502651802055275002784917312,5709649635920062280552764076766525960737662789,30830530399284500837738250574931782,313126546044700558807410506,120903798879048162997315403,10151633632257964753967335595082892006427267026009473558355,151279871043618473493724145106590477321612292138842,85080409327713050205361769213288130397,2535609513438380735317409572748,295012731618618159744034701,419654487050187746761391070629758564890804768386219533394965342097,20771713134086034446171294494173075,3377255186353266526451082471317,2535609513881156660471224084377,35274444560822589335451,3723878398533872664346716022684,309520579431803472500271006,3260969004756772767,37635663806857926158241,6277865081356184566142751337950961747344009166211897370539,20771713134083672740419935598290864,2228553225847157128276899801009,2228553225847193157073919125427,1388501613280131897320932553352704697345978,2535592584787088904004961871803,26947451087342188430002920065388031016497819485486391321662094760634394562,275160580959274943604685319674408871876,20771713129248412454085742837114822,2525686645587860679074663114698,1393966071437825365387176421834016080832469,308311358410295443220342742,27585225991437814779633172836820951,35569538438201992587226,37635880019229707380700,4594197233455867872,309522645683371894986713058,58441194852920746944483,696981371668616879535610481117577068816363,2535609512847940792173610346478,3773381483992360453135567300591,37635699906023689299953,120899075936034172304500724,22717160465124173262914251028998134,28883300214535773545686455465158647,3367337157157936372267916503032,294999742732520198994536444,370281917947681127654624985112145955005719890063736914977359308798,295012141214655439283824639]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 19320901612538493489623805909454390181099806810565999917638351427318759693354968732888921429076625520250353930175067884121472197057297451715900061789449696151773483659232812499008076967651276620307919177293047821158205662193209163287312809130857310670369589762661150987570790187714721224558131120397120312036295683473846228452169762096976672216860857371982131091239499737436894140643721128570650712101496384781724449990431981150341316636003478855439805112139586544089929435373086850341969391285635830266095730133948332137296306660345938504209723394810352032502773599698064755184619990954478186768837357485524969749125206442308284652969457507126164328083140358691389048025299821028225065389066773895537483317840751319486560222650340948720732958438055290973568573697195885603276046990689391076819518319708859143146114079949989696580496124414236043947553030465932424827837365391355633878461968327292603255426270399487846976184614917468132892202509914181873410384452458400864259026666469784991917323914940106827525898411228647082437668483146183229845816483628813242363238231179377082442471475271258562042764196815912990193827445251244709178015440889746876539652441314212541684264833324683921660214619435114721021927587850159369708596932248202734438965546967054918835346511589224897799341884589996389474996271943625919068501865203342394592684535020238346732958592473980208313645047219023119473112061269590547623668876920253478051347791721073491537862823193980681173878460239075743034145559147895549199908556730556444275486798838542528671500430573435014509543699789032786872097159543073174566274321577927196101487996954058980161599837239368131256088893177917564424350423878327998797496656280706623765285767430577702947810689859663144006409303278291864068789346360473465184260857016720182750998915006271611444938753551027082645026067253788008271522831814056456047988334587083607341517988395968450198974126828310898654713027369953132717667941876684625648733227595139153002503805176930567892388536203032281257131959607869537453126487378557072433778227337592222173140455545202379022237970976985099012944100287165995561097721509888195209505107065721172422795693565608232071309715855634835631563758703680359369580556683676655913601396618643042064146468958811946386792248970536911359552522180793523206716442487347071636313363756004065290010758608924900346685782724697457319260684883361828083890851249180726813462637831026599930148666157394360352278739967699525958083982930179891372548353894703441679239311492712411916670786219210458251774974130840677497878714015764092534035690819294046742933000613892183684356080476121324674398146204740869378760252269870429477697335802539086386442371196784070374111977614540031959618651558328562904399259347456277584267446285135887706734649638224433285720777686027253221036057750927045811995741132763296587407655007988632059011085617534956439018898629790961042558986875718812266184587040356995047032575056973656192951476288273726942978918890260260415796683050247844018976498856880523467185441671439500716270987155601323092641194420394321282380680287865839637341345300129778173)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [295012731618552189046368256,26713858069393738999811,2254113484646190218856530814700524784461834,130939343416618824950044408346765568011,308309292032646025866487821,3621195402294601742,327668424517648,261151591571659518334740497,29856974738309073029393002677151765,538787542870039,20690543876752105810274801710049305,36602664210315654473755,3050424501049752422387882272797,265987294813891301225670686,15254164748946138554231537517635623,2047343430893508856515712272018072604026922,204710523310068134973398582521862105133,332092512806959,272040188702045547884980272,10385792154261403776670171677894706,169496123933995178130812131365122746431,35569466310229545756736,30506893262560675186602127021320257,30506893262560675186564740404750403,9679220397536312097135554548405518147987613764,464029343230021,464016995133510,36011575443127452575817,295006827147071980487452747,3909313615108515918,3909335605877942353,3909313611885717588,295010368921859365391837271,3909388382436468826,3909388382434502749,3909388385120888928,3909335605878335587,4017487970317314149,4017421996933458024,2720464469087758443,543190959204461,3909313615106943087,3909335605876369522,3549129003306854516,30108635455094245337206,30108635386924524415097,376348697252125282969011221499142657226363286293352583458278133165191103686780,3693384928871458942,327677014583424,3261533665542217179735514631751822620423146612561507952771,538792912627845,538787543918727,464029343164552,538793987549321,4197618765568026764,2416732202847744535641564784783,4197618765567109266,3909388381899204755,3909388382436075669,3909388378676406423,295010370038993982719666328,261158675986180504375535769,309521317409705596817254554,538793986893980,3549056431244454047,4269685152475916450,538792913152164,4269863279803902118,4269929250501568680,4269685155698976939,2416724942208124122881864771759,4197601170159839410,19797929617176841428231210399312053,4197618762345883832,253900693057180352771139769,551988125051067,309521021829217316309444798,309521021829358071515523263,20284846005062992234076530401061058,393660598134979,2792522055609624773,3404848873453004999,3404862071351158986,26861179837974454249677,26861179837989486635217,26861179837989486831828,340889142700245,2792563859868559574,464034445011159,2720464469087955161,2720363298985617628,297428516934245598341310685,3188794843964254431,1822441184408178196353467164898,3404994014356580581,4629973125887437032,3404994014357367019,4629964329794414830,4629973128034920688,227298716170479831587105012,2900529283439929591,2900529283439536378,2900529283439995133,4630107279459363070,2900458905568946433,2900458905568553219,1584749446703605406305039689991,2900458905031944458,3332927624225499404,3332804475701963021,3404862067592538383,3188689285478361361,2436561009454662877050690349331,3404862069740022038,3333066162691516696,2416674169685748197033971165467,3333066177724295453,3333066162690599199,3332927624226416930,220749432961291041791451524378479775789964064518719154206447742132788214016296,26612115992504192394536138495109418,7181536916689012798991107872011046213898774828,3441027209422121261,4629977526081431856,3404862071350634803,3404994014357563702,3404862071351421241,2900384138241255740,2900458905568815422,4017487970315479361,2792522048093432132,3441091004450416965,4017551756753840454,2720464454055373129,3296967015181265227,2792359320372521294,1862040760768021310176846817618,3441027207811508563,3440890868369664342,4629977527156746585,4629977526083004764,4629977527155173727,4629977523933948257,4629977523934996835,4017487967631124837,543192569817446,543192570931559,551988661922153,543220756851050,3441027209423038829,222465965343991384744143214,295005647204031185825704303,295005647204097173703240048,27747218096864454388081,37783111678449780795762,309521317409705588227320179,229723652944902799149246836,20771604159083880686265386021038455,309517479982482315373717880,309521907705524752689801593,309521907705524744099867002,309517775202445088764471675,309517775130387494726543740,37783219778036588030333,309521317301597208548682110,309521907741557939702278527,309521907741557948292213120,309513052187373504032680321,309513052259448690256652674,309513052259448694551619971,309513052259431098070608260,309512757039468324679854469,3404994008987871624,3981597723841145225,4630116075552385418,3405128185109555595,3404835679313471886,265987294922175630145366415,265991427100947726281353616,212794558642941571084331409,265991427100947728428837266,251482546378114711788464531,268409573888082164520528276,268409573888073368427506069,262354761052225871796808090,34831632582670418061723,30108635455098540698013,267204780931709796950387104,30108635455098540304802,552017923549603,552013628582308,552013628647845,4630252431102323110,4522135253719853479,552017923615144,552017921386921,4522104459341277610,4522139643713366443,285334240503034159461444012,4269929250501962157,4269929247278508463,4269929250499733937,4269929247280343475,516831403190708,4305958048057797046,4233759698275674551,4269929244057283001,295012584026615990944999866,4269658764196850109,4630221644776745406,4269863279804295616,4269685155697142210,4269845698623711683,4269863276582676933,4269863279802067399,4269863276580841929,4269911669321378250,286545526587043738820192718,4269924866682530255,286549955228785302863784402,286549955228785299640723925,4269775323435248086,286549955228785302861949401,286549955228758911361657308,4269801711714314717,4305962459794516446,3188794838594628065,2540322667446675938,3188794843963337188,2179001769039697793960267753959,2468265085219908073,3765255598414244332,3765220414042155502,3765255604856695281,2139341748600321390945778543093,3693261764239567351,2900384138240993786,2900458905031682557,24795018409736785406463]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4265845477327361554175063398403217934912322658214096047598088909525771220452183301323031660926524799396127363019536368903738295023763527643052877074279979586388479824837199621598796009971814645031863706158792652615829404222213489298511909842119340276196951705809287898032356946497293703951246650870221001350019074197416953965838588499682973204563217402781863074646570915543291792279002807218599700551334305406950793037406643874882861340084292446977717659725731102352940767187466598933064898705492274902457560372868572775401891807937763985709250853280053718136026212691702925289227660321918802978321290579308098229541436233214848285968564807207240986854787197947209478964593320850246774091913216394641305769641293386944412425503104749708057859156137258764587030071805214102769135949271397497312255961376009932719002098975633088075535033932105637021030418649347679646427700340576729934783850842230418953859271355451986659050273975365160038500031724509530461797040056795386685919474047538209007827256809753868967062413751001693390008241596052602035635660255242152572097446386583209360018620050270668290157162057107213722750973653235099217596918504302468795300044966996405495790137665623834103677696388206259701239443662846320441124496488319483604172831124820703520258493077489872177600906102948890743460552987333726897017598675630365071857028148824753214748559984239437664205517047102013636154997069812309062394568594732871635610343205384325265704524714644894132728654802324067419035048229773972569834691761200019137589881812950061732920455032651856942694532745717836700898723900035755620860637934586835725988758196135734915844882848736209683477816248005262629284372914750520989923401390170903094113945320294602711172868055826380574158955913187291012691457508671654354852917612405656913169176081253484712801019170275229049858957138657954311183156802863052465331523102437297367290641432206466457696595565256486391954203882603872218556795600360707359136595468886710655600925675325665062778162057458232988054694981026354104656815945007108028555660892537474730254230127063679038684353032370528934196630983752927611280111178373880207976144186713027584592996436209817100852210928507773081266615788810468385210457489470795302381249095082327764542290422544576195162670908503709774573916570036453418013833286042341451245478714368720113046009359113806720789414845915662022702419926675162585205833689223966947274504886768198029473161186055381994352333213871769987283856575706647569901143267895229897226249468045230352735994531084340125885424648544389415321643858365469210603018529816792249699351167681735040397524131766215023325821130584389332640501625837999509842289651439541901480617632005268448915680007591501729321774662389255865254389865824621820206606176493818186704847488494772238799961779623296777521050424980474641941848553486061588796667811714134177113835649316535229219214443760936319885655938289829505314124032504006909699979574950296376357466979089879543331085408939476797357225047629723670457400647976028936198960149579981490818683752041258954405574135415112052770982333003251039934501616476567066346108761960201885144494324979090570314789938814151505900010047636912164769028850200217574489204153399493629808777257855889822505409701949107198174417589744925437862331908905844607488623149628312383778529342747454810603090920887986623175417652107226374375816509836176466105240290218624359301823281918911971249813146179293538204078784134144256413473882509190313677300459280879075227244868674251428811891910647283128905660824657417974215872005530287828450408792178995515444707716900834047493971934498156138467719618770298231478239331205632541264342128334025124484981989927564865889732266782195866461236704688625944682593650686)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [24794892168196845513216,24794892297952102754818,24794892297939217590788,24794892297952102492678,24795396701117885360648,24795396701117885098506,24795396701105000196620,24795396632935279274511,281713661005989285024934418,281713661005989281802791445,280502669871779273676958230,309520136601859309996354071,251482546378114710714722840,280502669871783671723469337,2540322671742036506,3693261792425683483,3693261768534927901,3981522957050456606,3981509762910923295,2540126954376931874,30107626648766975093284,135596509685301224903184765609305319976,223678138114762764062599723,26861179736819384494638,280502669871783687829596719,280502669691635288582138416,280501489100014571170834993,268413411711666180753926706,297427631382417280946874931,297428516934219210062244404,297428516826132819005352501,481642737183286,3981663682459216440,3981663679237990970,3981663689975409212,3945494130235157054,3945494157615573568,3945494137751349826,4017692479480080964,4017692487533472326,4017692479478245960,4017692487533144650,268409573888082166668012107,285334240503047360043428428,227304030166014491901700685,281713661005989285024016976,4143749286164998738,4143764709392558675,34386910944130993793623,214005550966207418919856730,33945342142012089969244,3134881389465741918,230931693140550125918071393,3711348761387051618,288967807336567059718842979,4215751927169657444,269622632606906276981484135,269622632606972247679150698,309520136673969689182349931,309520136673916904034282092,3134819809297476206,3711348761386592879,4017551754606357104,3441091002302933617,3152834207538489971,3729294959841913460,3188924607005862517,22286062947366245018233,19797870205722967851824703669185147,262354761052225875018033792,262351219097215336421567109,538793986370182,3981454772028713608,3981632903649831562,4630239236962790027,3981454775249939084,3981454775251774095,538793985321616,262354761052225875019606677,262354761052221473750297242,262354760872077488655477407,538792911579809,538783247903394,4414004872534043299,4413934498418928292,327677015370406,327677014452904,327661982067370,340888605829803,464033908140716,3981393199377558190,3981632892912413360,4630186457182513841,4630186459329997490,3981632896133638836,4017696910007610037,4017696907860126390,4630190858450250423,3981659311526521528,3909584125302155961,3909309213839207100,3909335605341072063,3909562118963473088,3909388385120824003,3909388385120430790,3909388381897632457,464035518753482,233961733657485314798940380381366463180,2139414292856811978797349841613,3981659314748140238,4629946733313403601,4629973121592470227,4629977519638981334,4629964325499448025,3909335605339499227,3909335602118273757,3909388385118857952,3765255604858530531,3765464512067807973,3765460114021296871,3765460118317050601,3765460114019461867,32173914188804359432942,4197792511221312239,4197726519855426289,4197862859297270515,4269924863460911860,4630212847609850613,4197862857149393655,4197862859296877305,4197862853927250683,4197726517707549437,4197726519855033087,4197726514485406465,4197832090420259586,4197832096861137667,4197832094176783108,4197792495115184901,4197814485347740422,4197862857148476168,4197862859295959818,4197726517706631948,4630212839019916045,4197788104585784078,4305953663701494543,4450068853925096208,543207871752977,543207871949586,4450033669553007379,543220755540756,543220756654869,393666774575894,3981536154948086551,310712679785004512639494940,269622631183768794732407584,3909531332636322593,4630177654647827234,3332995813542210339,3333017807532862244,3441165780369025829,3333035376365021991,3333035391398718249,3333035376365939499,4630116081994836780,3909531336394418989,4630107283754330926,4630120480041347887,265991427100934532141820720,265991426992848141084928817,285334240503047353600977714,285334240394947768404552499,2476107382894164710101504371511,3405110588628544312,2900529283439799097,3333052994590616378,2900379739120741181,2900458903957941056,3441156977833552705,3441139385647508290,3044734649991179075,3296967015181069125,2468265085220170566,2468130931916417865,3693384924576099147,3693384928871066445,393660597939022,402469310049103,3333057393710476112,402469307427665,402469307624274,309520136673969680592415571,287759176700890805498817364,309519841453954130643528533,508035310168918,3765460118314429272,302267467199971058545208153,37783183744840985619290,3188911412866329435,2972668238117612380,3080825021809437533,3044796222642989918,3044796200899717983,2972668251002776417,3044796222643252066,3044796222644824931,2972595670350179173,2337513710559445538330243378023,4215751927169198952,288967807336567059718384489,252695900208876776013212524,252695900208841591641123695,3044734633616616305,3188920201175378803,3044734620731452277,3188920188288904055,3188920188289821561,3765464516362775419,3765464505623522173,3765464516363561855,3765464512065973121,4197814496086469506,4305900887143361411,3765464516360940421,4269872090124397446,4017688111767104391,4305962468384451464,4017666091199179658,4017666091201014668,4017688109082422157,4017648513778920334,4017666099254078352,4017666099254406034,4017666088514825108,4017666099252243350,4017630922664782743,3188858635233536920,144901349133823219849134191889670351772,2179005396702870815664835013534,3188933395314912160,3441156982128520097,3188933382428437411,3188924613448313764,3188933382429354918,3441165778221542311,3441152570391800745,3441152553748605867,3441152553747688365,3729418120178445231,4161781306925263792,4161763684406012850,4161781306925722547,35274102256442300443572,3441134978205756342,3441134961561643960,4305931677227494329,4450082049675439034,3441126189897165755,3441134961562561469,4305949251964775359,4305949273708506048,4305958076243979201,4305958076243520450,4305826106662464451,3729365358919297988,4305896475406642118,4305949273708047303,2139414284150363155545570814921,12982267467400806311717228552006603,2079920626715704056644019039181,1584734937823747352389596228561,2436561007091750084027724606421,278081128469113808173673432,297427630913880183925648346,288960574339203587943443422,261158970269240612908379105,309521021829217317921041380,2139411874859382312565744085990,2535586537648440792181857594345,2188929472002606168336065113067,227302258882196275537259502,279293744088092273029688304,34388009956585591942130,12982267460147251430062648569310196,222468621639056402794032119,227299897410698060177746939,227304324917506126621846526,253898044807969181620310124295437790207]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 97981745216397413080414686904639158959393363883857500499984642835053130421352711088020817902121545110844569429236946821200888862716885019633930800425606913291891364339105718242980736472922220274914421408120184815909048267695610224211011957330498891400464159781311963290624206798107537389033074909889942841053906836624497915098404748146225885942128100812912966640006720621108862661164033581316621194490390781857147040677885546065674605419767345929341410991928199413355277056714352275456539266808901124892361188307033697751242240400022187009772701480196741519339806199636525321804006515034906861263172059112531101669032647081441063372079321727839594152921844505499428092330916015077516485168070147472463615733815952391065474552403160127879987032515940234506395503776945972992280442185349872857808718874698746270943812037818624144439603557184131467489741614168749170959749632583198445079348381337003357125548200403059864069398556583832191527682010330784912679429270736840824178199390314706619340685300745813839123938208464788369601775395033174475818752904835363688263420370113956908083818586484818409491475096232015175887720736034942434846324972435350237504596911724496488702102144261720033265492454862454507740952270353309080632389812452318583296560569465173580190482041127651766001931290770927561482203166044896016741412214774796493669139224137257959341422444635083655546403785711888997498344020947251695656457748280711980327867894519236480209131202232730782304654463738363466250858581517747701190497433623055669263371219705356913300468827327513021787569272867159122926494794562903037572876032689071162859481521340703750022451803564075638818159279959148298605632046387329131422195569601457581160755898692567090201965336765512222807556102559341979353827171897964649369805259441475109089969723215671427370824231747410981607803486894151250520601830702975038251800245493623766680069870413111422022063987895320818492730738735983259775580243964331461971989022175064737412815114526842667043005365324155028125801142575282608930083072150553681824358609927300328951093160398653860588849773296350975847990922003559804740672772898877292233205365528079978660321611225467424252753448110173426742871379694846282581640066204678480968713195165409601437296888173535149854475108658934998193067112088608803085145481469600412463155004061196352911806104525426644931915328070546135880768793708797160737098186261869387343903892210348040174288847206105969159232710250839138732204706551543284630266100334797114020152271885171923189308079609536604955415835948299818495674838857700858456123465225828548552094227617916624616762238786213270840031762741356243463484986161574077563687490138317986113886631584694425926300903921876996648228007526665988140871536445211251412426298280451743906618555417814183314755780375585083740870006015758318154208618605268039326345152573034797589486650156803022090741739432863578868493472471562772622387960993801781335354340364842934684794468548312002328577342898169338469544271544503619443188455994468997786913742898668307318884661584128182394341611671769157972830310953737147125799079094572624292058572379139429626251728167840068130951614927636236778761921527147048304230221142668970257235213746103242255386420378112583383529689382045003115937012366040593161339885745608280592916696401382938580335177351385415434388041120416451745671644711600779198532181410051826869123123680094187509313445536400725150198906609059286772708857583319215220996584009436270828047141825631427297655567099253953520118177172006868602103079640494209579536986877517995519933792043639835438522632788242552264914994203028870787176560504016268312251073299896960051846186025730921035157469268897799066705470704297308559672414049910919872919881763860705264679661694820816750991912024857500046982808262722204726772447993995066538265909204851054830768945041868434691236484962775168958809347699404705734666739867612304386194503817236989083840)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [253898044223660269723977962673650904064,628617437096413976125208966921281306320816194844503042,253896560878381844193487877,261153657138559822728277001,309521022027578026697698315,178940503226575527728786447,215210638998255837792578579,222468621639056406016044054,2139341748600753815682359766042,261155132806010540784626718,2139339328978659500904604511266,214000090081355298722163749,261148049256180663871876137,1584749446704686358186202901549,143569605772624238988365413941470866481,280502668286327467560152117,166828499292906827820227497280958901302,261150115507762287208279095,12982267469818657986979681966959673,143567333845580147722294597092966444096,2139339328387931393361793920069,170160981231656687144048347234068343880,2060181287704068120257170517066,261158970233207414619778125,295012731600467404611923023,2139414284445511014554293709907,261149820359863701973773399,2179035627817570763241108286554,2535596211121753634608466635869,49215616443672878830425602277420995303233876355909622264409184,355454698479970845678211539661247762413804180440953643614014450787,5811884625070102944091337900639039053468826567756803910757,6277724370165843471061116714369653680199899152738939448448,1214212565989171554516800363926843030121602,32470161141624292912260,170159033932141251440337205470414122119,20771623968550035493797628031806601,2535598631334360073257549311115,2535603468218824695829374119052,20771663611648611601989458031815822,309391819490207008831277179664984205317619881991122739119406886037,193440528647535644902173850,32468071220708540951710,288967954964510066754923679,1393954106114065040293544507804626042170531,15165900695090572202071140444275536405828611238,2367204931050850553443844566183,35273904049691459267752,3723985993964836054261940628650,709458575161567023363306744340053627825542249139023023,2139382852079269301783479725235,2476109802223452991498623003830,2079954477524385385892320914617,3451284598551642012119601855488604657441112372583983811848213558111419,2535603468218752640433017269436,6277850110828690433699075037393116337434977442547296251073,34536322565486465264835,34536232504485276036293,2347304792507642404501835001035,34977260795473318554829,2178967919116730649118830898385,3050356800613450082207563689171,4522067079435594964,34684058707055683251416,2535552680641041085551484873948,2535552680641041085551486446816,309520136169463166354861281,1393950783449644545547652123200559959682277,2139382852079341359376980782312,1214212565989171578701220236793348524649706,227316080436573298571631918611824422124,265991427100947724402306285,12982049528298380028404998834236661,1916577303738237712725997696316850756922614,2535567196014765604528758205690,2178953410826303723212551105790,2157006383066173950959738602277769743807282637777805181571272016309506,4449939106989616387,298632867258570470497594630,170160981439526634759410255400004005130,20771623995146403237001125813038349,20771663582629964478425108410543375,309521021757291681923476752,295005055701117575633972504,2198842661361722366229431201052,20771604179638571621174652308565279,309517479477901026290969895,15542766739536462782092621131843077357417997967831064919403600576372522721084977884506,2535523666421370264075031686494,37044827386399963753825,284125609867331494414265700,309521907543375366842166629,15165454163532204073131578925150573191020293480,309517479982480116350463337,4269801719767412074,253898044223660269723977962672308727147,35273453658931121892717,2535588959633141468272687066482,43390466033234039081585989692684280869090890503446998236441973,24351954225629182438774,20365975776477002337445484609940857,15253837913429559394656975781244283,261155133094205713235586430,33945288105411483807104,43390466033234039081585989692684280869090890503446998236441987,5174088100542846474966731721635408481579333037046643469700,332092513103237,340888605994374,2337443590205144230533671562631,83085188219319142924822189584050433425,13738544073474069125600190647202798552849460627,233958488471912458624851263858265828758,29856974723800044570442618959867287,5713804938591313615181520335812002456826482222908712988112,281706577618392367849549265,10385831768338971542009828029902292,46807490056940043276454927749196642634117585511371039191215599,151275946439168501609433335517374969476940289453557,736401358648959313567971676810829936434738087106194943]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4877778370178048937692350678440558156592268655077252418837507237494580481484913098359992645236986365950802050757783338879786296894933728633173055558935194010585820140313046781152124032246638570663743804429297667309704614942172347117731538927117453800984299033939405176280961256721843086288759870769360609358137419802320404297625127193627168764383417617230685280179142393275318401066648905810677039703645936862176277539315860137018928371151250635822145211687129038769164047407525795769441786651566391828277049589348257700307026207735104392830682883206653495322055611639853982846309507907663450347729038238925280013311082653131794613151567734332673510611298875959886375412747101370269802676295270169612723030323837280625622768372156168329833001405328208024211090191247736713547578353957772439472991772230916223063674665527124299364239082152252946763556998821799222122485831720568119210163402013721036729146706854587082964099422827409425313125689102561242424311562442687952166948897312960740860357197056829975428682569000975390096682762071925022029146479761449651885398022454162737546006556681775635979148670752157220473633922504807335224644397064960171776930781848335364671240833652391430533878953742388094718969755547532479816197113574645486135931602535657802197743683217937151004807946439869060824061121621246432821511857177857195577112017608980666850001782350142447272527628187313604982359745673604162368398871973506309006188617970503146479709305126567079834986259364769877690158590394463659398476838900354774984743759342033607846773368157901013458287475294584497739280072229674629839458254383664918760173201813710565160439628774015158694936112375991170939494102811309044087266750383255530746989787242422201645745201632486198264824733380263259944928841036448626412894383521820454205370599549283565544325774572452712674884057286581173779558051958775835416857637958541631443740242882523879233307053889975514300332549254483838507128708293877485973423553989979400191120923260466849137420666166197149976212560410078831765507251387004162428554541924758549984591416736624798584914633904887092772624858492986447654489529890843331897220185702488976063317117242867037411078373299877385362549924581602994851569276781830710413054213463588843543951039666128163177562454678291067491065055477799776494340988741290959190644456578815852129710990840827031584653986122262897854949262240908942476624319984556190229665407877082979875108670291472611322341693835190343226545271743408848025073304477825253253014621463553303458955179392848692288761352740114884247373188972878669918554179504116560257667403242732594452818953185874333176076104752968469097745281441210730587125826839155865106624489044297441023513124814482452788908362790184419737824782761418986253018148647069850209296320931491101449962656907197707908286612208064821965435177355220715896128787194103541053812675572742653952645252267931488111803173086733470822935914409243099004113908336615592472958493289551666593989875836198938851780370549620851735332299449713406379973169231548380115968838595406543527925179329024175186924413223516191385131914119174672304444663775214463335793552588882477941947404753652460784649020586168436506373655516415485)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535598631332954807236491750920,28558900509164714169729300489088521,16877005108871725987103547402497603,697485954417884962790712931617676081155576443226173070,2416744296533735573023362297488,3723878399419406515654096596625,2297877871589615669211180838546,295012731618629163450248851,28558900509164714133691718383447700,17850550866327872476104103329410713,1393940811561922637386066330777558029446813,2535588955499953958034035715743,36454964027177931058849,75730094260761243849551115246575363481278797402637342599818944,6277760305571625719175003537745202733490287373746946453215,27747831922914379166236754385317602,555400644403646428804307893589302266048231,1916587937562055419904715625452750540648169,28558900489821163078004112812977898,696981374021534855929304634939154931461900,69792412859413776463745675897662667812607152369429,1198452906013359217077702766366,85080409416855611595542364773040041759,2254113484646101083546334440602290145603363,28558900489821163078004112812977956,2535528504486714880682568462117,1203363411144443282389293368076417704144682,227302996751809671010332460,4215789310565003120,86603829964920094075601389447665867600396072923003,397755486299115418749251452,218877818922574923780937768323832687517928443883397142726383677401,1053684228925361957267776383987017323435209889749184481,309517479045548845933932515,3451185855823133160940826193164882669770872964733509752336571941040108,658562874894510955983342165398047758066887703929958399]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1108421376592353560419929622583953040693443981968684683895060602688051674517310273056404962428403077830581681559614721815481489298093876135370359899604420798723502446937715151282204194809116719067836897368021140972765128421647870465763035885865481751930896045012136111408006824316523217638953579312922396355675965818922103654766189236901817044486994511768080148357924712884350452738910151583404903998744933033989874057761290888659099224467631270014676648075658878561692959894607158018208409415938611112838574855371301459747506711089471733553290470955092494893668732175918166939371956805493908766148768639192566767063445814872051549818889556326570744938470890998395586080126586199837833420365240257031810349345085586691979442863823310182535421657411125279788253942980862649810225085755674385535403709043289014167997736489036355261580831388576420301863733568955902574054599914430790069461789627232865613145496940556567318774864357861724605565561666635632578019994781088338101556194008864021518961573049108500223986210632526432215505681300887639163094081178579727907023682233565953987647096050172424398119881422817038623972684755291593695067060634732103523441055359971511942543681813216545006864133013343060498936859167734449970973671541301189758353278637751664209487915749992188711217475425608503882481566083708449320459617358607918810835222398665835174958582541170020906102134413433169126446628992321876460659943948452426770023264028094880417755943778895215612142373163398384991198941704559567842459990982118434387433607408083395127793399475952429097892135423066412640993899696163942244984069314180152417099659230532558256533853566748214744173012370260646823410906936982139702771962046004608941259115500198225089382395130863819261350281227621365952571827971223614374736373266921741199680815453203770966485761698346044243402382403089041113253606523070393866109484540132359718665074561947778306210750421232961319679980403242086557880603992058859757671980717522316893822417945423285520736440298654349722172280307085555321021861559145697998819444543100608565824168152611088924641011814912224560187139641786359191006829602892527544742521820789516718329340027407415214523772251532000447821976522580211667796439105908539699181513084650112237953452654393436978040500324631741083922109949239947843692028514599203733743607823207174741559980408393489998407739017501758669888627531083357868414985679022126627749638456220207054690728641566102908578340485906627185540285399496442462841188608914997465583569094167947471397069167344078054341219531552350389273873614754779662682544494720659048966711250616184351165560839173731866360724134449344138993807052583558669762658429688786956818036123240065002479853894614235772822601361465595580529239687496438113543859785013690551175764670558093167253088053013296160987789095906145215080313863448755195568323582496751198295941060085766030496140)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1203383350537975331182300942282685817434117,2535530924107241687664913035283,696982703249530646889806961069730915397652,6302184444848712812431662079537586974060630027070329991270,303475654573278418782072940,26718483728258005231276125358167474123231715492562668110655659,3451143061856045384387504320051371708484718193120483011696715868058048,143568632038667251740739996717091008964,69998298327269883297114027662643254218950207821374986315838014391041248867330085871511012874255774207]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 415274955186379575171918708961943215479332595241420503642425084550646973221566173697127825658743634877008461168401195976034534933578208102204805810735411606206858515685938568751691437960219143475213171380285711871522853674646211448670610539874858698271944401428872632382809454911167408330175115805449884029344001721056982719398976119141775790778134934032521972930235987380184908153864055003833912883901306014278471460516833594569002609662088853980938236287535926982024171388150128157738101560119631308725898460172341184032575053755961691751010241090504708622785460455043686376499059300428687625927935945698216443261869665263847397985503320256844860150090330109130680768820290751486662185915012693371338180110320286025594354759309416813579480309492877903257948246227196810833049463039884260684093891290404291648396190408105150119172388176895776871379054266713968049031099582504512865786237256505070094582520184668654456218228697643470846687582213108309550136554202446305170142576439428189715407778065014176805401508887780286538683406554361586220365440980782738593241622548236588062628246534209512968579071071086962920461726251129324679849798456699431186826833548661264825389827036645908165374760252949235788110223988388587547884725009810890517615667363124160432869594202661476806074720041979261604539341876578290160728061770397047403522550551812458431616453850780073669198048816858716165220836455864690427536968132140284169700218537668836200140356044982368713015517955645901283433410936195439422526219167905683963557007214218783825930888495790009078089941812436501422745503733634305763879017297324100643541045400981040495990679240700527420445500159962058333672948598388389938136742885636957571814114000834274117949740971061958770524072628428027514221815099352293745526580116368829065848641577700403220682617480289256126815548529021263064707520996944949855944726135643656960351054129343347991872809945037786501647737166832136818194392318356454104625801125925723178870004980474397854343152036980849841085496072324159327759976123397764620619007346316888241437852885946380541211966187008092173415472240329139603277798292612832229907785576843762596996512998761796558665348794774228677623043446551599014775333191470452890306131182363890233258009313724371531083470415094700853365897293647679224879299411176989365888098987186721773773586069341771708028881426198356086340834464358222314426024506437845466698268201472637528700286994627271231800295085947808006258481247775929412590585986639241017617447957287605890842232449719689573012936547916707000476216036061729376926104263966106669156858412818764274872348390518699827320953347072906530569675461329948584973261695759858399765169927808995962021763801165383070252735365967530420995022903441784769049260447540792)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393962748367885433997987246779476648931890,25713362812879212973966919576776346538353325827017864584278931,10385851615283155139361445472121751,1862040760769246302469631128473,17038771241278911402116750635217791651627545499,3783299521305050677263940301724,4610165676909312916635479964132359643515462585941194748847,20762933619164918322059140605614401928607427387433535858151288878970352562,230396352147899513384150526223345972510674729589422803336456221678,1630542608620265267878696827327233365292487692511441422845655586347120760851969023]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 471366207334401810594797429523856501994375434248581612588891156334490610217278347632575784140109948365582397300915481481509543624265925773817060784091974422321530287482697571717040788270043083489533644017044788208089186565615582015022838752245482271890697135668247297579617910400956278418062178011338737217433958218688280437132467198422487118814508491020053165430134080978328113792554967786400281783041027871744230728551256424791578171264423778505637610492137063559709263260386333219277440681034658846315283590563476549805360062233401533673293877502796538266542447669116300745939103121730703374572581276676023845232644781788476137521119659182457219144498680556055082875277753619033282006720259590498324848056794719145282082739541229015948728056707323643912483569397991157754243938133015858526564917681231283726116848715968017391489077714118405222649693735203149061900826608404943720070639969601869598096379286270059630484805196356063080914494325786084235659879683326462306225696451003079210089156965378641813097180476381823565766816253114667210963646730823784172549873683585624021297149646799457318603221824656251800649248369609241193540060209419370603850216944883588302641476890337630048942872046052239534504681175961441346304549528314943223306493181385927476429310213652683761745823512612993763030582551683162890845048374464811996185997063010428522004022461180693310215869956711339095796611994657541146698036178598299308915683410440319813504727408453589554192621532679518259489708947851027788544889891364021541829983378440279893847577812043932261581606649031517684519385069921641460151947664804251283132489947835593358435696895438579360976174839526090347667091951356936360176873856379318044490273360765795222120313772091409958530727368829452494127168021774271946018241874453858528706683834930608652048844967894748260817514751452454677982667845039851314210040490748213022218486313693987565732676184373393762127552405868792710482515504999000144721104067376375102158835447204482781522005366032797422158584362858773464075706316607380207597785605107498977466931833850983809936846690508470585787134506723372708731907209427508186386942834936948430834949744068977292992236201254894109515000370095718189969850453134189910198550699325424344219780844900391390404621821952179393545612519566160577927957041584925941112272296853770993459154506184980796843266705012178513019333247046642416370245705614273560097763830306871418182069845450693472205683460443594045058831628229813622292639331449170188370861971688580912477806857315543771480119675048417790413547152794886253944450253418281275366892581811552252007457475236347039498088331604799086226639396130834159626203398351720790932551077733091978144180561031529009434787488732802964789190467124079694264600081290005905556032)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1630542601993725944758838138370910447001261931916333432706889872348651435036423173,19148912316904749350100104012772428,85080734143412216745436443131925771344,148219307322186890113778419954778911825,295012730825764712262677587,1897363773656328751365454030937405756205213873119633344707430654680734753402434827,253228318989209752806616308317693293841,28124554516984621722375342188965991400438643112122611841545573,1862077027363117149589393519976,227304325025605711818470762,1307410975825811763841018508657,1916577303738237693382446640609456393434482,3268315252937081563728144905587,139582773647307166123072249124260756808947792229752,114634503573,766017045263190192388810170629255675128583307040297218739125994103964515289754198113144714691,215211524946524076824802756,4364990335613596728830167833987964686400248217827969643981,2535528504486444589916928030158,2535528504485831964019036927439,128623563362609897829503705203651732124662151820755,25713460892593828390853854510986084158141077426321684334818776,20762852689962392283127781446535813700469688290856440784114444916507948512,51427853847807582072353818528134252437083249552730717833672168,7710344206915990041923709185081338428561268963662008711257763749269922929055845346156182212359679]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 23670554032748544360688937196389538177836223407540274120064976176076539051379103203172692664039553223195194682490665809526466901813436212922873445726742281506418835749270097035047985445374289292003344697092570061416999441660204710877664015232879567472900445421455253629707225336248054509530764358049522964995516603552884222780021955577782228000936432092709814363659588935323613506779158276260846219954375309630516922560379857847379734560690691514204668675291398689854140470201930930989093765134773644929332861549037734334976491568875840858805655048862953334255203195098933073143015017349414977102763392578491927487773463418910756794018673786576722947505496148063019381328690964068800510293123869847901891381634526624402321739934779594303548242621256932543948080475781122141381173735751787336619542982657629960312549979189266654857351918069227923012701384046395542840954233757141260487706328461154628791687535200937782955350760435310372957680136511780629682139430312862071246157149967548418169323812349761110225262078709808691524186612581982864461822977642838779953861460289288009202283370570563516541194985292181069061860282583042002302135139898234403539461938944519703206226256549637934991827931814754221860269835793950792433833977606030805822340702209219891327471801767965619334930999660596307126493613936990411245045059687067617203117955152173448863312148809277975658748818806941473282514972478923654477574787695623123485345472826663235891270165419534354035467218674289625666644101122774797840576334267842841963408907748110960912244284607994814825795271090531092507692811286537710349761253635793099185313430973489612357913260248491662844900846673461428530424246442883243564118021357337804080698476997521364462980719172548228823187490338917698394561388848715046294915873143951814491919186406526976917409759598495322879711959244737083719498541843165582620313106146353516937921938677806435081718155585261117294148620303140005998953509123926562717126195931368598842742515861243885597167199732278261134626262711788468665555135062329237683175270665538883437364283873698110887336210128167924257364432053310062076740860753082005487040350920006476817209502253215927885442910963445997884489404506426326178530683677707106377307197207545539833297709138408039987744386138733848478135943571329177265335154614789921636104297736031869065038102750178135747463647288691589329273183499716353806106928528479397280888602211393192240161074817849377296867068537147984322257101798954046666336736405415114483017971109979847874295439055232590895798086784155679021822466436942741790632199692646808299147200070006539307644628752963000524248440774586000979955349543254815103789675114433160257960976483064699349907300890026235723567389935485681391050871259860188314265082044587507434750489416275262442350648123374369760156255371327077978079889860)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2179001769039679858728206480936,3138742452291900391005572995645856300090720923737223771727,267203747914057069894874705,2265004514635143648297930482963120938235478,696981374183962498648047078115521352316521,2436553755900015486608018257514,178940502614072778361288300,18743006656268116523824427928139375,215211524946524076824606321,309521022045592425207641714,15701118573203650442364221067878255382579689078,696978714916476474264982386881187235280503,4209121874843481996410426242680,85080896402660028639841881043818788475,3525789856442185996880531568253,1366659066207492733503746379583384257017471,114633651840,696982703330590948569117677810396588455558,2436519902286258062873483032200,297427631382437072156178058,2079918205322091903617055209100,85080409446566175342656931329540634253,2476107376105762890976389379726,1862021415593724234675228915343,2476175091301586310109243389584,166173459780890634394043350048433976981,3585247971820222102,6130643719493089547006949089724327213682885330715355428543,303463109778391991545771713,3733781915305984538622388877003,309521907561303985727092460,605611567831868535036008148699592690417246143145771672422046250739,1584744611001624076851811727092,288967364398536516628854517,278081128271184132114953974,85080409585234804917150802399112738658,20365975771641299059039754670258026,16876549540894263308899413710616427,3397062224620361103849827088236,822207279377142393703076369439114132207474,295012731618618142563153779,2979284756212591958729853868495930063588581010803917588696312664471441,4149729768505872302190252537774,20771049441046023515519247469787057,2535562346734827625166914172883,99064264661,3496097430124626995241842915286,261155131941134673973360601,2979284756213965080721511340688582007547462546161796604098123026315238,3496097432190896545068362774506,696982703249649489134168797501668012832750,1904769036851786139227817614094965806124694592686739535526429410933934129253103615]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 49905295753933044160543980756336163165236246180813291296346111698862148367949169995837302664137572552223743809741887022016108876190914703353951386531167251616931841917424520398000420150341952153440150304396529086379815388009835460331679305242195250650809632778306253161407330881429053273164860192360449199559379316712964329595806208146999544472775296800876820404610662557168947717007410657239921562676299269120096241331565671493635094149247880287049844310020974302200665778990385964780373395922984228767747855483866047754393083154205436938984466952040297079936311465689324098508858839382128662329229841886489996656051201335979110164492341097814465886650426349231306207507190239982989450775568237933887178258254368248442277674492345985669211718909941463206813760098600465694087953476376831014276190514279930864895491830625405241893627018638252614636397228964409479056603333253074042656937746194718455460050143039416171926180090629184718093141793800966986279014269573575240339003486198692754842277243937760875779145915615999625029879413407672785946253007709775598128165978202935723131839437414142896813636363381651454510046827674457908650304459056283441276005659712593534138648033248740014521816056543391973017303796614248770430714406690202584826010494423502966083975975972782211349320793682665078293707860916344921963771177848037842348712681331767405913841253082827492176893756690392367789419883043597521455401670300334209587688387521644334217379918990726652432478342673212546200471131495014294004277784004933404706286169888933494941088497460531265109496211374618533569172477303727938161150808851272852904176722651869237440884085079449782068393233426839914613547122202333807873390348640770359722336329822995788835814211240813789121856911477490819558397499480356007118556570761203679019410670553692449993443728316349114875123067804032504569232226445567762520395105277664105413429732154582033993798241668183506127778545916538689839049264700621798501316430261915795599525334344341288701201711379392211699138252192797074431757988940770937448367496939214412603552990953537745864175860542120232823192161351839656941386106580986045136887661390112363627022891920691766521320782083773518819583595457011264011630596624485570459186774687479945443708317204068249319138190910054520810435535051897103868803714162121608213957397892506071545060342428927118105657071155655537800502313766842840661458693651659024260171481503369269070979635325807135472917713613542612480890979025528291167409630756436690598861225093998403950838170007632921958085952049037870715454916868080660379817566356319033521453573708483931554454027825919479155995336315971066724061444781473417164912189866927337989346974799917273157528022936241573935645669379162039777875224979935313315636898607288482257150835528688821967850404547813475012749375661462546669289527617093514687493757601475239100533302517208938724672589898559407887911253270705596716532474681512089028)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [263574018381736817709791243,250273620558495683493509161,20771524928510009045533165497104485,309521906696472113339316387,1995246702862991346928811116096462311736557726359637216017291611125963,2179001770810855476200010037454,25714049370881520892175461457626239218329115342908881640012057,288967364488604090190805326,170157735154665437418877463789403126107,19482031767178800019809,227297536119247087384541539,14136475193995856132175564769881556148448039358198065964391135707606202848,120329354130929821245225144522374332255003071310542418650530799611678357371373,1916569993308789352867437735080220267428337,395143280257683154815965019562824309797128449475262969,766337663087782481653266191312869176359288295717222911]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20475796465424783632476636811676223462440928117928872919537096197157684821774862602756718691979755790236799966465459943392388915334096393154234195435371497992185227861112734254615623728510639039872248226432028622007890596330504699257681617918939839630005239457506179037231617087501003341267097927973609144073283416276053999799359357986736176100825032771684399888459238617869316020074547187283131148160431903442985985076911229578148286578615972576533638129075895946538979837082801269063549620643433284196988660254465575181854382185335410486717412798953825923373876865487304762119927336294447849573362950256124969009582857485125571707484061754319182157541948014431972422170956262188024343366199805037212708804474842873836505951049134473273419491285030084190665877398217099402209783848522249064567135480408133263518586400910136338708472294549581797071583002489238327238058847017647095775001636264391840033156393624981220820618244984640737303471037310263749726122474178722317353115454754548010707726794223583679845330463723732527727895623977572477800247091155443227450602275182122347914109528784822783159003634620947496005096173880020751087777275840319906213663571537282591406393462627149109730169012986647847048431618608869892453244352521592993469131937716079921562024628397118437126453352800082150068237419857436070398596512724352183203507775630754641223949588416182897415781371238477588508338816476663749597564492413778162269409045308321266551942090171796089009959588927179213487727588434556410891697497845318388787392611253691295279893454360155069559624561514834324333429187350683804767820091543341244299175966946069055841587692608827059817045505729318458790960961062514057065850030377240545770905365394675697708903589140248640520764890884575490403573935396130580928367235775100978188816257462110977132771317489458846006558719624454972076038679239906656118569502148925057483720882888621449857737921456717286757044447704889246189176298487420328795968756150385732934166338596299454238803502025858180535757580439904341746868589314640014922558492910232552110199806199224708369136023142587394860499248878659492820314537419194564138980342483474316553226698599038371237972949963879208827952598604141417018799624205729538917812518973242102674688336790390813755351929682956078640606272391316646975962062435014404517325453088882530430098454955061008619899790341704325359471391851203544403111166309041835620233079734414419496576665942446478176507353777423277493081546473627081683909266536514106346395308522491554263911513057480298099971604967175243354407915259457479631749002817911647094705235055006018421493586968225744920618071810703987119011016857298608547999661218127476922928257463402205777805256633906390230523293350019283096970794191270073846162661578794822888928530340769810510986039277249845890295966252)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [282921259344760264836659714,253228318989209753544558128860113287700,843988009397500809115655253608614115293794,2076159454562699464001039170744568310707354705439543998011812765809260,1624356273226525499034433764000,1624356273226471383263620119201,1465880602580131108274844875585,2535530924109241540995827776322,210648891045977313107840692540898615581276896671923485942217096065,128619281042344424000567982643467833382310622542722,210647282906450563037072510062997182577973645155213083023583394734,210648689688323207656971815120966024247852642638552743994359987131,15416493375809273989673173392964555,217232315346050863892951668487958816118485047062077365339342420985,46806533686917187073430889761895974840623189205847420550298623]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 543064850521421304794621805386793075879103979204545910271087222897170646626445054498977717704225182865246355738695991583497009694113451213937139568871184989880110511087693139205961044272491853060592756939385499170680779576948558436738540640974552239182085596575918547240527249375701430770630767957800263178500930828701493580858698445336534445408887567021685357731234776577182805073287567705495384715865473567886462642320663428607557700522635914403861855715182047730148721238116709931840577545180452563323611505413388918493774048854737718691972947638800683231033000683417688047200151408177849294675595845330055520949832390353003887897571285895919926982657238866286378000972700485419654063064154453438733151844891358521654271354335872747943537866267705808151965910666313027698090985577489235908615111034050768723281192345300987822403964124407548749076523313141537456731858570379900834619269200290612361956655460366376774101815830473898151488851173488725674776011817623030422774115877057783954331641716757802176465138647038993161112541929890754419167963110723795957362497768808399843839482170598599981664480477117760413319408926266096926214002762973613397099094223825855114492532017202201111885849870931492881072903644469862429409475702597277379290053228144481741616038739512627248723330820067443842107870983296283280122402295964689823516102921341802926842591218677720727966515203593463998370719830930438262793610850409371689826362197886613860467651986890910718361598401170933929897779272294142628631158533487946449138621951540990579764218014565668018278943814668102125761501769788916912247406410306670437697189313460581656385516866558219103283029047544219883429461566422223709945917071573945461071629531429229043524979878193062329477772229754714224878357809528853192699512583344537298344494475894395409135668669507856534629351212004067792342964754287904909963247971789652339937799895795577408053146537057067414739130714442872811790009691063769688585044646004765214195810093717592658248021500604843409078381392942698367764307209680617028988344805489164856219339904728967887097454132350156660350821946179594468527548208660548170273749944085490334381507303099569230750722262909803622697730831501373846053097289649331547225905308466122651206976495488068945511205847069598334533584978068684810618645598397461583767781810896088574382948576308648883021082314370999374800173338497635440191325193139976527379061238447829114655915549627439642365576461956901467025499628609817310436534904999136191526025047783104299525679605687210317535963726155755301514410701817144127551104277436947621694304882914540416794398233286879511782671455780643008103718464866854939122863714320165340026395142288387906846573398192945852348185721183301165381404378396558495216967140955006005959163811008995396724297)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25713779651666328495736390388549460763912798444823377326029951,1862006906713001397262152907904,26718483728258005231276122699549203464693243813326946912615697,101555229588330609163975955,51626023414272354502176535130837223803787390216960235859787112,25714122930667482454840662658283542433169929042386746452917691,696981374021416007640461382470852866129342,109422526375739780403988162786382544652138408074492704350422338054697511975490356010106331,15543174383784107746946034878593052081077683776249369859142074350131567460239224356346,51428050031188266980164383642802318176120025263342715914042879]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 193301944463332980187900743992503686479590674447382427645857435538586569536872206587734817924879432129717832103803294788156396950990448793398751306938289723086944221279834151700691443941893925515906093994083189697910753844241218070836839716079924396159854465934512092482233194839081298247110386827725577058923203081276949491012594955383889624617532463168111432427773479538663945935752751265013896465694041000878220733301475528326956624898847075672577378004145910066775797858295835782614959008110611238745266486264654121659349990080288176224019041950957890039273761722580201762735540051433742712073263720682901549398221018977341149784141275731838326966218303895425142861906041121591905074938375093103845442860529191319552726944885923280031201970072904622735304774431839462864179832652807721547437426876564119688198596208447005521521392462841285920115635900882066829339761722080296846496493279922770027961847681256761464617836070555390739336755768256025297909544967252785965156234626484050273985924168255670380544864785965327638248574758841019392138421493405983736784081807046690687731547449925586580646046448578194185509557649523039333328559011511874508272045728911945937888672196815083220667729438829394189693989118256766720569731844643059416706368558598174806567246114125393753567541816904631490763874636828285106889020118392215497578791432757790233505410380335313693963903223123151758750259372233166646767954179435603474073328699705432586645780723968960454089924435994803971086152552905192426544302026271163832054506455758453764899854304783139747700723460848682409085578110518110880053728842949309386542833790181114650556678993514965844759241487684526882754058030548514342774139056859479031788517347041276163509985078902093314467996918928661707254598161697460913757707265364932988732746595491552085846976669004020488210642466905009564079464489616149063889735206085749561550466630113747292665017860583423180555574479458929737195759189593405706668315197244012585257546597967868589306186127276646940874794219507027304734874908461071877546293658707862529114652489535299133883959879606008442202841212673398159709163830346421303084315173237627979193729071663246421490639541118529288367374913962580509698991682171046900153050895739373118124751745505779038937943640715051799643969271635281889915698652052160006381462036152184787495531866043781593434656472997713079072486860337672437823520332958228028798898173356443306238193709478140104158067024303804729737746224207996224584415741044697214139685755515696159425868703803799141928620546428030699387300159896767487278893987822425657259201900699005095513505370444502361969798154553466030415186332621458608368311188302382757928963903197821175361146567151257792868999577505309854630011236984697360432986105220617564628696921948868)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3138742452291900391002914377375197761619041688016025730639,238176244948203254122692176,2047282288028364849369097157541398073589332,34013828203631820641084797192578756441620701826140374106923414776252382811,25713362872743050879084130081919803321628027384572265019915868,2188925842863928054217504734814,309516889110017677432471135,261155132914114527249055328,170158709047117440191325819968521387619,27155877354625513438823,33913100087572523981766689873870441,85080733846266708632088552369308712562,26774038560525118978765806822112884,1725642294253685972131961834442857248295107244332371587034646753754744,1862084287410189730055487110778,2060145019929407421476946591355,81488440516912331826547758967668107009205654568576,17850540996659252407963183596748418,146231631844632595875175642670782004868,1393962747637243261255917841398660347641514,1214273716805753064185319942016451041312437,282921554708838226303336118,19229903306032594525466783772098239,16551674418184000769398235051114211,80427056746302973590760540080161865460,14136448192907357351063927972093373885660831231919361219351047991741300530,93546676540340724245679851678708480390840759205692,3387273556539072474077889085249,1023675710514405512932405553099498145333064,36453720791757076971339,27748544975168081707646068865154893,8251972706159904779941908111781124901233639247,1756518967329904771941773443977898858868309748348946272073670429496543999435390912,27747218061667197403084,11463280013416733469794213535717027310103052252,64528168872640004389986247294125857616311222889476214757494032564400585396226517319446698991120990207]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1522984429173417759677137212078255985356896726977248507340083657694737555247885220878138864703511432716893555728298703713452747969733946069942376243687115636800835407823637839171113851187726405184143400347654165181073601823409992147537571507581176461651470883203877810623878815406022921072690452940538915011347000121969486603048390990126488481850793850932160575068819386023956467010575278789459922677348154474587659036828502328653518309514941074759893997176164619954486983694757696309485442151334553665280272877219438336413288119188351827437241970446275099246618603953213869562532082760895053712837881370650981294676293023720374798176090319186093537781175645579729741933653601360201762445935839500379448417641385309799372958169265734856245444821381701621755516146208225005227904231610198158975714673645640306705523640745221802001139936063551444469980644279369985285738333533388820883460401506872994827602476960304653944005481076013304845407603150845110889201963855998675988624302061171269358726552604382080061570762048003886759117290110004085169539224174771897770149857997745060111856374863173834367330590725673740538140145020162373515322839273380836089181533375066654024006747491388850038527401699439279486030663730539135558546998252734172424023235066532113403414683939476851242819014003726019058031475883502500890181663232609811034555451990627573711500911010428972219460420565363672342241326257720802466243836518802406979667709354796888173956524629812007845450963142115772722560634942166545594706477462490841320280691098314650573490529265775327850834861911074413686452712864830623374477118818217704443171462210926344876468283789867960048753416090215266323439900691146341336548655084130360933989619012929157678087648349399896821206494237492648438840077116890395785343494751647527267319787391993874942684783098155162671594233385622242828507528776895897558986868515998818210491603147214021735437452765657615139148087862732534741359987451027389480547415249552708370859908014905590904559827820842681683301993157382152378865085594124888557018912785632407961517157765791073772209011409893160946882675451142152194789453379185673373225142044057794839558185047326621105015669731851970310016161541115311117556654934560860478096532228137359113850733595199236916105582087672401060207915471263851528802811796112616186491303941047314153012282095583304357021772506609438979143849741264722621070654334830674524858488623649426256327086362132382238611769823211109176364929304367971815516046698760896994518940484800496027287658357334957659295524784271949380358608829374386184370959313044386427189364095885441106944603133993787956381598267513061746857657642433683574776091222761288155110463258806963707056886008779990871711961202735289098217195153516425385902051997893800761527154263917002384203502440017563949703868260945714609712156262058015997717978648568842233519798107539421)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20770772142470139824442782507384853,20771009875323865203289469905420323,288959394504172196780884004,2367161405736433252528250470437,766334008129285576809480287614196562318130034286051375,170161143778169461150926210684360343601,93547078051767582522187787124387058048439151378486,51427412423214623895754581127555710809243398301990649949208637,14136070747070592427108763076196769471902449332074239909740005037506478259,30506011840789780536712614140756149,85080896432399603802361754343008125156,20771505126306263556753721259868391,115806115217127634131175490288565682164218960268673212040681193733861874778360,309521317247553995839914234,383169927915438325887851871053598931018802057270149381,2070073923553399467178153263393,2476148492572930182307738698019,421299389349075267984132935474863579123764506285719335492242915632,118874460913503217455284119032615256786927638755514802554872022962106828429977355907678569,4197832094177280363,309521907597321788165472627,386718883310033793459107046207852026451154513482388299113204433333,20771505051339579931934955896979899,29856974733472189069180194777514428,134469569977220532463045815274796621343597138559426,6394066680789675035790530938964282870632614627691666193054731370168018548492846535667363439598791625939531981412516078696552175572495777019065713151]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 13435979352843647892713937328624649872335243710275112601366380870996497494390367973186822872875038653826378295537123652338891471969324627436128694471158257193965312066043784299519542646932866184099363568887252619685074348641482686161188714593135027772116974558362166182516929940545165192434667945546936826197411700170535082440492142231436907502673400261484191831213864805611984524679747903207513797956934248013155725912833981284319569112069999258634465201481168862585592810544190898207830417134242079877217844238663376543823065780684338629945876032975230670926291930883542926418431323573777062461381364460533110287784914121555725768395266539121057439454744404679034072740034128309630481623347775794662275949234087078737492294759395966760404314607715363226531311015213894565191179455173936332570121417254958711707958853387003471127856563654856225736078071012644469909947804749188935528778758173041667547541448564499852001442707419198208294945800750011378630747371605900745837113170780639353253539870004250804723338184152713928600540128167716787371521715610674752961636993996720848485674832899606116676311219461693574653362056048512418548111343163540088132579328503838874091414676987654870121509943752165620210706895546068383275282903039927413915860672022326994362097457349167584704480223206715734490183514000809523273529515178746031104999177838227886729175684171098069283046103857610845447842943736891439891481798035081331649797435475194742414740555381924972217197406878261396579931181276160384645296067901625563646030843894028277432167784749256637392872341607954142296576211023571542130012692562230065113807492852254502653887945745583975960343050321243683757149881803978303591578123442003859284085185551955407518982414060449448162626662830024814656925978784527979803839249797697945463982608140591975614600740119347016596130379315807504626372994460647741053083369262958273513438825886699494232312708114845142838340919522918817251718802259369685723471396385552317947760531073179915675406755779992122015408003074205344836108403392066910965949038668177372651555750874582918158154881650175456785398352172479594080392339218242583855612097866507834206009985647692457429374489237020952041729948802727345575755242277443404853728235305980203431155567827990282270455627652984080809463177343958904191342191649802092611117903371115781950653672114987762731200766697677706053654293770362728038585461245476697536067776686370899798283196963695097660947252379560698497319005531822571170738900583331939307785245581318922942221967464791946421328084863831603699556464472286511254273678727826500257962521193843616607123978348465310285137349171169841417975508418015471796513667649024157535275052275702730738173135376240722584493760436080905624063032170835408952409866830335516485188703797269484094114246696660533945404342512105053094284632035236117227172283020)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1279545450722970522794575584202046189519461,1677034467512700373543152785162905922912872,27586226269962689858565979925824165,236611995357477056886263443175060718359,236621487644028318372981568469512667930,29075095441968912057115,162184964378315542895138662998074639132,5689177227842784199685588382411881165428699847652677665621,1725594573617015677137300180199798302307331203254635523160588620841901,227305210901653616742777775,5709671410667501645775767665948793918762566578,210791923901514509782271151418944527441932371541843916461339976594668281840591,154200671083579236570820226838581625820,90258074347936747348699676014863022778758171870190,2297761800542049828148806173680,309521317193286483294438386,28558900489821163023976310447588339,421298585708087347437133928520970418918146007955653246911887361023]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 34096868438126111607981638799181336344036478814135828540761856098659876092666863068400303714658339458094660624554005577850743555277219200380620921527127498673155566419821833262878549192541929699704467272836418699712300338814943737283355787046411463537059556153048840794494081541454665362865719566166733707740042423826859647186766849018931889942115266178310295522381549997737748455954555663367439987851539441861100882536112989069150374962117105353112238441321091378820424244881036890527161751977093976780824748376580825933976003358905283983579073777701218462847190865229908562740820339453645835569041614424812603481350332374971695250276592826401695285282643783924638540103101576369082706102841788151907267371918016096333993550169596615101782763113575946955074475086534177284510905996425951202489990261629776396228863507679794308151777850617833849350528462900233100334240441540042076987608655034319324479665227685787862945833200340859162643430458893514437057816963687719182710869077305404465726270210046958411019511942161087031594666881266617051891173274963616928488208924812497086022572988903694607562634050459130118681391148908222141728755790479506701324730944997567498709608148670257634860028509354207876710844793545406765075317712985550591243044066026859062416949600101789176741249648787642296656722766492281810017391676816276314986220084775419557939710158031730267784052515833810772924036601068205753100797894616743445620992449921649204182857843785761631339866507406884132047499100816198380106110602745433157693419416726383030400830471291977975074433868118065881780589758308968962091029908019796761136403679742320873167822403097665813475113585355723396107601012921110874630193589784065100344510317853050505829225035228984599389168007560724931779338884494706730324648131411474333254592462435826294394737265079946680742298531340797680125515891924026943994222658159784443083823509407914098058588689315368968563657276898956506578425049988888741186346580375599903899625705847961485947565134229694770178906359645561267757906231869010780229627077333798977933592449466101144609760862005289646082712179392524918821609060582889864234489969612490814617738227008882456740065210776525901235587557676169431416866869830331043168488346645654617484713048363786477458531148561278399670397791465028197546416596937870503378560175291148441900739486085984765572772005499209557251430182698154180327007354643327054927031189818795273186250254200720673901116892239797747074340382788183750374472103462747419315564784522613641497111430876889707949303384700279590486968068218563279390331732947360683216456020388080999500311930047816781416248786081467234078446982200486098230136694690835794626971760068335830807646780891540946074087600122136478647516635954751377322826482254479051663899742170831299165898139368694705993235249429309897196240)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [5689006617256674869731608087554980035573076694030583874632,8251972704830270848738650541472343243308713047,5689174235052806355339772103938527711880669031341453263963,421298182894708402114291888978387494754413793352930709136191439989,421299389471537191758207921534716280451048585208277080189729948821,1366696284591364784653412115331547983824048,34643504541972847946087474830394574,1725634065726391386082311899460179678719450788915410729077308987458862,275159607076763946997125635692680594738,30587141450186330066371035576190259,14136016815654507963168706517558099076932291751643610485451871455065589044,2198774960039219646396269217078,85080896432399607344208680686349731128,4305823912199505234,14136475146270599686705683081423080210880424624255993432320940499951601058,20771663541514236550072381660644772,170161467454786049934808116672653575595,844473450087489449193753854885419324611463765635458067410813421489367930446221398396600585261210222904831]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 83457652762529989337408138586728634574680252245032711655882853367678293758132204920720214103834500904435201671054765629038679850783376218632758685542273978643514235150779425934798680625802612147751925721617473834069441420397624699787111720292737501940985625991042697192420583618012378516191564470662354467398817047976423169092633223032829636573554709114947971236270407428719911951902384545222835024921101282846453773962114969110038451919105280627878392739650492279942059097069925531336395880408247903347584543447195343921725269598567241595237447501734295472346990519513524312211223936557638296743180623735404083877813461138425076201885526981176265577312635194584800581641579598647779963522646643503281069190502113701736282517982749908448636761694294440342542036489527395391655399467185556203197929714585564167384669850838656812647238229761443073785053115450247083941622814963196310892131719721202783653811722447859099020623523793926776219091691558816314428178383549899154176557647762625183264542970549557189234630646319544323071451893140870287376007211397569328139465770673656870836831771913393018828966648309376033513663799951785194585709399879474561585412950602024127113997957475757326838007262175013561783355575301317497776519562148396628529580347125570723354494875906824639223129693047582304498980004529767720432191913555985776011360062037541231764996702815653535117767997180419201992641124578220487868335832390917771142416114734170134922173428017553320428553193315745308865811501469409128850922272931218034795327386515222079670204457342371162340741059854865590718337721666032594469438068443006688138450037854815712149789481959026274746754439527281639863762756676352426176559878562143913678465204787173650688843952559796423310263434994668078892362689362373413200532164336332801130468856335873485987174957937989170443301238504794433927435664519079220105732060885117899461585029408369537247549339267389008306678576483089963710191518429684616797694246659847720000206023834316813765918643743513937432536554694572662009190161330598435977482740785816740957304812839821896367399777220133864407639249305717706923249540221198227805950295753027976268726920570613316660573550866338577771071136204983764141621372670527461756195951814737103269865088945790422349008614264946703330956132349857869976258365908249315384246939854916811362437666004843809608390153575284608112560539176291875588057297645721441362846776698033493260126551132831457879789270991889035953034044172756561211965882120485198114568270151274149007783811414349317558873647062350716135317049148318292743587974288657883106140318346180898642286640401930317233705884406776907934233458794265269350714834532759751327928000155001679302689861700684151556771466093258310020500465545729123809608490262310030034501327893196278364667010761224012221708305239920)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1725587990192200679097742494819103891227086395464307920571993220892184,20771663597138697861373962836723228,20771663597139435731136911218787872,3387150241825214643048379270689,170159196122080137613480484889288033828,3763492480676610742041685411365,106350248156693229353967225722731284010,1862147413749195516107245573081217633109550,178940502614059584221759085,562759980084556590592736363305061046272389307714586327,3496097431895766654288593307355,318448676297449982866868634627646839657769451485253382799733223019753937356529,2157006376437260192445321380605954228301684961562984957413873540319079,14136475198928152106697491819447598016897319008580387997663765269112604559,231604609369462829669688090213292984977154247436319437753722979644017784309673,1193237493506149177039867487547176607908136890982748300980792381320449352448526335]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 515028295022387444076483070827619899643290669186421774228824950107154337170903686250261018187355081592394796989531935117534894710895217576989329875946717734893968134213824954147397765765424188389280522104114004981347598478992629887480420039152646569954407226949261264951572717604817613013010482283331998619471377577566803123920356738784570955899946285616789393087071473958072786664599608719786071941611761612336973026307827513321486739122939917482675044807638086640633932190276785628349878586539452627208053453265902138720212113052789048382584237746780026508611117758953492599495994998198549431724749770495904597343874963647791536454076811597744956639208532965524894917361066316725656576851895537752744055749211304615689707618444123891228123877339144793155443187467037287596261335506069542363379769595620279060188044148489781158600322112830096286661843899759194032749787106394310948267808340393353302244773833757081308525228882345388877327276560858046686923628186795797079494926752243481574588675306798293526915260424540459720813536507363466167706931808231293461866740721011672190268346785068904696024081878364068731767529713252297751865837236820922954313712364294743132561038966731335088305225705877632722149847930434344846403539719173872702723031551328232764337467579539757397308577946397650925632576258649918886108169384962300070932582038728967170044444235934003689006009869673379997450170979331062532770531379725709423795999751102980925841500950560075272394325642422470331250355600651890109263178216957022810786529329639418403459680870068121672525781072780401852506339508550613839504998010410562510528666980628653277985154631118956482512492559636817634635183707705984613928086015479322730520659325106019064084867083810819578979330616241579143034739403319454399284267844104324005251750125710055856162449166716873739178434118417617497792382577590056586044478283620904903334546898870693039837168204421726359074460104525875541496832931716120350521967519180274860679206984846236695013985646414794923570804036696207502107633777432848643885361967056973340057116608997548507668587355758124250629903432039098358624316127929801167739066306296311345291411282898780714285861533864069584927825937320653597040635008105473022162994078506236638061972290078514343278371426324355111452359515709653179870245400633097363570093708912896084307948872909489527670362238008004558029962707346233254536078461879980326239513420860813647101083460600075486000659959027442885751591577845767361671566698266401945112197430280955917000915045835767080808304288727465399621883993677851674248543674943451515232724160781149033363182176651259494595035308931155298316905464401120892280789807409570151101253370315307701926317255557061399161940487166230470015433987885617497283579913864750483048673828250937290394588)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [210643065209008871960173644383774410713407759739158925584720381995,28558900526089675536221329599481911,93546988843340275389030909641097106570318193412157,5709682299703567664070817273000123159995271231,2535598632220308038011507198127,1143432118660357444349727765742275932859284320897419562,1725645585262628912186475906458183887886212294642847035250597949786477,10061125052635147214813601842743665,14136488677254574538982967721823887694321361794905405652319906986461677988,766328160159933071083741560898122004142491088207202731,6277760288030171718326652065913458849474909028370297145779,696978715322273232442685178436080498788789,63665085146631585583420354910387880206672175561144487377767034588392688408464505375443426,1897359247655867132643561406630927788326468719352490325923985426924549173284489727]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 497462610110080392399702187651966845753508275735440914577677096262111546951296932243738120745271255225695608177306331310842244021154655556084688865192551419102814680205099746046227060193410175589010447309054460281545911413442081464866904635912864033442814271953824441122637564440069149202693468964717614424436765539200789140183967526835408523595666747001074216104618106681298623249102946726512079979646161824644573502056304680892054177250236873869600265596051210819629838296446623448576177815208337652555857621075967232821349237759712589468280431713629401031474682304747665629258714477819459554148821881263502762069622898715705356985378886600003621042961663271325512475303028511721184938284040252797899890266018333357207081998874175206738915623439043528514716006528098402836667702897352446474377133364261967072622107244697257344087719869191614675249419069630761073572086378950958845106413261292762298916295332686304603062306800980433343042787075058804778806916446802588890255492887462581309104418328121750247201703943086010715152548320341773328212856679797399709453263506651162793350052520918702551585607891291026911340567747241276367649806530811002582978952767339989770893267732710993220338763139828132218819958786565646000175850876470544157662561928695585068571224391366032096286379818253029221149929585060045134426961694782194547675320542817281391237200443407463170427522609807161163633646194022531122851066506351609888234100739020865551040715377577656908826702910331738171176952552821167394905055170660263872300010469009028544569260653839622231023901712825852732574854394852908027402672157556207312765716389562310012220653361438021445877044148725731475659483944493521062295951787544181134925151435007221078285749011925771506988990678698968226717313336099878345475381799814093857293960463335556239735374672687693506568146563777362589986092499022910756089731178906241691823042332370168336152878823930665271484580130764817010747719798485448324641300128383267735480853889138189761070310513699049726792938688166020427001714437943464352952358940646247865070421986580091904078479947787374260896358980754060528059215927218278579469430918683009685532671106678248833475116198168538109042837552389085279269719771229506025465868038275451963964431861826552712415140354075628661593856581052801425723122036534517220864956476410845152925914715197377453371465917431956028889377014378526674598403402632795090376566615540464370443715106859202743162492828212762862750436320572406741373300413132077779819665504450804986143684485102624392471903509322223278911544650968244369332923959968591066502853331722379469642837185609099392361623347726782038537508800487714112167785329403135581714181041706853953570931071070494029540823294923800478739455400150953389298775270329130654373045943868829)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3387157494051966757516339890726,17850105091843567815125831564970735,144231542195280534396027303168565627664,1725645582851706921309218007959807746229458403608720167617381320280907,93545918293216596827508197420268712624887538699085,680631866995914133150873128832839021382490,231608033727660340671626850416709205881682784048034654936123976152358985452390,309519841237596600508762983,14136488672318060867019349595269733608382912732317128265247239215736343461,265987294922151439010515888,696981374102783361977486432549151962483633,146232036858951003053596653810914741173,47410214435157072168689673856167147255857683445925428794641337,30830530399284500837764638854007738,23854161020098071025163947332978041288574399662597750115284059844801645566,268409573888082134455536639]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 430264807706291285291071945228638181388421499502878023466190311190925272177482145207894888432270672652320624950914743156046324771488913673776238528553101578764776104524152724242842627439587229676915625467253592058869312981435945896313420646412369828776779414847094032788339601358627590499133127900656474485181941789521709415495913267066898528252949913528861218848775886865355248022673134971652340755127862238071427085150948864343193468933220650307895439412784601572727734992342562901738209341951892729155132885126120511732528399557767273460943898023965413629516364936210763093910892403574190156369676066157790066074390359235742959928123377579078350252526972856386016212433447455476694190954373076088314590241727971606772925011305275249089568156124340797779260561370079383868858606646615195790351915431250020370307021505353881437289159060440646986556377433274120353389205143126581081833322582208618736833703388863399506418297748597677767596797933126242115436228445622149836859272413585611205358271000762590084112477970904953064814517435999894907383123758703987177129936278429370903292068434425855608235934157420179548321944505997897065122511016721707217724102444694779200798084649384594107135711941807016208758823486820689545921219524954985466659596215779071419613323087645047401873586191566377196661164164905305247270510381778177993511764201484063136627502448484120302034621571511741198685347426613288413752899123180055336953978500907121591018059854660889645148103117705120876745964944901114534505249690568359006236323015474444815934088303051303878176909545997363962333466347356834409081151968445582528166616240996947934190372885013375496793599345151660813217218075049485054528328139696125598190362892866620755668388783488464594981277585384512191284222752588389422876547330867194206275933587378780795541519575103335609648177303544923692469566289390720900016806913517222783793067702022705031606523136541409109685191813079274459399955249058753445586794212883301284264181035141482979472469816117779409410569278287360779221205862643716334083550280086446804514216180697723954396951357270309548565008871867610067195171365238043677833481768203246220292213059452306374609124441509657680616662354151901906048937412252340156745791841900020344487297999182707779498282420816120825076454927364038482349662461722555786129179759139149788138580046689624413045214097636228228365019579980135764465923828595334021665696983293921634882378439151920073852709235739640156540471743088671347298591243227848745554866946547263170051063943832451768716095079272282901726350593054331982503160145222294846594792159738416878859675321830869318178099263434510178630489985332695911509779813065524984365982294094244455370298324549143435131929455650180526069593476651091899708628019984640144519606075676720279015179343953735747854049905)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [36454765969963087645697,162184964378315543928678748691175361545,170160332115212391907878313500628929644,28964152526570973050110250131803245,2476148492572930182280358284473,2179035620733156281831045221587,4060590835221856577763650653407,252563705050749298268992849781542276364,24989077542822864854470064651554115,29074608980639240211799,210650095562952505042629140467928403299793794377256725303374826976,1393962747637223442123374135531806716775905,127328105762865655987358516166677933520541931918363136351133755210281430704012987386482175]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 27320386366847915553926834469822083637453514529912686346850711082574157818960293845718298532922973782453125461694754547602923968294754362640829424033097175356166928112640944310982651552701863148948185698683242284624724704839147712354314798670253819562008708937760177904275310628994001513010550228080947103303578945097140542249824781390962677390551780204112384772384600764533006582063254712650911456559582838709842732262901094995310161982631477462016435119759067811040386865839599812458800142607851393448742560787936615053336479203286744887155707428433674673590123793570673842958045898229896859589753129299653021128233593566027413422634631373785974033838465005585825322037905437362427954398197745357819856218698078408504463398500623191189405922208346714278515321108070164369950720807951334221044055589626662553659232781696498846312165547025512696126893590846960349132436408900821255082499563557393335631104496103934439308149351036767874999460626537421534106542479982185180093180609437570662993635441070366472150283858324064333279740151697183148009640201610431777118327253131129920321397739755153502665254169004770349012267700187121173647011692013467713741280545293724024133096677201407589798971923713800575528933835055289320208053378225907818690179051381010781950608197819912595603138461539261970996191157267954636984524024495787705727124393309285653601416724197060666943320354314188127212027987849788680623212481313517619756653666807141784622686643979394489592852155010033981072993162876755971169288035386141316650569144475437552281170956435715856909876754336011041605501089401941771046325711941119273449464047357958351961343045997306420680658259761085538729368031261703507399826581698290435591819328815848243527124171169686163134095525477344388082058350735805160001779183226946278311739913013574882074891997140029965629297274876974108467424346002637722012906481390326853147101644319305862016543255978585496945952012682297346989380936215240259178354189025303427265348237330317575763610514264760008247769974103914820340956473949469732698274392127936151298726927228409934778197729936342816458478311705508171668514096830975078444596703977885318196841905244052917326965161521888112031338350275353649449316035865083999964784902422453410268049900580067277409010122636748062347334019190557688678219708066782863593269891389778291793568559565728791121628050406108186919931813120735408366715709058520089865687435602581553419850057922843793283535297924234065761317491310193630385209343436801358064688035151665788904223874230845518714204672994643552649580372282508162527852693528583198474080368009636909727290331765062799618462345055277097858959266110901782890322446032757342599413785386343186472432732428707566289026725474555487065116167460844369915883611105080060502446528627224509667308269272800292831025302360995303469923140320891219392879927078)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1393962748367875472442148667154574142262804,866419994676757,1002340077676399148151757280367881810009336459990045200052703077989196873393109968802139754032,210649492961185907921275812232143775363817848551134056756061589156,309521317301526822622416581,3195063060627220296067986999545992865802245697332648484750731210313507,2561504313949180260893312145001031544971772803402945031444796369457008,79291638120817755065834043360287882895715547533177,3222023007294370935862654014633012496475882841755189057231834820562873,2534445628370783436355270526314820358183645091216273910161273786912723,421293361394080479831035663316598868286227707436955870281477967836,573441919901468341226118799515566292602468733194273345211259213191771912131764593029522583320464236007411,8544917890190016727884373761273430733402044591664254214185321794623208081976244906325319264817151]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 654087047246663390646163102058189709942880826979400815110359774753416324005368493964398507084453296858403462688120842453760232777989059508769911649579428895496502272274794553958773299459285900066673604071118552193731327108884894887390321765681685717140771837436737226541983052808470683603565406191881740126514030252282898600916312490079463624429709170813740674300337010326911455883504656618581667310969597834839038443097961073746322087908510012448161269130135926923315776958813151309291090253949319869928780850911760309237457456476609448674830778403394984548462255879623655280739928282198673970970562334700112417582188713127037401683283078089753531150317937271275653745884759946541499567320070421314524335819577715170767290823169797157545031526257998644646083086797160660498906109121964959122805438863343575922327121407374197133135985166310088338537518531141953524515589194250395980320277328354531818222555193370816395114690652473606545207929466295987139655006028461097685092933546644522832432609676441902103081824577729149636147401761272018787993522172897447099834089915488577722728925999520850959153597760147937743798897649610263926251009964903246490631572075384146532591551061666825782540898012584336873719458389488331078511159014137030288351394682347362846974397711471537444566626914714275160445081261939807719253607871763066439363794076181758552873055182477056550818375478818621513641877495746672385007225482243488845403457444134000155679606467817850764610099788602770393438493973988172381645958879665964732988175791880156075930964360481655375908972710050804851383745639636738831394067440885822409927571368204047581135969696603573167431240725925451699077166469446615612277286451653037267152579482325632227219505224431420799274024985346877839831195244363146349575964330515778946529358962632141411562056748606015694291675366834249858635449083246005598031619801840121914949036111025858827259110206601056612301218476788093123009053721480701307633247485711794125258131126070940699543743858774548124580556088874420345103612184692389750587372523655515002710811531611468741932340332588772058521472503660758211179393480473669533382852618508982334721325972099491432717540341455374117614228204942241897559118782143003958146694696501529013590577477403357919098554428010392160928380847279439588148740521718010082751515454010981805801936146405772115081952097729452588853409234431148514468632119084431338259238990839585084029700458394680222959588564840670118390029124187925049518513095765576235323352786933031047886640217380582144622102985683204181226681615369666018997765291168851965472552712733190669542454215176296200021354670979283046052172040286392313813115248449399314144223130031361092354250187003528040468895780692694356100546770423003099172080830866039700)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771544757308350255089959535923252,309380569869480399945711734166630976244083261590645739953395781721,337354147343940902662346210270105934828789771306416597630322135283,34388009956583444467989,5395033893104598703617467942593711546035294537277879636277,5174360963117194666684139170815886702287147319,20771623995141681014752196869378360,357100202031795375168205840460794140888582601694019555990505443738,9946818448224076266951494919852163209087472036,210648689492163778426138041251097604782516587449637165359643939312,5395036890645126207469246746967564817510532917879904981493,109424226574195132780027423099913067310308632403991566779675645996374765623239626449277438,146232605122987748062931783728208040447]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 47698019254088278956171876713093313253433844262619091585477782994842977858808273415716487586067123812651118966288225939990972239345309832587869438971144314678779871550984791211195885464923773045589203897391415457455151045793898579974328922087419546671232776645497149983885610992701068647778788057138127002265132342912562234097049398552703372514875973800483904460052591546804420643066253251667393012396232170135489943390655680689941616456112433855678388127513787386390784523438532193620745505856726677136463099180114093149051699868685993849160662161202152536829111828776109357634540215696121313331628183915767155358822519426704214111202118604512789080565308323733824202413648085344488439086125936366515401555353947212946056839249369527327284426194799572629277182584765821284241189495933022491451449939302555198900001046923315737418760523938185249717705889811892766588006239855018436061247901879048438201476937982857271759573465816023940000578134718367198131739542023355091206966834591587927059726651704479807565967598538893710335026323633816415139542011090355472496211384961007335041598382398492901385914044042544601649592922855105241230368303122633008940921138044155972746732495257364349047593113317719804964611433685388336049287859472650516066879791036945761264127151417594679969190452183313476181860371067689131845922351033774798223848418985930951180219724230155062771005091919587851874610375956872216063814981473354420365193853379585016876783863283276140942102926845546200814831454496867319653735217659218354512904777174979817523508587317709676146879380155394398671987884673404080468713400867280374737915199511702689700817395421739272626594442374206981152219894158837171903580585288573242689620275611289375641870117448391085411848065340053759456656078851286734302826014127450774461755437393949317916622088318830656905156118855847382222186067479906221226939220279777600231923266070821940970419992056606534443129185259123871639119636164177682620783530558325669361826682386242436103990354957044159780533246050699180824055270464670022916036274836759538453580168716902976477060787121698930080655421594333401009681153793490517802947109008911006665544024059186917652276349587556807196832587781403831363456797175971025179549887271541707913143002250736617803925806110561210290207274706560199522816133752120177667741393364886509373164275183109646370602940616605709266686640766642231228663829582422590612889010845398477934116137719792438466065401253048924516164098817964948380872770701502074139210143152455483818204022763542740943545630306766579375383704253819608978456993641478703354289023184336319768853481618521678840129907643934010196619638548584309505205078045287622282383997171144505117122201904293403275552185543468290857798876575751509761940656011492357654074763707320681905118408119845779397342928129452947461537128845368355938433148418)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [25713093093664020577527845849081307328918851532725643857285662,85080734133479679407415410038395654704,5709671416650001142848737750096235078928355890,231611346660263307202123371919487850099646261362385266689683727276719271760442,28558900489821162807697973338231378,19482031696802539786856,36962713820272906142973344202310380865539252009724809868399209,17526081796417994928203347501470413,1053669611143396757917007701444640738124002889399325395,43390465937445029340023979407588775369381414156852427363898120,1608236341222208568224891506894311430656260403665279668703003375770135967467754261,263306443220763848265687244670633707046359587930998716022202487601,362048768793507731675373964487865267520000737002055981299094967139,5709671412660775642841675329738924394325791588,253901430926938898808394598,2535523668783436422144662131559,170160088815503791401106830765908251500,210644069716926034406075410246216990980868964681328821514805892011,46773628245196810254692401023944452720708388115373,1393953442635812761000262585382408806781871,4100244811620358978593323832274,210648689786402922272388702055900233995375950704435076818895557614,7181536932641046921678070412270321456357725167,1630498275335104077387514195751232612242476788607616957847647876408592418195559418,121360044800784801625067333218802479305877108404239394298863328899595813338409452796564479]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 849901204934911578402937786043312507543337342782660943775258121024734116290829524590967277306432490498146786558617094130651922923540021251877888733681342223502080647708405686514289830064973561090252903542699292549638583245705334208223060789773697873765440082242885920313579163842241685535966655398107509819693595509563777306019113354821109826329478730417584657800521010937044019383345320491932686150700363782989018401792035287764806957474788066854420647720731058422323568751980796362584652352719559099574855388599799928383193022444171208110797498378056164749771985154700612217162203254071354580246478140160366743331262946149652148865584833621450900274958667129576808468934555096133397170566190883526910536074522113414146041928399694934494578760149983708224737168714230499892377910594350682231990172434883775602602754808982348413901332966904024110662430210931425027426362374174203389455769388787097620143717496980827433482052343766804297026783733284233714157823924079132741242934509017609138629987436126211673326492815471401891767033975570068972128723444055435958691700777419000781384787810828960026416267560561607679034737514158376212216691629019336213458743499963295177271385814502864235820873735354180492190251627108765649095275184754662624597965954894493991691996087110715344333461020459881567390289129812951041080190250531631995191102261732293810863085828000917747978876558082088037297071557584081654322749011320896744723343074416818018382966497371342330659166866715200012739200822832059039549823937286701731253311781156361526546088560637847133097709960747489492704609352541182271137750056734137201035869991952798837508891793575702033880483602384474443449418811878561910442943523558021025164463024815468890728862544196673748286707749263435505320839636741411310354181777106601506268473678815522659518813693897695461586983947976750759443699187834562709088692477004068136014063788986030538441648730517988377524615621884254411178819236859239960344891990905988193120619843571129262522914942156840067268113140493496174549311120095562439650267700266040825450508628804671639513262693919025312992607646501829324401999544244867807762229005213611802296284717852481592849867160688686617361035661252583884824023125466538680630166772816676535172347421639901230762005967500651710270669995614266054060313600739445901207572627121475529463419769703746450108877635962575235794421709019317864264984141674750800745371072875219310286117743385685022260608657558592866911160938071882141777948788363779451322922958278093795726748672452351743107404021341231692544555380956264433139163842603983973580227411301818906905038183822571016489585790332441184483840084029886781520533422730752292458626263678743216405658517971381282057378043446685258531408434421418691078874582208087217086109783602123707185362112252630457256822477879024370993555697092846342147907790086992)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [343775435119572537077578376753535277156102149159154332608676100551619400619027,2254111490804156874202529509173364601476157,3138742452291900391002914377385101281933324717020810761455,696981374102832879576696538417925685957877,10385851615283154761030480879703318,2535569614457565370476894115139,46773717464514480085734663698425381218877042087249,658570182937877378986816580942228696264553105737733462,119424728487696345638959574182025580556829651677260056421755974387424635049468,625333516094780784310821761977352423843776315764266414017877825023]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 313933816913418088295645931252426921565765676687524368309262918822756421268035749001788452066943392312648028750996154248782302380035584395336444327474888802587589183247532968464950506886718679920182347619058981603238151099608665627598732278075206578033079400278393054109871181198985219828756430575576555746386824963883615992732888855139145518994448297609393032338615881817653541619617758865378050777844244120093004479913561068032950362718727815460571417208317580966325507558374154092806970204064044704503203569659188757565965686549560226191863851340862207380862293744944924638026225837552822727484630827102278716475109432530423979514726865208872233844938420146680495152435497442425238754166108011442808455239507625107387384363692718761135770035189447105303159827140623672875006278833616316231852046893864539069700110961281396881262429910748478312799838707872661808877785519475622485687258669803819735956427222146861139908351748635379528878670523799061050216131833900171016517603435399980987537503959367266523643217812224841041029807523650741242194061251467109644631564525578720927120830878698494153600859507932011013673435897222444665439261644050121903240135351496049594863995517460882349932572288806374531573085196078230563949587735069246644848595632640914862819920432314091184960673061383808500102697597715540524972050401809238543218635059599649235454207282736179832234110866962838839692295380198724253786045089595241322955166834234272708792019613903637601463053332820206854197251861355834100084599525843600664168744069982391678226711118753804916724246512225481359913916205407605552350452731268238902075571737757814343500437426537964748165672718791671775899043269232626031260474189877842206158332415430710992326757328202620207975717847620086522557449411574772580181397356060391228665360678297483383336679512459137454620597093179495865948749173920666948270278608478642378782655183980871093256864993042878789733781635873200902545416170681171693648182498099668872939353042856083637474571573529884064036108334178032401681239268159008611438749365306482984780784089967775821546306574591146809243968513352820858108656753657205148103322696215395910818639703870604060891535373106958896776386609966194540212933043588667289943764357611885170128749625993664694075963738853399237142021402343941494443983783270073520833031048179698883107683812452011477240474125697582519457139611189560649783213749848787853259169639513307463385725032410543774720231151024838225394299841076490726780250761973376167033550704742391707476495391615778326617444828124769995953901664835573377856707472838264176208397444078012438267756989662024747487673244098890803750105215037364534633111008336689328542002358182695757767537970675140921723334897348487239256984518696155460086705593751529481372941811235362794636001657635392)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [210648890629213355606990308726474391656521626638984498384474658342,41964774794869694467477829192253332650339430423970523578346992428581836434,210649694711158871833812237395136437906369938610569738858648754051,210648890457499025415339370931293357115934416908288710444633741188,28272734619552291981732510317034560098897739796080378003795919671368112028,345587778496272257620813585654909237964121994875536441533557971537513318635425,210649694416919727987561576589669194695618117419319923869256964025,170083767555988714844323690408210467162718380921553183635784712426470922180543,2060145019929353439854069307329,193445989334196404470044612,28381706620300065380992835142693389536705609227837490606359778077142603724,1393934830117289168279579051821067371829200,1725642297266204343687498258278461818761495700817136899517539217233888,303471227354577568151394273,1043065874530914280464587941594762220809466265567437385091311974789705397754629084816890845183]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 18333093658197980424994152277366661139820613330674878437500054281799003749454930814675311587465647834653286684131328758967208060689139582773857769824142623687233269899305496378633895762081033555954046066206928907132381012604306377393821711158404926507327161923756756134965858577643059548176231851558555490400010921706380997306427256404639347889237549497858990442483414608103399185202061613501105949743695797812728402351272288718651925579806279448359614937668875613702310952419514941637289002312709209252911619013707318639370383374158814132613025753273442132444893585028556499235876872718483012372399694452126506396400196523668889240823229772675650125761590288693540259744788809859045650494804173880177600972982807105462833626364063945862294246759092061556655924802563642813311373801246690972306744532060012179023273587393789723829748262295907277361114997307315806273819977141820635413075174424430565176444533409238548444050622804075116914777500940551560355870226674348232308265008922955944624358169000758742131915426818714008516308644553140462869954043204588211286496790969032677399344285817843710427222909982733703536898273403051667793283972178265341656512406013384143727176889176490585596698455147074622405555013068044390720208395011324141238317826563864773352796476975124169485114047716304741446082400796041455178220811939283297067462599103051537761203399480263039517005280185150684024784014891617777603785357658088210610577277727058626623676103814112402509326752291427016328117604691683823355192833978973752408024482926122510526884326651210569185948221181528680775571951592358139853155423268229432221663019587727451750740388507953558056598175456010159706255357078637423625528340089454758908159395563214247755210078453386425378075279043297226196535379198241848521650087505290958148198396079562222563259200827175183727095577780526191733472303128238295331173206228618556286780929859272650440085660812542619704529754574640384236883915279889449301650172261263790052931548552794477886876974369527191684430628208492291161616246416034161632888611937863532636949745043777309397828158825371314006329264489855278225592022810996018268022743130063933824151480635972022803121447315923107917379737431797913437914475971816516094271355887071293333366353225867655005858049495072363255066230188773461187936106250281930017607402120847475999647171172302564058688863061554801851990260535886368095830278232441225755528738294794865531113440041876382440071346345887466625701604597545600570451588159672401583302595451400581247668739059693094056691144932435423559742049591799881709215438953420265773610682147216209676436141013091548949756550744986488018455515754568754532262522936361802429161359069441967319918482286051346505483401511331316598322141448658149046940444419412787875223233319130029352572374780856516557)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [210648890457561882408597741833633600029537386283188695300519155953,25714073890810174746397197849796944283023450741585186950404377,285335421148453955318241563,1132582019070772789593884838958237592607005,83968790560857883665128205353010952274606923972343530946844969,114737691882038942499511123993601401563862595950944,25713951386955915216850536808512017001771154373228637547059555,1053644765793973547315362121225319403101574807970929057,2823644389938846408869714370983831301585614398048984725980262020836819775043066347,3783443383625230885503444670957,231611346660171158946913384381127171825423049734106233481208246804371749657074,25476241667431425252390277324102132,277816521605200270749173371189756320245,83970850510247154452866273639989266967123696349417774013798911]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 25049879407326234160544031446891622729593150727788581321640329354987113016171868646313632340560664906016326358499759118787624815660475598438860829484698343913498016245914114465388322808547989483575194022433340862733392009205091290818493878968194133152425226768794245588966838999802118065246299709869585134310052878181948093996601151106039219631805804274268095645128027466485987414267229771815753689340700936366666371055190182351864949892478448779594803232363738395950438681484669615820224571051020382548726962370100143730959711066215239462959417643702419306065946741218236501948081268063882549634858026870082199755476998352872301564680064897852870565733300060350319447125044939653296464350996417860610092661499747509201595487813977679170253549900154863324383582801979292636871416034884039566907456227583903209443714264344580523916163894661567130221750259034250044151702411911005621227548580778132715208976766813063585306590856003723220576341660176455660316959842581684267737445995357408945463418120802783602698798550561824198503785368144365942661000413109719672410360425453569900972288058311425001136575724492884154779363701954430739786039321663333465979231984916018312502404370746406699711427049469467452942854687120991850920445236701878842057132136372727244492112204547690734237561664035428460549514803157973487531813806966428978097465037916775338460886083080358944256919725897036615864282687031685014762714515731274100854367962568936850370207100840934857501632356558859286435977810153713013612975863765127263970044611158043062781202099291311482022820792671493856831830789124628587986669582378453026602365435918884258037841037726273276376408176574604644426855868109767719535633909232013231191359455488576634709054983641443360330689204844768855960281826328174806483996461477944568452124977022669355493277307597978090709728568946383798487879057521089299570940601055473298717159648291197179942907288211918899315560190221552121011718296868670978530166569950393071103142930578206694464112357617835482267462337612927683730905574276088146190302242757287468923289693943754346484990139115333580874299258180684302010394823557429696310263400768018541720876103758120964028509564026817783779063248717695016396980170580628813666049273143022941675332591212766429166785937783370886051091524424571208958789072920522270321938767740951344102670564530356565985502018114855053731550478129674965477262954796969373944689282625227696799961137533335747505795765982883643693750939205803045163525071267898389014328916657869519013842356459450070464717145165843273313467378425389256736087325641920347278103409538600085524955936768095552162975608735120586827123406428404310165643103476896419664973889806612229667455320917067750214615016003009040406579666870318063697729378922642723377195785674098729139207688877385779595390649791638257155155043472776978224)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3783414369405650210799482788485,3367337155829680722554127014606,2535598632220019807639113587439,19960030355466986186761991059462899,2535528504486714880661361875700,42075580175671683744189388354147636152489123260943440566074525310295399323,9342832193727102974631672406507512054626492092897227725745,2823669719568795013335709704880525070245769338947602881426885520316655542045432773,76536456906851589942263592389483601785915447481822236602096591,3083193270099087852752558881171338500326045878497626562728307844566353326853512157,2823696865738382093078496484460194765835143734127847709100736655322133364598037494,1023738060108657673233987670811897270023034987291892735]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 8207150706219723179008680864695192840335031717842762315811538952815946243110265813655749607542630940368449819775117580729365822283278062095736855001685681738304938870035574331132801525067881272590791288979714366799048993431214896017602434754300480777013335027713561608274770579892487535915261253259955550921281994506170982073901928379647597863857470505297608304705221227486932179547297452438092204055518087511029601088524499081240480661691125251951016424437612658560126483341856547102145997007639822548098445485994794350005841908735548083681403612866767469218714444026858931892059012926317154994575089284658066904371212445498954179879689807094122081314081933762972628716725869273711161161144965296945406713606350267787547608340911105300807534912561018876996541601646039587661262249368088722414269844877584859003966173071260282202252367901134475512454527831343955187130756649276676907939571311653324979131012031259822061820162927317051730506763634820246098612390113264779966142326506055795405974392896141986092398212217718014181454850405066440713255609034805297648427760146056424873091016146871848292776805670219261134113317954185792969768731195858136983287106997991283986426258857102453968547056966866754373733260373192594991639450434572474077303647014450859605314439071556048089485351187926235431275553951429144078476968574639277591136102615858070685605359194106202650195365123114601339195883810440878595226919621550077502280220973464238988699977183736171721630871783843352579123070742195913349398530363025981187418033416870792729085159647227864200965905256179140096677340013453330123908532793122526074167599204908019027558023395180364634901791632073623980004054962206118237095593939477023218251156793956140408466782949562029358926350761152644967389084657090523678147290201337255142112745697955011126667578083492094886775548710384504368469621667700968464069549911087539694043055466732337980056544144324668543771747067123938842936224743040580381039100326928951757435862701164721988892642393459278918003150016533357822281926251220169226019469100520123654227012215674417043684516362047092704850504912108499310206178980728807396548712945326240720667140135724472094178125321527450954390994462320270018006769785711659425121718596990170250779538345442143099099386081753485871229713979159551014667428865349252667759900537967149987901889175995738564879861290036752434861881762491119094557297080292920050906481634940514338194756678400329085916605666333273007207797748203180819775069596797487909387542343605492471151830828131850890519543403424953340398000553193511149806203459230563428880516643735895680262145742384545339023190088709427958498449307794913206204156082859587405721059661768939967732739135272312025427372373055501964957281207347539880717829404614019187191944555800968996)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [344676527082164657374467199161474351010526195597500296633328066936148974820479,2535598623364970281461831851433,210649694686701800173216386560419896077398048269341964748095675826,30830530399284500783604893213973940,210649694686638943179958026552432468935673196310013061310714404287,16949894956817395166042256046190450020882210241,231608143818474190757157443542274987576713851895920479146491367341682439151069,15543174378352377511002493613422357474248248099276815774223633588863969058351862963705,921958353861949936829871890921104818762171056764050943]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 427589746557309924128404349062423651058283991530292789798823972946250790543293534722955467706495987938088494468590304048668186699203035783881255006570879301029734769299228805328402516428489226847302947620733225422368510064786939080682281304824337780335954091193204172816875761569847637071088912943195704353301548165167600495307221032983272524087679416624249976631665473256151432194905875782887619982455300056542141736698058661814165116714479565720906804779207559892181578123490502332615385223433459873049613801040103582477080573809564451456942967278999730956743053896513422171564714711895916141599262001682398784803426563075695251627436488368434770594520401881262954947938335848285973654782207907019260560602225023769297651429491189381424935213471510953757188123968622756083292414007913350514179811933940536409345584325593540929977934752032668194245158871754191347569585613888518505407879703682236910273863908054424378618919366212800825004487955681314056368203441047455471392766347920491118950414827504258932984411897661017340085429937887730037568882272035059083838545267877819465175413188998650839795690430703655839369536926480147363636446506690511523167412995658942512189294521790490088231679297941150027915003868196988228488473250972052344700531973642619814990238754373636937919923032779750656234609023301063797343906178186826055465809970183769980816924611279407635460650372065619601564925977865087300794043962705672224425053200080712209133560645299575670283317125132876373950183195151316038202859988715752343712805457889817798796831296274965191409779236122259553057238075598968100131222250113525263082754119829368755897647888555801161566355007442260218384061721971277254530089869448163335086688533432532241045203290501855163676246464259372104328029339268623055878572564587316997827974738076529843204133116100719998451715321233154991756642454462680315219822203499286338793286394284695271052023238161511234470963470166812379788077461527639828328581068380269907211318210887262720334960298023194261426877537427515547033784429820122394343723163121147636347442393693677533760144774038028692848253581363548785245185417207918116047333169281987224354827866752795657365115446734448102807186123050785629308257745374027237951349949338018860099514088341928758089917174609020732371897814944088996884746621294128768914815763170382139868928378909162217915926120640917646097903035137825150168284729708852558870675362082741163630244051013247889512368340425359133675207679059340439160743912789738865107142820299637790623880698330772832871828077248689111010868267298605479188123515781963299517287135547027421945007661151482622141187904912975237155112321291594905583587076695606879985265867935199631430526695336285506418096447171203925324497577874732065717062989344454)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [30992789678530975202189394372976190,3138925035499288909472313866110679141454634707734843809344,83565927869654366254693435583032465133173774312646450940272213,18824235340775347997534425465773660,265995558306801545015483999,295005056259517751550959201,261158970233154638063099491,5174360963117194696409209141979780315047681638,295012141034357510748790376,309521316328595364503641706,3763492480676610742041685417579,34977260815278487690861,345591312190401812982887006099947725663047585062797628031483806722142178303621,4129955372563208105190902816426,18596551996449538072256,2535603466890064579184571408085,5174322840856977451371709639765039052998991623,383170293290853103796066174689722417140712127477669665,139583219716643022757180121281525983346585256877863,2925457011938367357667816000108112960020598533159789468067141404516213,2925457011938367390592524885898693901313210444592213334875989732679559,2965804783280751149897267929865136684085295619087774170632468570759056,377182886458134060153290605522074959534712563228499859,2925457011938490100982542227393862098877804353235964931453708797403061,51428000662048423869508275923213549414223577615191784708038582,696982703006072400959157512361247574581176,24795396738501280456633,35126762262324090003388,1862084285050087471287615643581,15497504150216197642629692290260926,2925457011938367330728686980781483396169753656480627835175965055967212,2282660128310595799843307165452770002195740952586882489257709630528054234639163385,87048562294651247594201085,24990355144091514385934090960003071]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 27479339547435943427150195014071039031345069832254315400627418463679093609371086393062303853509832954257725041977956060237843410803491710949296641868779543160358014165753239474275431233082191024471599536097541273355817731101079369805015144750568097314389316363177866976347002951313275584144361250808228057785244513620478071109014600742323360339098967573580182834071549213483781285031128695938158857254428253304845272783520424104183129207167690312890037310159308540074206960113901256711322146871520422126365864230039785610365014635077505641528287587098231777671409351975624143313182843628341024162658223189175991629412757300649826169246010400477312263744192067199801336607718409789454943855785887136052031995948665658445884175333598804508359255960059235024419347249659111519310667413447387188177216162339139025420132548228318324256400883506487565211564237377277955011934062865037401786235361862484124984092299776130159578611221769942252249546366472308055783830962035177095979778130278606319506969463401061771084200250701705907523309431918764951350008107733781991724538218102408983440365741185942470624088151567173661437557837450520624665378171500501087196304813711193256261122065573473940464677289281408275775885480842855556795578778531585931394692348715388229263947440484929785984705940907624787010962955645459289239309500946123268583691920310262922711837834022316815527129382498947400495084313667657163505776603580446392375447655122587069381464121548760459539910690171185423471429644819072371771304699476706884826114528177848768140140672922349913825119974857539709402707770961341269207774080519617991023429074278991942591192200520720642058731600138031711024769506734431902932366291405877549878647362844363623068224811303087976400419927479646874903207139109875208500083626015160791427157711082575796022690382605279810618059946815886620284863253933871616618523757283521667565727391165480670607321401851919134067547646446045856577734728888510319653597543046803386977786720381833619356394140777256495672901221170754568458126029916000589873824176996454629504700970904730459390001868476002353987027249495986910516415161302107683727779271701860387579778057420726893741368941562074007093126039154857995112880136192637526406415711745312018977604357970072837578982337343229739793797814569084558093544221747061370043583222722728819782072684175328891000884639669211141697947781795253272480179637506534456517191561535253940602131577660730704373251938205712610871152207544415783047724522534478256335562855332331429523059530238543688622404203597398253736015569921751633068621326069527898488767465476670167152721428468856654701965815391834570297587724372708964280413935682892874976611499647683588155623842666881687242116692981311055523439866267593691823830699895742625297787170554923310105748492335122244755457278364185171952686575290341876212443740076819173621)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [357111451652632730801841672458676847845641223175481520917311840326,34536232504480978460744,2535567194687464722361937256522,85080409535697858171204295729114800219,32468539656637070860382,20771663601974991489778396503760991,85080409535697858466352200908467626081,658540951299449868091886277734930964181363800974844048,11196161130149509547426120221242460339930947766,15254035992299359008612283017781431,1393921536620168840063261458843944339660997,19481311094466365251782,1465890276201089980684429844679,40640852871619103051616832219406006203455648708587413039426705831609524430,357100202914512806706957822877860646787916918541629111713848025392,7700179582706016511412253341943068754445467583043720864067,42185199317173407004378601839772713417727850732435368178560711314519810448,357100202914539745835977149507424497632793597703262002890196574710,2925364863281422927907280877783250284373399209588558597022142177927677,1624356272636175504723382133246,20771663601976614497025313698963967]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 674662819171354140337858149888222213965790520688342688644159221221621269683843495877128628388812151194014541099406253978061122188521990129492495821020393692100666504496312794753746985148386540688493064311136359253993777794051347642661070491472532759321641033165063192753557690451951169729877742809427733035067628894647847128736323140120758381411519070535889448314517752872419250372943932008096676699820885510541041020484436985200085791664360031045127380275835873826175580995516360697939699613767461004925103705001719826564139838218653484859742139915510182406512235533471605562125033486674623594600014777796967049685051577663968660109345307992105918645401448812794489312992646573023409718913611964603939766958077310023064120113978638956081484562820463461443912552965879043025111931444688290224290346095174699483325711756095133771392675455796292638920538965178882107086145659791275742391429860609242389139114451824859856431420284002845658417057557878267123260574198015117418343791701024814576545932280732517741248808868805244093203252312906288696144292520956376932977013922459579290677250197875734870359071481911918467951076378072321519069571308397637900105852477526168392541620762551543836084351094612578921948598031125019910163644025757774159004997540763600362445435747775557220773723974648792158025707138561908085335773334407525505911510128750706981763658877082596472997739493059419847635371861740997084646273978821026092908798289486676113754867996470469063147053237339613365967252973682082368808660284071073844050616737000001031304614658467614236174148238409985569898054655655296114562475791239077166641433462045675735600426556559992788397829035728821220983079080347547420938181376266871145795331971694773600859108691956858871669693581218096325263235988414413230922874695341179451325763538670851346607368650713645986664047770232836902226851326962806629359649613169437376092099124365133817605290451774512122810041759953442965984421820892841377332918851957279750277040307782828604676663733745002636094245604814279167337325023664398700961050127075225346657569469381698776246852399249029946052775722111472023594737709679012433271406476014882215752201976084624465759617068833260408829847068238293023535884425038988255436261073859161921171055581765505509861967897214857661677710162586448163375490033712746442799656329731271840307339576188282741898491767959357713943059915232136910216883529357892010071989595351236844832539326598422189979248934520896914770749386207620903389473743691799592065969136919996262681572204511662984926681274168589970142440796434891697782045967460502629186074347118641674063007583152064212494675858070203131640263956465708664600304208505369386399363987390146421428127512573434083926475515201326941975444594275237852003182806346278629907826424813537693050683020088451336900956)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5983572038788865088123161797606243761160524830465726407488,43591333363587989099970437362695560122944420344044591109301186,10385792179650617452506596967998403,1725643944578591484613558327454085463548243016337418800928999443194852,2535528505666423584736447849446,4697645168452268740177225761857874381039623427020833778678822217089414929965985341487324852210538239041659903]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 22790378053028728542693361381293282927797904960951523677629765789293242045065940847526079788837135896682404459864831854203406622383912936418038532511085933649024753284914037431159149078328151218203889526389475208520260104626498107099434363052716780605399662729701500823428606459044578284681963206132833193235208954425417752633543029766959588404857065779193449336789065672608672751515531964500540186204003126348772100487227169790748166631925913870073280806463758531730639991174210149656735555493587469792640586314196232875708861515168035947989639299349426733084875022168019728797760729964371212483985323626654847036054545214129755842958709104848859638983417605358333009549759437001513412934164928922119293579101694491633726115409131248166452606452623840916870090985804083752635035508134435912077025430583328036825109679453864190836287273655172053939634426043805686110344571710193535582487115748260317157375362175815112822319441334128171487652021266621553734456712492759507346170649339404701189504092543961734376331512854795174947271973242390174873227154042567759055961880713829293873858189229351572165030732660727735728332805846057910606796519344035614854463410475605525727722930251196775346800589675526681491128114953043253962374257077098762164294783702883256241986395831450536528456779682359577645137662249779217248463478428685031114697149891381102163341409712186603561002035642657716879868677393810562867970428534595415151944234465482914184606226015636378766314682840429867737047273131216738177481290526479504636177788995526530701145898546570485714845591078309219941637310849183243611259104462709131336332476116155310303337114235661482498390895666608503113965538364822080695671062141850789106354172883907963134847912076346995012075786943393248469160000770230759509343816836597065966610899394263301978975606496725638795785885140978534189654392780045573139242401149275520328295726128571884225173040906722516487580052527427295275698347005347174461722993826863074779841729611055886250257470877984800979296147829883227710531438426043251031692912256593455765510701007735685827820462853982758193085682183690921452031721373317011521568561967088449969068895619560962738059136298646211163359533023804866937615523896879789531045838370656472184405708347171994421005703361466969076087436927978648027122493090301297781555817287938062597335012302003327422200079972150759861836964391816685975894685530851814318140336454797278539363930220145575223923397343888423583846658196828150993660152709027662452759770811253831734196913976204448844629791199736113467240284456396407743518902727923737917984881235075642668847088144642337170156461089902741989519131478003113607820216486605665914232804670694550283266221018404801856906638002631475415504955589)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1862084279737208899713297310732,25714098581349414576122641618295257359991036238559110941304050,20771505123888708074341511910155507,20771534851374907582130056791614710,3138931042638668626297373859382048810630999862037098980619,2535528504486444453575875585292,30108635492477640697108,25713975906877261473671743538504421900182656133045590052758826,297428516934219217846887762,25713975811095559329510262915587206663235699142281367199868399,43390466117042388972689286634156383916373423982596793980872176,620380932233204954428665048541072695604235388105415342726121547263]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 58474540325371532791710462842972631097503501182265544468800708179209372496089232369152510207048375225612937547964245897803208265078245246296653510127824146488107554448265130308453714016626157093023621761542010445457341042970808544574229329102793198056657621165729104563481324378649770744036795627692371751625770084983710176392583923630137481269803277433316997840360554776649454727615121357550820902564377476273008424054388810651691136132887818591544755574820012861271992978670767008674605859410494503898475458071380019306358701264143499997429977460985759375387569450487936704378999971478559943073901926049920153820698053301946291788123140895676963030614955699639650737210606503804652804779788233391821166687845119401529633843411336016555090569218047254162627877658694694161950636485294204035097631024853398070451103856477445767070943810262284476103279008275888136807160302090325258055094797570554681720914294041036402856608519358029720004088435731949746553429531327990974164350855130900602645104312003742156082987385472959410721713599205687770441875223117964164291146087524943333900421078513878156107646828658352631712724503389245026117484264920794721004194619190733322300466562800020119761760073382323280084441107978447412518850085237788712795554833868417398925601510262514814270417540922381651025636321073252544597407803799254548933951252298634033028894653756793501729016871393661300627295750646726341081173864048679690462521275308383072822253024767093429345630670332504915888013261139223610178977395982173583681147657065262004533278842854913844294527379927370216576654392868316078831508882722646287510668367074523352239995961383248535954601303740208496763506510713796228835653990682338287159832668419489418339198456287696611698259885710822046712170348980760991048879731905326146214281318533616929333730359248501716917639939475635314394276616962820676906255013080417182224127998583852223260786203295712232751479112708412414352813297275647617019487149701135767843320600053057987683510858936027035547056377517724650782651772411060186737501656812267642752264694976830017507111305862705099835107414447173440537026479012027790405930502751830396011729790316010727556593090589748909872174463698793808244762547177290525680314525704952478252160335204726559918444708720534593737308566983293830628062121197701317300090418597471567208040621542426221684519037886515075574032743786682872437409470771177752153514339244275324438122313924136403847395498010559706182887061810605215851649769039032822221425971655231043548269830540819789890786099069767861976669273843107978075110537970952487767919513472768861239213604442470735820115365458802217975130432733909930250134078074210443334373263318812735572353307899894230926194240357140067467272153570249717121742786299784933248912)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20284588605422479766244762825156109,3138913062877875894715607941524529529664137686335451752142,286545675079834017578116816,3138802316129805508216078139102645620602040238391075202798,44193934959574524477794963112377617426869598869565169369278226,34536322565478410053395,1339498958115557432478834268451795490367265,25712578169175248003117653980330864713863500090312930722506562,357100202080835232475914283928261245757392495569819223293811943338,170161143213603510025399855116448655275,46773717312048705250148520818883957131351186794420,573433989448411078004136006301370453066281292685210559748739164521465330866482878384908570862528642869247]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 383153900093155988556040046270338854739163893100339120813769587720491447550686940240301384887742414355491115119688383119224069276002253067601859916905120067694323593895119041643943305457264078071050213781880634537989174488010475723614682142586717462836264440171618936964541434706633456355233910457757777364597598029479203443654025270915321255492665790930035413070419875155686430457249035844479974087028071509222736694248134504932809236407997025216734538011998984452118926603825104876415445648851659650552527273864185308334163450570882423482102273175546770368632391214460227531121184322072036590582067180443254833783121689679786033197734965993689609902051054468555465186123144314969675255071834837277233948116612491183027257670532857134167652037480562224499749897293067514785180636712719809508890475685034881008895499837561827283202483518811824890715631388779464902543210022663936544836708995287788824694178348476328374315912043543625831953957565336529409631290415042848283637235017156367957400409694007746993505809730126559609196013137958325350449837903441317199210255648645520322692356749674185238875787831505733438957678222020243574892685425654902186597147919557245052176712200346858231170889531630342173249134491011720033477203555246451052160811242023793438305097980010042439167007461370013045018685376897379831578029934715860292424712107835712174369029135488280049021990993960737310713434648387681800543875930889310374638154888142086876105167613353098816031165891989844756535447444043580212325462804060089122986717355316416726006749011354216718464236881942632720652700497527797206367371970382676996089423390638651169803824665276515111358888070967576559544114261876912737126967068513015005071958935330403030251319754708999945497061219360704496185641118570218777325249967966477131541231609326850862380518599274649212164586949700351433020349329813897653382206649504049612488288955290618138557877472828341024028738216516908395961172658403492494393320456803385926088882538911187958821278909698456703906900157580059049648309011135482437697598802627905405312133683135411062568625626237121621048621636966278782794232739238524062641041341561217045114614521929597026881350925120032361557693420077639296527708773712845630424700536895132046131745528197196795812629240602564270153768104554645755369893213690742501112042879565299225651813258365889646298445277777574015872919907418625082402557683101097423711880031211687972843687824581927511901168040555617681087181689256870865589870978262166390206390082871987930150507677786658550165873039349439063574815620712383285890457690293136712207408341855400569945638488466100676211133865855721208184777867621606724289384098838025090900942438103716923852449655137539843499825268828361532208813124904367613839693)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [383147272008288621948597946458142246329751552370600140,454574999820965605759805645,3387157494051966750932156606683,236630168396481928782963299904695986400,16714448743360997212434284463810785,4340533261757804347915958766114206966422446640137790482658,4340551220689923870051017652993431384108192172236878571747,565753132672174828649608155279417366662553110789417188,383147272008288621948922484820050227442233735951870181,383147272008288621948597946452096436567991298954815718,4340410536542314397336111366291434114704720092170291701991,4340410519004205535492787378836127704444837172128239773932,4305962470803564781,28927161102461859162350,44193935019438362382912173617521074208935374643542533742192879,3723878399419478584238955849969,3451235228192005753576025624616749452774831838779716909836134848588022,253904972629681872006572279,411402656946774236170189139911128448536077708538402249562172877051,268403669200385184256387324,413471373767621662277953789,3723985993964926137249604331774,3723985993964836027870440351999,28558900489820425064035816133421312,2535598628087192530390775523585,3367459261469784698387616655619,2139414281789306021509197719812,45941003082534824286924009231488268715293486439439727134801667413376428293,30831451430294897800409577956469000,4745241893438545873956572743234002783399162585827866363539978629605641,5709682289068445435367653928243667139820316939,696981373615817339213923635121848692041996,9679046146374939158731400520604048405415127309,25713362872745973971572664376725221779711124437282553070020878,302804980446912144599422940148037169734853349241210205041653639460,34536322565486464952614,9946818448222453565214255593264502373018429759,59621714433636843153728,59621786596798494796097,4090301396164705704361229642050,111947934019,4169529558678970041954773592389,873017064450374,59769360522993985808712,30937186684573605237287984791925618482795653372538197127915850,37780733498543997512012,21842746636452204702030,411420333265261085063220101494144201324705452771333860283361192272,297410510623926146120345938,10385831803405642486952454503819603,1267796893830773849479407364437,2535598632218290407786259179862,309521317301386068491069783,2535528504485291532071268739416,1725640651762235560632986509748099371812873223710440541845989873871196,2535528504485832034396907989341,33945450215193973844320,990405230067991939520802384225,49618552527035790075030077518236094156653154719175210946718051,28640030157249989430477396732701032,309521022099574049157310826,143572526677257799496838896751829084528,20771623995146403237001118296861042,412262447948007033103247731,124239058352607228393562359410718467345039623874936,696981372074324498775601407787229225445754,421298182894708402847718807958027760358333071818044658799748770171,85080734133479679112177364690332019068,411425154079573469624190843109615404124502996556836939997584484735,2198845085706867772596064840067,2198847497065253061516075755908,20284727295819214663316008589945221,4248764971648702724182182488454,25713362878736669182992035438442125909015168534852220563679623,80753675133948369265010244809950462089008518064567,2476109800747425235229465274829,401528825054971955626201859599155040047800980615725120857764719085,2911884889947823135979086765477560562742520337412948539050235435346415,18554916981897254793003240806308420325017872883,649561485373487827235755832063880149168137998030137847,5709671416650001142848735684060898821847706104,3237013752236851134919041115006821847953712063265074899450,220753076409361831610574225246384470205043912342268858318131675827285791271423]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 261206762011270892050959491048627117523374466986728485674462979235581319566209514544231483259517024247199889856384798019084874225715556338505059676918096051104531934133526389990363083012796775499309977173086324324051475977958538888056844691028904820820127021350159766109463692628760694438063557096934394841888253136185053419435693826625503880701200015865688558868641689642930686925786096873213440149516974643601590212760312877397334815944154731508201893815503155917202885606668342603669616521482489823895586662012461604966116916083497285403375693259505153687127821617883702010499291999318168499972289571539670513174364963824757152933876809950546071017314213482409917843509310824298052434503359747920077672464850431752826013358256027426921192024906614545065255314399531693528261508635192972562083354786741895644952533862579521745397029551784979243778609309794345617048825124862838189489871484270624136625322576543082705975317202536821363520902067371488263318158128958555140352040967329594982570155325456128448424875034709439777873907323423729024012794388373139405750372086992054339977837536488311638988355966447085040534476521701541115911309586690881725914301257241491047187127433119648757736465872152246217765462568762964929715065942097038090258248530136785060420721246798171990700099024899088227929741602883984966097201914132010941675273477607915962242393454821158411532779973731903452188952660713658431421280693279372400941801551881787800846529463040769495849294748135746303742433933511185530133124189284602493476124528315431764314658568584889086955023983972079092053794484154069942863444105642679732657156777984660751804266723546596931202212581012767857714067515389801101103811275359670961301134826205486483639159695973352211283021887898922899211096956794307862434112301573114233071559271213544082487620790477831045188956447526570486267806674629763313905109251252301981542572683909332609130744431384479614053319269567489456070003603097101245869440712550550755570926273089086595625344575428441084893974446933141676695075347228270716145124749956660907403398794590255558303056214910795219742907247167031619807871049761309244283319710251875084073002447932483422578955138811431782700817215801980073240520716265588928023621429720342926275250047604848866855005799283793631516981548474040115594682188628316276867202488474503322665710699387702082820440615614869009470532126160395883770885956972912544576014614464070905755135374948149183237582353037501576473057073818978141372032830441512064291460778186547097879371702917638266235180203138581724116092227582742259071893066089676325193881710879318291370865421316775893499121863885981173258198440064491119600438907979798671141184438400239648543609242466945436763738858609704316658119065977911887329973631153929788832036629798178595027453826762053479560424378739401586934602262678735480312773117111008721445199602023424260658690490649112085783366672291240163376028375120245890520648868366263926154588635840929672976144285845767915990191057198826207874146533317564868392919265328038584520373668521324058381729135249547303150225291345232537312659737505197321165136779292466334001860812456)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3138802316129805508216078139102639574792314515730771405340,294996496465969952686631454,3367308141019678125708656044575,249912469606897050685832703600873990694,210649694122743441134569286684548190086083059771826353155355372119,25714073890810174746397195191178633999523094405746026078464771,5040518369665793692715454110888896775879977757,1725645589882870028574919199302129705996218108984162320269771318684640,199936415562477712851526000755778188466248133771211007420891268764849549011939,14136488660801940059401285135152246381024380490276436415030505438884326375,628638986867180815767109326607834379832923695953360312165307182063,171899645273911013416563970713572787205949046649100425127455077436155861855219,362036716660036210794985406518427553067674583716298658445546417140,14136488660801939372837295785732110302283429685737628463900061449956289535]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1354123061544454965048637851365446706818373880444802636414802266445538930523519153476187828278219543510914305632937164979088799327579773240964591412547060376311781449963557193515841338755927977988711906248694858621226716909109380887689533854089069639339336685201346362473469917652023001263850470873058741150250958579924276601876170334408944075827119580426898775589403394870839676644998796922667748449061263890271367791071565083775594371332054823185719596825314646142817900446746712600020599123472348486062261597881510953786952561821118680681108504786539723121126326388757894752256984755133264632607268210153355547923971837706072595605052511577597048863509009685693591624074485490031353897918690285076500965894489239758897115150540274297663079670338676405040705250476199781580670491199858304733477522065102789700935436522564541842142731286075340365120771897772561241261097047435644350350371163521545820304914465118256218105346360608911413945684561505893371582345155774742870761522680485567291974612139713091541860145225841259945118525826595726751051243194289000002318530263150413769270018445240399300786613042336409848119276891609646480615154420788516077812729722045882485613378169662266301493772951071937081956907117117415783733426612527749982124742819710222628356370152081783895902934902801989269451404472708125004151198829622131854380057157103220040982604595198572066727129212430648851952487276288456646504712077741175359608177178242322783458825515554889383829450411314572745903291614666539754794818140368501157070818835916108668834493745349677936229991663420349671828980478902009598268163439258683175814114183346091088080584529316495870951939748098638340471354663575146252652811688897137860005824211807687857418074876111681893791938973477624352377955531738202055041223777754899315187112078092248627025052319753847919442704771530132925322046992160118018689466010263624764213034589983861205196123175103815209020584060670593345553067463995088492118429725902102433121214917247440635218960074548427228967432225702661727893922120228421577447389070421760293452390634344336775762460459440614007430944207249246211212619720566485025248097286790759918208948638516258509459034088590603398654584455429544608284571926483115192898611263413995495490630035318179323679093499337656249680567578359894631801931204529988967448067495015339328388724621926379034295899507794455113133914189444165701365050399121844441614878628464526949140146431059356791766705553775303545599633903031237553008879486099676005354625388032894501502156487401898337106870158242326446444748379375546658992872921850417647010926693991898782329181409954496874496456695076268362781526646560221893924573528919947232782512925147266276101772349565231784769976208780402864347098354380709650110572453957046667506107440709819177870269)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [383147272008288621948597946452096436604028892066802813,30992789678531417924047163402218623,24296722105250441700461333371540686685273563874195265543278200112135203980,25714123098292586049900545904656125655278641724893632446000611,1725643944378288250297216448482117085213245030798528989730888311303679]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 14611165494462478422516426413168234531935301206738015983444234710088921611534791896131228560813261226439747237535560092207689758857220222778005301359114690327849040867971334934788747311379657951069197926064678444841599447922812555363546780593967060280128206164282748488636915180825700600309926873954505757427226821464207424937564687685233504497927617863819742538593759398870316477747865837982516830517304001755528017491048632501849459791426416955149807845976005693154446789109293968629033968211882758061004240182237178839280355711829134761882232443621897969751936643266526631306311269906004508622074538905701009173802088379373278182248128555555829638911501220567182762939919534933217991075481518802027916681170674298751933928707362592620513344864907177807276557029966456444749568813828146025282968227740750013852875923151866329346686677063269902323655597787625006011500125252710993978729296226843364950845377628619190494177526891955885462927255399158275269760797239321952407613158746655584659182448240360562448980534394223701184989167467469128285461774611462202167638298607705905785901155323016354293791868156444384026845217037754158648385586386674302228718701961299128327246348928829158968996682388318502326270742765140721402529804205367624937185449009756280473246883635192608367207733132332697263729954252274596262391763990697676109936469433787303334337455121579606697875248244900979943445778289231404106917416944870708225418341870797963792748128679033321983753595705346856330416242988960451615313161326345568466295145427035113787958218311107469093780240924282043953002607216703196599507477638893055430925581681269907903856991164689689527100477925987136494332274223596476650610683780584644937230923604056078751949720537372613225914483760618781829664491680356109974089959672668203987517873202271824055257053523631770285301424399055409164249815995759585851394604999614844826614631151461272614006019837954073574450163473551361183499088943967318163577063786327605059293556361473121095280502556355815005105488400766898554619500138394696252069253150211827271342771129188031781537747300402958745900968127936914780398924720754333546662292917599172283060806843294791535776158241804183367077560847682583236008650611139170187847033353774545119845469534860652300255273490630750604294438996631692116616751952109459525183341223387299436748064881317401710885635537044527833557818184003089977674903229320176257727431291410925944125185288642125541340064518151718961413222689767984809842781805609708398340820995677370741189186658361147735980532311210897125340581340951863794968404899171515274353201638988037082442082983559807693952540967480277970634283399865569981151191434511425827610141354724051833329752906965714534295306740153326646935990010636604561245218468023054900255040417)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [383154944981098481677887526885885861540515468785676076,9813504042794500957308707720564586615788039984,28272316755177644104743714701858884170206295628028483993255482312739974971,3138925055960401045977443689973349171337321893640668639198,3138925047191391221992026180751240175039623775705073381360,696982703574217560393576175317703558426610,3090600335589788115407708328329425771538575296403257475388182132477239310357262335]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 16036451545545149198365138563602871468847521065662129813028805397848264281196401837120122274273502050222132519969812727998156352754713402160802435604134028414634084863104571550392180336471100788294882485956169754317504476699897836350935301322616628044161506586322988108849162016264255608101151267795032299723080378894863050019387440909144125309243734956115093181363512447997739818300915609525719270828575756199651391907814807078825288597514942739010237183607247762228143497891649665548903013937774079972225293441987658341289646639392439646643163028256801293543490227014146537646182049986838313316032482205932289169090456083007842596264304697883464387622791479308973443011415311214964896304088878916280997250482382707856826051531017074953315370768554382968658180244860221266787069993820014470685658943790904784464922188837113863484678380260492155660688219391711658525142392271660241398081521721981306226117748572762955902017559353569418776346764062536842581596927267796237206715347437920593320695937994153079097759568608532187259511817261917735299909247900357241831836935237771173762862182262523530950840399593088916842425582364143589274351332787806237140011838348972574483416068994228381597961655449227189310859647414440000680244162388861715738713613968935627402245910905543805536922230182547185998138335377030312628466821777247690312089879501718163461571997757946299572540449065046109385392144370075908411572432700371491893361272463697790413398794015653395602451176730529633803490753183299090500277417972399172439882850351137208516685037825736917775721424941588513037379059530117572742596099849391076039352792093676686507676708093621158833884700044220782786782701536605746366383306695288034706193064213805641445004130319832720092192127496539859330301101421751381882300335396084591292938467320167968521028908438843345408356782479636406312298697261840429581083689200289350985525157826233424529865024143856761939534314553523745624149900264281622808641354816738857745007661948832717494517887265852638450122381625924088859899954102428889163668010437370471275004836085753836680725259166928078328834379091587278322783229525563036496019537840848459293575953189470712652652452628701576074315475529414746550243066581991612937822894112977668227645231792555227611041533918242688277703825598771598215376426208111657890362397086231332086889361603261113356776563433992841735462384061620632540705945127603521937101977056181412869571467731839714885251864825055262774637119477553607799298371250166659082252054429466593499501249259068759428946067177222060797439937639403565346886087932975093349575418883471983996220005699586618084708167133216659155981836788210082802991531362689208068052734203064216225119422584035380449695581276956964211044829511343777922167437447764704110454634226070)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [46770907227574294671459710260265678291989514613071]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 336 s48 28672 (Replay.Compact.unpack 336 28672 160348226456075654999095835179661210966961949097159113489506457185106453048207367518351454880021137960575717475107168264899543112492555635598477078949818815967027803657702999503621795201898815733778946158348138849994856260133849973941513107690305232557855413690689313521123347434939115588086693736698310360250496440585978735076851433521788509237019685747037888868201369614636564048722367720330531830674183101592348040368438521574668513758511649689074501641455310670627599224012205325769663089321937751171718299498886096959819703554555851452889016821319596890680262071732440565106478213381841888377911597003433176917381712150988721561441332274982175517077742460246115323207044317294416357737371243332185564439173335609326396457485893220063091218600932086025114102957405148514144810673263614671793836228301276598267611897091310177671965113243042754601775330499440265276814908153422778581802704740419502947564144260812229641861105371828768705589781171791299725265045460307766533345204176913192501556763443433711889247901185779740486868700239529285307135977931353833422916022361184216395392332206240288291980816505638072427210164671168038166748344962452571289236040639393166926474517363251753422555688962542964972004495321889516376834365526254017902857215563416863663768952878562273952651215091492668853978678397645304668149108580942523765581113935633520808205750963678785654626890276816006546956138508279865694425323875878754416518167755465749254201433520683809847496793108482404035342369351096497842008819976774946862028733536116601760473448683000577796134332063874273051004461872964664809752560869281613267742695412404926149766346078947241989402083662997657803716050840177260389696844079881961442060185828029423324344957471582276955380107601288944476647131760855215364360611168261719474017878330433653970301)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463487658369570346115072 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 29007
  rw [show get s49 29007 = 340282366920938463487658369570346115072 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (340282366920938463487658369570346115072 : Nat).testBit i → i=13 ∨ i=18 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463487658369570346115072 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463487658369570346115072 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463487658369570346115072 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
