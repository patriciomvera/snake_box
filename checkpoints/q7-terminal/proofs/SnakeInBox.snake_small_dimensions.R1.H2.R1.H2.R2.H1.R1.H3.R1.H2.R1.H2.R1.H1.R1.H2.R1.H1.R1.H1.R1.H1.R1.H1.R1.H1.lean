import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746713,49129230362,62014132251,49129426972,62014328861,278079800105610851337310238,389272487235615,406864673280032,371679226531873,512417789546530,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,512417788629032,244104199245865,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,402469310664760,420062570451001,28725121082,28725579835,3268289863133344099724308058172,55572860989,58794086462,63089053759,58794152000,63089119297,63089512514,282920816622902522117689411,178141555494980,239715280654405,204529834561606,239714206650439,239718501879880,459650896138313,486040249208906,521224621297739,459650894303308,486039175204941,450852653797454,521227842523215,486039173369936,521223545458769,178142092431442,208928955142227,244113327231060,244112790098005,244117085327446,459651433074775,490438295785560,525622667874393,459651431239770,490437758652507,455251237245020,525626425970781,490437756817502,525622128906335,208932176760928,490441517404257,486042931925090,490440978436195,244119233466468,226525972762725,512434434576486,525629111111783,543221297156200,512434433658985,525628573192298,543220759236715,525630184984684,521231601340525,521231599505518,525629647851631,525629646016624,31947657329,33021399154,31409672307,31408623732,33021464693,31947067510,31946543223,31945494648,33020809337,33020285050,33019236475,26577834108,26576785533,22281818238,3664450022650534889795930886271,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,66309427336,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113223659666,266113222611091,274909317206164,274909316681877,274909315633302,257312835670167,257312834621592,257308539654297,556419732115610,547622564827291,547622564303004,547622563254429,556418657849502,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279308438048932,266113761120421,266113760596134,279307900129447,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220759761071,543216463745200,279309511921841,274910928015538,274910927491251,274910926442676,279308974526645,279308974002358,279308972953783,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017925607615,3723878398533908750322635641025,295011697808224143180173514,398064284766416,398065358508246,19797929666750622442888318721102042,468440545136864,30506893365331175986269552153202916,2416735833167861125340178551014,454574999821002989960433896,468433028944110,3763492480381300689685440237807,27585315141255268490995351576252656,36011917996005155180788,28883389355891336869634975299932405,345287726633211,111413072124,102286266621,25475914766627096899847914417197310,36750057930947762262274,102285611268,468434102685962,111950074123,102285480204,3496097431895766654288593293581,109798592782,295011403236843491831714063,102286004496,111412810001,3773395998924552176819246731538,696981374102783361978077160749058582122771,101212262677,3733781917667420008022474756374,696978715322273238487904338121409338806552,236619865813851644096680911161841193244,32470161148251430588702,17282603826867026243898903331508524,295005647095979992025796909,3525793483219698919142050631982,250568889313218673551303019961871634739,297431763849446150641553716,3723878398533872666546276143413,3723878398533872686337485443382,2416739461273719718727813075255,33207976841616005435718,16771336546733791791863159814881778714424381775,4100212171066779974075084869969,2828570663971066195,112486027635,101211738484,3733781915305948501027127824757,11151728447728343269381988608708802159084147073,28558900489821163059899554081837443,3477198968457204100,20284875877634163164006128634532234,3763492480381300689685441286539,2069153403848387370242970064074012760347020,110875087245,94768959886,696976719776319439693567222224401157886354,3723986006510153318635075801492,27747505070471363116819264557584790,3763492480381300689674971222423,1137523998336065093253887359489991577975774741925761433,3763562598521722343127789736347,252568979091303194586183087567119716764,16949764273098238051742470418896503136633885089,646599390230951556295536828013596454862237511537660413,4100212171067014196448670388735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 520873628719857743292899146239841299096407794843604167850958625632178458864118452363436870061421449205050804958076764157090722237264783792112296198878843407714579497727860218691299292655613234721600080663280212802817684230141297968905199306496954040897688511457617104861863192969046767379706565424158809129221882412916922610019448653590177056828946021845745849674666465985117869671108673220918122673911879834862860666586734585984567813105293216624588703078946414710707733595216702102628024202911522803241635828399152249237318352797971292327369563872304169415260230003025146664741092429380496720047032657686425605530684372252168645072011324271869477089953343591984123886323279454225340439674386280463944072362232243854566629522774417709621209701587449770468295480142192423647264678212869725160574206142245044310120702962396455312007700008227705437213387993308532007018762882745758947068558199363718712791205643462458472351219370556686598318611889225265701047509249234317804063641357896326052673705968824962272235287087967108449786444552922233879721141329210633764518360435257973499342587354495093703943905271939872446373228121623178263852867518353998872976957099222291271384509472518546605914418648003189076235182088223742756826900302866581883498284664505530785075597530676374339900628304994750510198200588695307601691538851083391479559319910397134762747851441679159059839004575414316909767250146875180165242974091824876614573511220824841540776442880132873968227575724083918743992641636652331366655005508631792422617781407948290379268301598075433422650690411684784712650648693610501826845058438753034143988700649299492213077720543374845682893689724402805221542128158075795790072741478820429783387121776040904000703252504303289103520883502064237806860872448072661770903655483317569757444670408181105486068733453551857247633262647108401296373826429058277251801295324960442117605929435613418035062456755741351023627577463639909312511723517771480082200158333187447670026686195327949776489001084273684643811776101943939298668784101563991225756280782772815729424699015633636043169399016721726525831058315734029693476926146038487434783999306982669354014103396354206435548012037695966139621465310724613344979251228160274062843014060610544259791358081056379811484521129894521853868804612720956384383247810275230540581158277163840172714133950050189131078580789907299229579269036223282936567915607651356797733178355936228492004700917358686563700747415711135422442626822837500560723304006862750297312181703787131293892382325212880999343595676860355023157901708025604298180708609426017176628664826196055772379965723304152873007799253012189202251368466042084977989862968429833120411919646287193574319797093137525600593246575570980051889577996321604584796479657357631626957660376672341243339625808815231772439170217845714839395802520314698883038200000845076623065069480560542857012544449847313761448872930399873345329558560813490537202269087543741082432236686058051190713925100174473754773501763356061635840418687395166263028067835929531843828060570308765722984548583907782003895795370871171156779104964605121691592899147219776682658230350825017327651244029736368018956936997513462787580279894151399213453404243781782839900627218299292765808142468879239848018754294313806682890096311836821335826813215694634151110213051372360813601608973602938187702554588766069496254226303491860552476950736268813988542407649539759111461293217205017201365127651087255151808212120589013582162340721108193824913366428180025061954365159426202378251248190262381234047999416498375323826755310694910282116991219667592995990984602322913065951055936800587964073775418279218602335171706206494190658292329849339874889566697194069554997699773576192655776449372573606396782604504573334033437074554425511035220787202)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77833928154670248612776262283261611709693693006366,32470107067667943395872,30506011840789485334709264214954530,30506972598331164416485742591906343,3909597323735077416,3723985993964926163634930586154,3050483746679072898637832458795,17850630138011716246702509595726391,111412286008,3773395996563080669823899800121,696982703574168056091517481936670884893245,11151728447728343269381986394721140575955849790,1911606726309908463647973577280,3405119383647818487,3763492480381300689683561157368,162183665868291610893845926274540933940,42789531810380843132880948829216450636045536067068417093800816,2416716486811801264502432109429,4179440331810156906986159477623,637615174067818147227969140177505551970589131085452194,2179001770811017834515887461283,2228558062140731386156382589860,82218968284568326028752923623701548168118575010742,309521907741522755330184119,3763492480381354750475570647992,658572011599364819281330178417845354784299131599819759,85080571636512317136627024050283910129,5959061098736571034171906172838631635731778001966365840383]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 100903418456993709688151571755738753838620284241688710420064854042674924487379127006203599306235542593666189860242422163133041153576670111577325790866663221998532041685950996040281859998891119616516948610095476144333068399865943162313433649785167033212005692370984988503518866172651801523811403480248034296653590260612351882942382907186019704639774034532619210602565442045989632887398654164012253474432669628234541439757808063138942610661619434037476162940025743295982136266135547646827215658801107826872809999519004238314361848600047203984158763690158702702690832284627535797405173097959132301769908753072581373094848136634878476853968728073540072594459675502171905953509181862681075857208522869670135337678748971808782176013576006432075094729367600502110642337772492441104133477051793180670224716363256959422623774733592401076243508076571985073817541405775413133683205596572680623809436828244073921080185575086354130075700054619216898219602485548935813448942293931485008844142164853944024213843756130243809173289109423307750558673794527878292895928817170650002075479476267141449810716681824029035944844153304431057072684803668266648955204088246051255826100507989958109215553650291585902576403408601962104165390819889549554901986209224995808658276913447781966241749054050675279966595310249921577972058444940866622148274179662280757038897016835197239742299582322006975048693928187741434312533437858516268043550328904776688655881283642763515210620592398020427989715561753036912055461017997623354652200108798613443724217717027378586658587859515805216169830124354671720446839609779614286361922643488239543881057917042482026158675671948675360032338614082283740383711522660245034164984293923285475164194307114898305161704000756188677107239489555559684988162987202762392946619550618932704576209258281422181615905694937502278727800605694986971836915867033832827216098462767431767653757927900574613705712242151509687097479166011898658553881403945542994602743651804827851736395567224675285984839654783719074174657011059572902631196287120267975288594104978783813511090842830885774292565778553610846095344168076959966997831009935796037015791012241256919340552881469861443555681207607177233071094667332111541836954751184879483043467458584035059296076557967635096495886093285967582490221925282571700210798831942491121064850833857948781858036207178857856998973529829175298920488022619143165608631430421580549930616994203731664607404712033998329589714444755169347135900290491389360915282796030771353948076022621709743817803781118855298431998435943337490430167591612472683612426288126412530735960216942632448302265337226057718812104230563597781399054402600692361948987251457465603205651350717150906555590954496991671834342050552678186268203229476843749358388770958128806031632182405582734819348357139150692632481928188992916438729411586336252907804083947090821136126)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2466237714718169757560147809283,2972668251002508293,257530126738967899341624370,2535602259293131206185735328819,2468265072335000682,3855294611787322513,28558900489820572764194748761085074,301055737060873274921718932,2828570663970149525,2179001770663443881926211048635,295012731510465797989471420,295011255230437562432754877,2179001770368223919152820294847,637613710826493985860979184989807271701859820009559330,3603145811899356451,295005647204097169408267556,305893801522573226440398125,33207976830610420045104,567352831907124,39195907384,319167042423459685991585081,24795162540335207421242,29517817253581004346683,29517817271173190391100,29517817271175069603133,30108185121534821668158,30108185147923100734783,3134852824983639361,3711348761659151683,3711348765417248069,26861305980577678693702,31583672463447323907399,31584104822205959607624,31584104822205691008329,340930363327552033328272714,32174472690159508329803,353021097515452191935173964,26566410312165588342093,33650104160455031428430,33649960036470056162639,33650104151658132018512,33650104160454225040721,4143711926126646611,3351060798986622293,4215751927441757527,4215778316257695065,129756600833370,402469848454491,411265941476700,398071264023901,411266478347614,402469310535007,411265403557216,27452034198080779261281,391706724319651455163307362,33650680691584670012771,31289353326164871091556,33650536567599693698405,33650680691583862576486,48110946184425621394792,48110946202019418051946,4143764709665117548,4143782301851161966,4143782303461774704,48701314078768254817650,4215848693592888692,191337842972021,200133935994230,200134472865143,472847183615352,481643276637561,468448598136186,472846644647291,481642737669500,235322603574653,52243088967314674128255,508035851195776,516831944217985,516832481088898,4215875087778289028,20771713134087215073809799312283015,2047375332365407694500056957029581749097865,4486062474086585738,30992789678531565876379095108883851,38223563444901229499790,3763488852275532137509664200079,2069153403604909313644324564816465576990096,295012731618618168333964689,2416739460830457272853517997459,2476177509891185314930331719066,2535609505025602480425011156380,2386981745581888718978416481697,2416732202847744546635873949091,27747505066844585657975389919942065,27747505070471363116819277444060594,19797870205724148533510801257305527,49017520290318493097999774412903930128315252884600389406103003,101211411932,104429884910,609134273762800,101557443197612856434628081,12488896484581893238355989401732141638922409458,89161413364885015033610982737504077838737636726266,2179000561737624267297036572156,1023761440254198605476463193811827529338573460718949887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15036759196076771258179184822340277021492100625135278468067835102006736636500914621843095702911725127850499869524614267815987613058213012893696672691833490691923610793622503973732044369463374123660440522162220370147663754454375145149082783613413163054304071063749658099363596794646954375020681229528107933758802951355746764728624711283474165054555871829553155194038535013590128808030938289427463581816969461343430614248378177251202108749355904043877109533868447654389746119105740795453949231482656554491174802128015707976724616597331631046266505279258522500185611030027987765746313522858641933220314090688594256826038875633916445754479719491289422802687892741185121945569115562631071335685276854168083747785116166686204355729347626810783813900220250394151040069568912012558051359101198192874176528059407730480334781902144002576244360173002398969617777076654109937558348987524116668177075060600320675338173999834840378680969628543807758962106506459372564843702558861732796026973667346016332529871997618898121540797085004147477167510801739715595732043286552636288174570494550907065905520063230969304017721461000821603694879681584829005022937852029967791623413463020740396326935322445582195467074573783472751054239667019104692976598661822939861240034182628292842805903367552590074726177816278167562606962158085586132241370435800865000072986126847394113283714272737393732327269497231344842859086309375898501267882331567567343299983518399447944518847312552117418348680174135828181642692472537968724582281366376728760998124118539577989447098014614324152114399560188936666042515841104806449868338732127495616277258869119033893296860447479977888004772860771343797929533648660699788220325650064097883650740630004946488588423015949262075621329236816566989092636602779975820198840834023465595984741346522092302715684744124290925971979527309436205004508857826515889266573341045968001694802966508714377258677960015674605518205629615325939190938678697384838718250121607604748913767659149857151203098498771456507240164020114031580251635030670944486682731921634085733031064945440068155803966308447617363272478134311942062388915242788996966263066308350269279444720468163670545048298459596818662337905237913754341134510048742870276497574472329373733163225749149569552361705866753309917246248097644610813607720971872728326466102062732552350825010477700273931301145146037492912009657882718264367710478670526649758617799124785718710585792384781916316024386533715672294892192210891366921461106616181463516314938073496202600560426056723820499392349039019975455052300918142981643078998819018989832505232588365106767856310677739122275713284352354291197436992152320378164058390270567364267690067715932609387351166436776329815371510095853485904017735051222320783186191210847551285560477646522800029508129873240050983592881220670340540390305995660395404398974804156245523097550496699665026451905686029442121218498132690909034584626228955052927005913660601394480826879921100885557467536870618628904052737431866825055553428526597552316045696610954115595377821697784993460590895373044221997503305370496050630353814074308778447053263301929090838629134379590543861045342611944861980860831141624755588894235820404)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19798018802064361204413032713819670,2179007820014908451136674862616,37635699906033354151450,92082574876,401545901518178664798306334028668420333062096012640814558081324759,20203696715578226576055978371225308,2416692306082340262381890442977,2466271571725911845520245135074,3289475547184520524669162427532149886712633864022308555937077434652459,2466271564641497293737410828085,3773381483992414502928971339577,3050424501049752422387882792762,2466271564641623431916009690939,2466271564641497324523736405820,301058098604371898172446525,28558900489821458297997672529565502,301058541002038669656856394,1388517565720922941721298563271670229899085,28558900489821458297997672529565518,3763492480381030438512956446544,459410703171527897864083282,3763492480381300654490598872915,2069121502376488532259658396730630276781908,409779652293294574445632794304499302516171209415374568324288485267,30912660341609506204669650474178456,1125515574950397651098009421534073988658370132133549989,152215024104507052174380854883442562989,9318494869475087276313826681906664571736508766345911244718,11374692338253528000999674354067571808320526263,10385851615283155049269660640614332,393640733710270,249912470448704741061580530212209956800,1181601951116881242089172329829217628231622,227993065104980429687567604767554526926421371446450446605435749639496374228991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 204433132371031254318890103279850246772735796466339091333867258132678322470378330807412531224325308317602711066367015523036834129775563207843500457513362693063624903692257418774279246763591950646348653123222100580498805167608078690975784628930512008014627478799252876113583627533028605820283201614687493240966161785525596351405662585858384562317528123682569799575881309042208236669151625636702064865952084296456709774454474916491172047042597833655395258810081613151490480858151816773529744900276168061887943062924273955018370323935123840425247372492407717187194589886346607166886452254982614532173024070977692926205633382320477726328950173180360451846198387267978066323175772858749877517626583803188761465328404082797021503952697490835320265916089992505543917204005832029526707226596231571401603482601619166496693998006319067041906522870578334297067312444583652224321311613051553406413956735674736909610842957612420721452711165479025306771036323526098011025557726598767669809806827490808961693961659620104072800988923654317238761287388872193082507169321706778011850939230850254057508316045793562082720424077151472931357715413043528663935173877235024366526205774288818050152605924006229150510587560332112870148890213367712506513658317631052466916490083632934902497545940141915374839491459168895827011025159442130228475960148067898709814286671511029762670751358671184511863910750169085454732762869179793894992926848292420464868366714547949964563859422552383699691437275467201858973399738794206636690712270991614797893756671054131259380760286283858824623827135537817920616071217544652010287472570187894345200012313626894252798601321101663909458082240637094466188293112134986551286492010738708260726329109116407346874037380735534323324453628469457692596606421943353381996370589572456357709783429014404184088225118910521633592401417915617552701256096008877960605670728916533273739638240251529104808152194599255957551520426656134397549682225851363776956585205622535931159835776314024457930418777121526733734365110372043277539534887225630584783026541503438496396658982781033088440631986838777469170873151877221599416950251912387216915558919658654791691084735922844334980933556271213640144246807348502330928362816091843778762951310210758806188426546385702575087045839151653537870481807535258431579242678414200143718774884550350516360820412366527165649928511842125637435141474862728076262880725195920846645940129070800191272451539802813952186112505076027111884148367388749616972212997741313308021639820505187364255913085630901370746658315383320528102516072554540166512283581119233559121802219471287245131315755392076682225740519114750526405979070853761460661368916976717076457552082909698021073401376826807386696654851153617793272555109603866827671522696266997655158077640731055971987001248319130657897982957422130517428255329094983626941071529230002346920311728378052807250505)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [401545901518178664798306176136320941021830133133919159157350864932,30506893365320402961618717065877552,36011990053599193241673,547623098325066,218002235469401622465695805461166823502,4060598090105047969224826230863,3981650504696469727,275160580959274943604685319674409392353,2476113429001218344078231378231,251482546378110312668207416,28558900526089675608296515823442233,272039746142385536235870536,113023686985,3496097431305398786334775843146,26615735857470217368373908220725567459778474271611784911420824641648695628,468448596138317,2846466286233033039,94766930256,8608964318364792093695503382267157236914362713,1137534236876143166746162554587711680593435369649478012,696982703574227489305465317472948042209664,1388496958548881500465190639003944322734468,20771653702083816029053481523878277,125340270211743871329463299127978329438250446571719957221283245291776270256885966626494975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 190393010070379450254813976037635856304549326162333289876764759675807982544804217548430931625503959786465069453331310152130509820135070822728332739095640159005825412876099744582743792443906451135564248438122569391654880191090263196090735216816870861783715797799813325965974453849259624577561665179740378393490104218490156141007720181197193038301585087175037625665891312887308212070462685014316376432262307608455195610230257667958368696410717797200011820593386095324073364515620802425403068981295375862359165826146056363141210421757123029245298758875780439919393434146757710394778859661024592994752132737849455945572305742499898375177633906131528577583416118613642618112009900849342141266419699635677518590234033134638281101061274248810025881084351610068693621601796484836928574854114787721854229649554644838132053391307719445122341261197973675060161823489610157927968631811859817756836276246370362824706261144851471928992031592643879445148869956497656904296470105384722356089647287447567723514484230519447264661640445635194100795675083295012374227295953847139543915410658714109854364506365563898809797320229403455338794078877448471397902569525906961569434412749222874774620282708834326433138697204167345196525846819542796065140737727954361985160265569951903539381877081972911773261206584787572213529067616670892851974596916510326014211366701657108142644611828564916533541263167004256065820006486836104465078476093331787182386644216179197897964368598867829212198081075610374566977408541565729900178926491772830344293757164985561539929212028130943205041478361101267935304203449551293221605601410478784301002520696601271406171468107715749317165118057981515761440420216721331674301922304543599445274196079525601146610455841839005253450233816591625611378386178894334688573969296130725279535302388309367778252716182319941639852553645382041029076607327048112281719297249773869667385099993899304016773065427760103437825605068815302770984344962800618612991807828773514836473895222255774055447577371426759355671333942385609908079037388043288473000635923598945363291417114867810536012244609279003450216692371525540827858069967424477329033178212044342881978353741152115986023965327543148880634401878256224788434419188620662845638872901706776752876863576818680425223093162804759042467269013387507223627175515958398359261118159957949393635712525049700390089467845626629218892739113256594823750090069092520589223620572697835128436407775209470876248270073973702308770593871583022568841847932667699116256891904639892309374275218324719366519028986906076494495445905139630963927495290201653446677951330146094070538999370469212835888334149394567928821391160429629729818262760859061546032790475470680925908920073407336848899472157248676441256647850586192990537161661384657830501077377542376253596973183427462489544221677670299964991535721374353053546152647182151070545155438695604)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2069121502376488532262019579972065099389457,9679683183549491135212634941420743557280864792,19878910733006927731404794047666719,101553901350693110162790944,20284846161028591721209543445682769,4219006047621419924979259284061,4248716608564269051576838265438,3405101791461775971,4233764126655847212,4630230433353636653,5223331519090638732140575235280493901682129002955230550997,297428516934245611226209238,27057717172112606847532525144158761138728604746715375702149123563472690158,295010370129103360006691824,3733781915305984529824146791409,362053791946310293114184182491776436052220724655101412577718442999,20771713134087215127826616226356216,309521907705489559727774713,362053791946310293114184182491776436052220724655101412577718443007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11598813281848094927649577479580360534731751113035711343711989055698012328864773093959526416297302102294783625587821707669787673704623048444404786481158113639669647707389936110497966644655663190459535365386451605917700855854886438747901666330129739601054715537328525238769792399959354789889578642721964866322692186178016681369094186688442493584702125368670923998688906146336608356576769483674548540836655011791521815210509112130105475916910027771508624903902871476725963036415104603627978937312762811730576230224414379932477735917962445426408384760943858950874291807237917127303296947194833134771189261294909833650399640447090398820971303419063169295415536047662297391890790836275243591243222742398848265115745292772011968620645261712437006708843059253863041520358664094099978183734662991343066396103325910940999138597177175891699729852887755352587116179521253956680082693130052350474092060160820381701889465111432844459550347373385597117930627390023663385262003965466866216850271185525694494822747141845745375684445321560136694360340959836767538160764856828336498476616735492203333795249233597446178480477350500008031741206835640462937926026535514280436538232547562832769724430887067554823034362222777638678439644396779765607316949600580323430620227701780790588243716609348839999321339672639939289591569041636459384013661576623488606661796126708872819652472233031657349881083481526989009033618625207094508273284115608063270585851141719724116229232205217299010514671191235525409478644568690081140834745856872419406907909631644416356661547970599580036444672288126510651309539212216365920238967409566010220450579840422168380614504078889998506353645625103790398396786354727684770979400724066763117559899340267839871236443107014847578379004804468725984772787729612612638328693783780525504946192581462992178687336462574528003489305106361986681834281392232757317032229249414254926300952771647198134934141580149819282456104700095292846991526657713983243531199004533822180033467041589448173972825204062234576450987362536853034408155457870178435313807610144375573995063047274982840159212013185360837398526430689075848878008226256738288895686836263021638602778777062010281291186552200471306155666487604409845721832320506477209128844785924578756394036293774423434984877463657781160931274136896109225373330130134448678114994522999835252473716590846226337675731492339459049918586236430080129127020756648424101466385698957601618336964499996870480347588694352827562867310943879828193335655256960944277332807022959779343565732647862752506641995141164183643327268959579633745275155172574666469790653894258348186813618263128835957066623976910281235221565222424132943792304477042563765238065337357957581767620159003238608864234339338580538125314516218323351076178081553731146399406616766235353505222908758337584705120564236473611490841780)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [110339333120,110874172417,102284237828,2337513710559841927693408279569,301054999245190919690525714,114634300437,309522350427347328759077971,112487013536,115168025761,101209382050,309517775202462680950512803,37783526058004213341378,114095856835,3733752899757895970849162534085,85080409446555293239122726224929234118,85080409416844732296273599627350252743,112486948047,3733781919438559667069225147601,169494257635361510844028435956245077278,2069153403604909313643881680776333404282150,33588908374265346747397268000873769,277818063226805817298431785350772956461,3050424506805154587783772380462,3773381491076774974126438882614,3451289530244303698507900294716730321077127569312620158550397967277393,26612432974071876165585884099517784,3535711512562530955135843835235,2416692303573204730794384956773,48414231905841706629672681077569364282674204443943539849960946,20771693319789193640304440762834421,2535592584787088904005767175670,261155133526665655663468023,95841590777,237277583079404843588110059891242180095]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 66826645522659209392920918015549989036705912591150510083892429376747292976180151534154811131425455840877171519535617624666821966223555068498567797398628248399536923717542544677134239669535701099271344799172646857848989819873051638200728725077394408029964308102840669282270249043192765716385031962806761895553719241803366276494227843980417089440484737604297687004267971429588422042818806069572092916066328746564143251057986776690183298594882722426949831602630826455405254820805472055421250732428479315663769056556899730886636812228891285416723833916710642017096673742641582157061302721182554219950830031035939013893940515160676401859940117178982946944455860020263143375312509819542160783774480091641814234889452845448824579058594593069962690998334889253020621607780573308260957162100555674647123067483525978707512395055878039907946889696368349837991473127053385838198449759275582028315096183296867108911155537236646208994926553763090726715349113128032384855178175888775906175844900552738794558282500434542751401081680405073080531146255804655153423039652017169815129023983949223071764885480249164795435877359358256195540884021655261409739355484175303639199451871079504936925037276950446798554181010652688338477100138449854978615937125715433280030996730689070368784416062864697997860704549484678217401432196995628613431397349940668493591298245096502386848766018892604046895265358662465541976370537465226282497997473265374323073739844964524962587351223303224412030406273754307190235611401562787475533300580112711484626595686128738913012685207062221795581233306453707628246159014931158067239761379255065256824369193606842610838160928586326056710104755531261560245004959060201600426391744761867444995954637507619262682196743333317140625326716041804728496773875758596331036524783009250809291211198795037943440783171909610616264882417944820835922546472904917398357883193416391060669699711557868711398300246076500564937772879765048003384088597788082440333864018143999325834967987534347615096465745773474076644118490491807132840758449356175424250605074113925545847727428660702794240771425826333431959962942080935242658725591384646031731907488421677653562037153469980022749165632050927502095736900121067074544492506810841461772069796685242045046275314313147168900117500254751905828933350852629142131058957494772645148251896830683048158713424897561683654902686355626492854851728029007136798554327415781556176632991499340624412489296492963745535447191255066573758008561521291431706213734805653732457155457119580004150006752222148922644647640884256847203447307904415589709718543760060671101382749391987006707472771212733637711095208804941030918246099344559531212575207087290968328147323802339622138544144267228619961971428237214348402509078566745528249264816569074229043438686507882821489504564049901638864903306285578280854917992300119838381302910354442661558963076843903568589780001097086)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [113021459968,102284041729,696981373615926288814909220071280999538183,309522350427347328489659912,3783299521305122741461758975497,2047375331797450693488095628601432407678475,111949291023,5709671412661668187722193006384028221581696528,696978713942792046971073328147257774087698,70525884537775496818356689277560648221316087455457,167502200840368185860295686196086316798,233964330687431858985564340726730333960,637599460694815571328746243376054019078415500930588474,2466273990020326953752115191623,298635670749404501880971080,45941003113816485671683910277049463331306076422939057410730014721523982185,20771653708129330552812377542401898,268413411711560619584593781,302259202013680962824380278,376348697467924992602422122967327798734248846798595639147621575331698373435324,308312096280054001072414657,93181613401333134115239829275640202555552254435270,4575870552166604743,2139414292858685480646556491726,147559967137095173201442305608042389456,5983515176145553587961698303743831407216922363413180424154,1911588588438081488895001272284,33650194232446772453341,220753850550859029701467563077493468816721033835261305319878014014008066449378,1916570659139731802201218576728749392044006,1143478156006551190413177786803154610861250820536475632,1388517565720734768790255311473783020199925,11374735899715272093568058285970131363678920703]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 588886365325632347001968679679681882064107364794444048287298886536059949428126718927567749356327315828642768517969131935258108438024637873840696872458219717040950345239839250626925686016085962016473422576451001265289447519307240441872938393451584895139421637918767855208496563996213635908861670155290245110699919986606947514418977875976493889563981921678226078899584432560123554708569240149206506672140743572022640728933624080554823618461676861985912468593155024038347864812315370784034349273432565195600580611470739583878569086639485866401189028151669851864444027879432198842486887138138922876905978663603514202445951533366253928703987224451119039165660591663784602461522533819879674488260947885969524589795332541084327514057051299818330319146332894735562044316147368898581453745987625459579634784917465079298796092554945260534798741877551897264896363513673546304172554252571908658142855653685570332151100680449509276410512287307836959220217235918312937632710404806624271744693914026196324984583620389134980750119941533459612791825260612783012406735286777539950136985244681261217782438602249082230825179300429582290127637157467255472701430443362696501489764547259105691944816585480679737375785992663962955852928069129063966880734806793595511621931734947939513068794988877887982754825546208946395446287822870327115834627502760226060223067780464962117833961945256170409056437943307597592975282646615865445172863552643217390135203753040973778129501820426906242632109160154615207644380845505924577889148036767160170564696473759236249187712493797110915248369938439050696380521918377632610659929111391901463888600420007885808282769592663928060936676837971632508951004140323797673146891607939033428838634678554242398589998710930615078764405742557770307815557390226856348515424276757126401532723025954158259592763096003290465021311679144371258470360532493756199038547855775670721001754139818627656242761928836614423807621953515894920599177833119725592093392438138731176073903435744803408835028989416311669840235016737610677737147668187914802132091771160491286572723699189355189553679999833406475159587710279937217407292886267645819693737807415600562890762812329389148219465582928222002218391386323421581413764649861735448308795624022300113026822081385997081367712124428572615212824367862790422088542375901981246712915399697126542994594868724840600241449376083590481509694975439413968395014759191747807849262638620728711097760720409992339741795096040078257113293076683239345885583388639937795959947196625963844348215958517499466655839715199768163147340698828459031048328791755828014786876703087267455133245100097492349136936034857874314615905208242735241334042497458575513445143102195598066242720401811335652421450664869931887152610942066892411805727988316331268434472421002118173965269306803200632413690140036506065790292546502412474868728247324704907917733751635643322093597253044574)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2139403405146746744934171713663,45941421001217350274090710968386801771311543465131445822489763449204515045,301051014243997462827770086,253898207106931418862277404904256020715,28640030164507824100883262135345396,36750112053307322605814,295011697808224134318661879,2179001774795568617424694124792,309392422876743044000969966838581785482187911158317692180689723646,308312834257920928134242560,3763492480381408787072151331074,301051014243997454774673667,231611678348548056914145419072022525163363313636307285260668130811418555851019,110876401932,92084543758,1911591006289756746950906421519,110338547984,3909566521305735441,3441099793833664786,3909566521306521875,94768898324,3333000191993848087,4558164037853520152,115169992985,91546624282,111948767517,101211349278,309521021829358088429117727,2900667845796962592,261157642067684695001964840,301056917958749768822235433,20528264756611389824956225522442542,279293744178296237845061936,111947718961,115708043570,3441099793833468212,543216461881653,268413411801764561581711670,268413411711560621195206967,305890702523649436389351736,413470488450011326327759163,3783299521305050677269577539900,538817878434109,538809288499518,114634432831,3367343204000553657863777165633,1225158100005898456216515513644431410602311,2179007815440115920856705540425,4053725690921361738,101210300747,696978715159825763332973810843096483242317,2139419128709628192471013138768,3733769825604958437173826888017,3367337156567550485514051789139,2505891693922505007149987012949,2466237717226872897385677889881,642530211840993306454961979872010243285340,78930054121324919837621354413115837227751898227039,696978715159825769381883039969684073619809,2828601454055203170,2079929089491877701312470163813,2047364698541441415170121905175157940035943,25070326067006705085971742876901744,13738402495404286789200062148796603257789751665,278081423725371495029711220,393664624468341,3367337155829644656380692013430,372358007887384040822153592,411048357058066173695500666,2047372673909416101696358834950747172675965,3477168178373075326,3477168178370847103,4630195248981483904,27585225974511820179247453560250753,1050914915055570513117286236304709528461706,115170386315,3981650504697389462,195422674570632961613409718111743873880056840531283678366714158657524225155489,4053699299419365797,110873256358,305885389230775280165593512,249905248999749882156299348689385988521,3733781915305984538622387298730,18554916981897254793004451798469615983517802923,309521760131528172884664748,2386991418316611182935186612671,3367337155239348846021986361792,33588541916203553834712629387076036,9655298583894582734454872869577159,547622561391048,696978713618243768242084889407971471794638,305894982708713084797329871,85078462236202976420017857306657694160,4053730104537194961,82219102192493999659364072259911539739536486703583,16771336546734197440055232848290257659450106339,2912024774710031152149139443429107735849884042897069545624066513838569,1377619223435895677189892305288946981675505,2525703575124884535462131933682,295009779743183624014012915,102285091316,85080734143383198393100473984323559929,309522645737434879845343738,309521021829358072054555132,253898207106860092090805680271099798013,308309292032646041167405567]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 88828477672850262004483890654170098446400046732118508735178559755297718844960311995042014081527691753494090019143158943401023017315858418360756463263913287802750194724446266969900118881876581113312603949099302399404366516843139795788465630523359179775668821404154841700654123663022192146789270902794700737194197485308347537356742066166818972389263097804626546253650429643291960849508607477905285455749211849585566459879526433916280533360780673283309387724700938568926295014239967548738865950354581308645305325348164630173099592546360226205726875751754361701286748371247804385218594141787596623863260615810844590165415645009801899988883874461627377200462542094170066070682875702774195081057419986592440716310940585628992956290065670521608105871865402052651709786680545210469861172910178928684496247449788228115202942903304382405436777492379722614637459343753584013397315309893808062866653835562696521760930358064002580219341995599291522233159319863666673054305880017875231898084453204972492603597738138601379865669987535350085567679728884889409209966758420219691058922956546347596515128048014302203316520153282871818314921602381677734289294747412370914421679669180575563301857874518485476663899737717721906514527273870333722582079174786635893128589779277662170179795820607973348758613091082022242601616012286591569121354711308569211142874714422716854513122230680589293874634054282321819579272950141266477607395987292507276474137400464486902996924260951674842417007262327443620978999474439582926089095893439398791146375788292777810222393743244031364753617233781082385291246255802438126025012742606261179154853180358317760140570808952968928790344490336266079523801952943515690503500371989450219250043901355161724644608690599780161776630625277496307150475624111263418757966029526539119258371106835919888788366785747208461598376281718602591555622542638122662741023425685834248725151380814784097151368210294597187041618750795077739782328396617974670569728925860678337923790018093899404928437900795266655296438123231478328926035707682716942275442304252382458886438256155787294796608326378462427586465359172000219471363754268326383778415122383070779646644222221980173864531949972912464475862389813924260076823797141829084304028285362159342483623178935004981223113972440988650172749171118911814934909230689500910137040560845854049277867234133555853306454900541558690674953845057492286155721393827171879465662051694867756580309058045708996159755103426387715645939095924325963249383975625840561696053984720469004845228675344919218288984421937043620904105191414505153960084467136762556369623846698874117273287950572587118946193488278982231094877071031431677163126275768742952452097340360907692415585407969847251893520552195055290252430743962440263606705866857856084870767588404395993859945469129248545384290875657093467808417209786965990315316312914545152897622685287618161954190889583081763833062152516336779661830441753199980320003756755132499509508653474324523430658795109222086919976156140890899594887376618279010299990515664498053894761128285124012333984823661562714597356225855771153614007158602717240468253054180)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [393664624665088,195422895305141992036136612923674848917927790584343729845489118870121306792479,516230216621349077870453280,696978714916476474264982386933970236351011,4110115690790947402684741460517,268405146561409287078224422,327668424647208,85080409288095339661941498308821918251,249915715753162150311537458599251681837,15255065550300759433314986623613685945437200947,111409930804,3387273555357886358417650164277,305885979526554850129715766,2535602258555117275268959969847,10385792148216774822712206363861565,2535602259293131199588933607998,1667601506366074035834827643604038895983956476826273225160392318463946609211613797,696978713618263565611306898575336460132970,309522350427347330101256811,3050424504443899282153278153324,658851136975565636971691910924628455465592,116242686585,113020543610,3763492480381246611295070233213,15659604967093457588579049094685311,301058836167914263832044160,301051014117890070554485393,301051014117843888650166930,301051013685478532941750931,557755503280963048415589998257315637538208303572443370052624782634544966275630162416260013271516732334767,229719520333741153487626928,628619994813569410913279474578122854447455074192597682,696978715159706898119611463301403809292986,165506411576917374084186690055894606526,2466273990020489103136084239040,15659604969511309119721916924142273,3733733552221550857218802983618,696978715159736631650144885105955707691715,49820596957657412420562276757851135390795365615992297780552439,5296942204769813923716389674213213649960035224065244013307,23855145166762156440168729301133456901833374582983996203515241823216476934,1600902550082733074491373450307722994349066140808372861742618047146501179988910859,696978713618332922894503631139159767917334,27389014549143529478963116692637975134742248361978040402134993070025122607,93547211785441432194737451414709401635160091403068,295010370147111160102134589,68085388584101934621051108938426811001416380567465705347390610616320205240586389820818578986796196702,227990083132607027162341169468763330996923167012755139055088604116652820669287,2188929472002876404135522214761,658849143133859179823835915022408790713197,28558900526089675608296515823444846,37783417958417406108528,696978715159825771800767841024046118478705,146890079326416481350818090228814717811,301054408534926234663265181,2149306924870283436467314893738,11683935659683107566798729874940859,2466248598445738116050577990589,2466248599036051936410014196671,3855518929074496450,18824215531317459691448955432084419,355471171237858515459169798561938235718735401415243279052965192651,140245480879952466342168472090707633101,4125695326173930446,3367302095947641991225313731535,2466248598445702087253022090193,4100212171067032228439365919698,137390788996295719897672137028689649058737673774042,3723878398533872664338930377691,22717170371062338806881139238249436,4017683700299801565,2139420337929748923379275768800,3260977809439728611,78433863750121253229365445259921335268,101033417263574273024702442356796433387,165508845783009060923389862553092301804,309521760131561166825890798,1911591006289756746950906520559,2505891698054629703074910249972,115708175349,261158970269176840963728374,170161387157154585189711884206973068279,2476164204180790063686679864312,2060181287704392399250813887485,11106947266972926180323288042934252710081471487]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4373107235896152705676478150863195485459077445783376412796699707633030212554959590620394242744261005881464134579356697996538361188132476117332407651651614792159488935083364775619004979015388674511888619927764634113929081580014365419557117626631569773335810421494611194309750501617188603586285837039056721150153842113558819370233501370789145267563950423512668479956597044284058728848670577393937983467881987249049838611958800033653168780910538236488081836599078583508568313485109593995770974557616103514070822296802993625333638489060205947305786915483554585456778724659441583632728811238567731314568785786081781956372240614733300768845579695220393153536820665157577756942574968100780429732383616717088569401901009696477370684796870931847120683517321870099619996798629376144111615579185586574130535316898675860191950611693175859902663670344923930716532444108245458060616212645366759229918827886917918224183101061709163598217946352106317519757666669472403688002281680118273076332716356660780758885218342725176658423398317800235163386999285803680128397495673855856083872102973302823513126324765136465776431598436171818163867943346289715420772407421932644137241877835581985865540941334270429816545294191376902394346691023775520517700148005086496810812403444190375682992704799315301333398018175322099469935728495505335055215176201720070595769405370887703886459979431690038253670201751205878723683369058940889065097456153624802126344210501996434762469048905102319303366574221983230579505211763572431540919635217547230940452917269796308593197143191832710260726123737748003185166154628223322050277690367779180577189351776243737234092215514035133093344635799296773123835037847041168725953488392528435049977859354280378069741470079162928736399050797240478719613746764487796237239844591977148109051310823740091907714652381496372566536688649204280048763271990633653671182005219567222845176746465616718117898262652701687795131385213946573606735269841254379782825153742108778747720725027382848383056595918229423771937654453417499188514576515999972994879282197916498529845623528608200002984819844107161662503753639178428229952956825007556352613485227255782552821785739386528700242963562515339373607149748066533524301247830600479512289508280402447108987702470585734606423278107640920803960220748552681299648987428953385939572218211425887325892547942162416927819445823964987089456128466912430363699224573833368234226137426968592364330381081825258574456739738506160792994711561789809783054732660387002064616002943580258902320693580082877353514464734339627520629094345712617149337165357352642361306690940403682762454931742964139455572306542407102819304827332441819838107863845078900908105895099248896530788929853190020742756525431284372332776978848156463431883679476706010591727193082965151535974609172843944679652890522559883030638522666734973804826305308722697389617449188241147948781369661969351967883827761548462310102479854987799967556169058466669355524360062327895343613098322592495149172823651444697547196997990034155841588177967537940668601255783640164028846911311277563872019966)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [355469362427217700754945285365882709873022678186772022947490342019,2535573240645719407059767665796,305894982168248144163710085,229723652836803212342011014,2228553230421985696149980947600,203564637007569168826786435209527914591252509020044352115558031741675054081358,757352350530844814419894590827556395105180134502704476,2505848169197843091267099698526,538817876075871,202660011499202894854202446692918150298098710209612475415578409428439609779711]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 333706339178690970365848136373196171257544684825356630963803590799353681745201554648839888147197617576488896419722766764423627290279166749278280895763534365969655271547393349975549073173943725065283617593682986019790614807250649062300305962804367826497181091002031098421533047579474830572056621657092736641028930075484768493587788116334710757926157771174098449492578986453756240058406191445916473700033597070610395395860737005444948220744884939161981367117464674324811335775759598536741431591235518052015773173552787329343818362718049750529157311630962940018016094688007099548305178832255569100270374358668263009875557370378311151223120680268855773103269135443909218124872116710177780644754817771503965025090116119073119872426387945191667377396680664006223987762257181194212223625323371460942165977416393987074730256325009110572241819736525024043143933552783186478205762825781206346763866468988108719834540638368790982049719936338646401880641375346904256727449342609715257697688295597976326310755634257205710731829372056227312527351662700683035282112117522917137175135559890980988844475048386663112144183599653919315227158606922280955106481782554136400471739865552590950435838069752160308946597000632758455395381482494344669474745559229137658287017349723160808673471496230727982111719001748896555996665776546891962387420284731214232980419102213037525980192022511351743320984358851844334934533810682014932824499816214866889220562413681623986219758181788122275124837835180992280977948183483304649602642279571420143797881034218110212674737914961471011500134085461829616732984388096840139074571795674438752429241228017069575608628585188735103379057224264634375115326903786722146707095022242212731492975967027786646525241135299331065748851660046778607393752085253408867300333918342337206637383294083259912726826146719870433363145068138313638749119134372582388829512028105987767199226312589596790941265725568244312764741774399639703882181941150119883914316888327232430592285376837689167592186749338297087015780257633690045322011002623178608395021996139781569793828965473224753957206170902569812961830108755176895769944298178184947833036064897658921910610289775957177440075518046850507517533737634733995792300396136875637298607924183220374999273656078116406694490865580848669666809634834227931721521493035410930533515554746794068930555817587440652540158585209090346787943371353499002033232227672945016775355184900628839731348705488675866222868257531304148965538116812297852380279023384913225938822584430203207922535615915058189512671028064266772569546891118137225425007001438827823032597685788037286188765589511871645358357424462360114329274157920003250682113890394197502198546750404313371043770742373361915166099745763754676624567098729167653150354739065403409206630129876958882952207948431166091828213078556705)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [646568327210024436414599111772370219903174906201941776,15659604969511309263837104999999251,696978712888096815043700384670390925534996,85080409377229438570808282338099341078,3387150241382492785279350122275,4486062470865823524,551988664084262,601670996911219098767381913711326005539344658481719256,305886717450398385488668634,3060342537476908858991554865117,224370807334863500763718743044556555532933485987833910315881578421169925957631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1764882303615771897482724006657982475062671689015990175185633629818004725997038717505774662652851763638200565714060316009291064045277108788782317068540990226869298215016984219178447449340561920419100130535494002682339915613239201914188300464816927217737377520925810645111812637392482979415960099649506952114733997246735724922798533319045234832210946681815566274988115494624212626271149345816493427875887507920786387377332811273645897541773805061729758021541340352977204755878883393376500967513216110592565256211070570895013339095088870080313095157214254725734909751945871055639580230736772402985800623270505175497255764807213385166484790524233773769584961966375994507956927780849372325376315491904518500691953719099536575750702898501772575884702890289901979491660460912676490101202425771551946317086288579806070768112063289599338590401377111811340160359362857822227208361308314500954241008133648549155532411485171315173002944661351711749549579551319718648672346908008504674323419128161240688686886452587373542858308010959961535639534025893203763520048431633038332487314350219654755408826362684085123986711970757295369456062202288841833324667052249814983306952980512704552462158934800296416093339179951519109981409652865171027148281446054320757945362784067758047421989382154896594011734485437120548423569881113315914020874893801632879324938949907354285246569411557900501421247201249051142064987372750892663763692912615032809435499298356748402606372482881937878267876068057902566596377816592257015158741102659712004626047239659031791682516916114097960520574173701263094453583788905502871636729282297002795472549793275319273708064944474475301848934059446936116619792793603919741532465914780410638216143492098755018714856666189615453776066562659300506843066462555028451805094795366965253669909808232199340565142094760947837033627439159039628483245198710265014359253168698471407279150125446062619384445407818719668051555240008137774084990869300892877743762416422306886941449142918632527384781931912304476068139063387285319648935333402627738202820522486004634272604587118862612302486030096860022777743775217856455361768109049388194445603403243472755017269818690499691155038433425434407531021140649228722860940029919819134029332459599368305532906173373217743997199658963909644447204298429337676739452943095500501035507676499336015734796449954191488563633089404238164371734192676306104807094465160314057024661658425562911801610725826867186214223591909042929731668868400588146363310608759874184508102658226246994489200149098220978959626407842635851225398476864883757395010713048110347337590261777285477483547861788312102828604582292197307858331554879742776429102309868358144324220730499821434735026884791522005486420473589928529579352310697597331139901226142301148103753433552552103907559543703622881)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [46770907227574294671459693333533064019339030734965,34399838300349620723728113476446329,4630248025539618939,2047364698541441415170712255066095569479805,205376111140952779020607747143664019587,85080409565408419409273415886410098821,3723878398533872664343494797446,3723869935315049426208776005768,111411505289,3773395996563116707419159275658,16815404409903687393688016553646282997443995794,464033369696403,4129922732009881355036944902292,32470161110855148251285,3367343204000643734258934491287,2466237714718043645774659856536,3525793482629348993020049107097,461828554846755164491032730,3763492480380868238557358762141,464033369761950,261150115777978264850507936,227301668694507496554768545,301058098532389076026009763,305890112173789270858410148,253902021276796855387793573,2178967920740494672309856381094,1851340786573205404646491160347910930573480,2228553227175755047148752349354,168165922382542031209002784850960853179,92083497149,3377240671420984715371491240127,4485992089236023488,301058098586432271553439941,165507141783267514213567019254441715914,165506411458017094789034281427580102861,4120019211105230444888230471886,4630230441943574735,3763604910925408731990448580816,2525669720921750189614031710417,8609116764865172951459555762766826943852718297,3981527350535792858,102823143643,168167706273830821572112055185643940065,508976661703661302822217955,628619994813569410913279514215174440094128969337678054,85080734143377154207030551772196120809,295012731600610368238528747,277818063068330149456789276096889235694,4228943418449380394298445015280,2047282288190812301547500559860902143994097,241813648884704646470445299,276875892503018377040210165,2069121502376488532259658396730630276262134,2900654636356610296,696978714916545807370400921198742957762811,56245970363361083835301505745293960294326380042262790145222909,3723878398533908695342758242558,308313424697861878548539647,309521317409670403855231232,3369037809536084225,309518217924320462598318341,3109892780192054758674024442118,170161711527160271948743985524848077065,3909592909584804106,32470161148255189772557,37783490024808610933007,2535607091159018465829089356051,4486128434318420245,3763492480381300687475947514135,3723878398533872721521858095384,33798488866542830004511,19960208737324494452344765805177122,30992789678531565876357098164431139,2387020436816935488611519834405,5885456414713423216697465503677988405023490292771730630961,257530865419563517665388862,1393964077190173596047091837218573157542209,291385068013400438760286530,85080896432399607344244718279998712132,2535609509748473419240485955910,3367337155829698741366789122375,2535609509748473419229479872841,37635573774458804382027,251480184870609704674928977,37635663831053085714770,20771713134087215055784415351220565,227318677565578017557153854616320649560,302259497341747723753040217,2476109802223597352983478249818,4558137662456605019,2900667843649481052,3098698659208014173,37340551996411657496928,1388520224420105243942618254097250943543672,1393966072005891313579614427823081800903038,301058541002001273374517631,51428270743479997838819843187676236007865879743506146632542603,35274444571820121532812,305890847160848200053205391,82955774352,58490900147502390790198005455852808594,3367453216250228667713392880019,763347065630019418092984534629193238540003459373869557,11285380413922079684886694296481036997111720446,4594091676043061759]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 971029402645097037326236749491940003653502840702441322636875991758292994393077917416921608911737369294924086386640694239283356117768076427193917948538179719968279028042302367069680017672368880969244489908749779846527568828993506330717421377512310320372724895021459801851501636527443543020377500589554372538515384862244965566210554071193576981263076828888490459505202785674160609299034060014444383180445160801907286065731867581746843153795083999783977106584510069485470915731017483309294099717615471851804514816098924529945724324868497120215736040209564743341710406900383497451517578935238942171976617125774435533401084182261371381104494796025230482186551528364133934229937107161439021856110155399790047865870193253729318342253370634724347608381936654729911943431925423840884694248963964825036802553450394973345871594399520017192906683683622918764332676017717719071786215899309782751245675932819916389976029296490175639955096285975051162367672755807787483858163062324894877039555681495307840289404382019430623207132678202373088970550955694578802919364342247093634857421590429096834854345066646686799005807535059835818389537774410825006296899223865877933313164973804877263813163684901921742465330622645714131972145333617640551320967139050022216289358401696176041355700588537105874839248540210900304921292107099395220135578782556639439482139190821940912752288317582321158821120846236860866288215547957954387474129840262257210243949518272086812225263892892801199314501607929051479371535518189032387569960660311227837366774472677926062136078194173634334267838409670080406312515607607032243076137309811181623430007648921506048937682476605625905622990047311326532314919555953178182617593293294745722859800570096120454410778983648982223657175861404369182309827739685388008603153626863150795982077030225437282736485465814172361056683196915588054270892941251736753039529360803376479407377071425894739429078240517592457343036718795941614988343150151707495789570723348127162251499445768347155282964667320116336207466293772827740606414036949028543795057428543093224306030707981604999099455807455513266074482023235528322191321345181126314080051955651993257366027296039138601707241675375733709227820704330989337578444641223654966657217710879598966277190429875475687635598279433085130420077993840061431523141616908070262829521224632936013459273480314171518906204804819817802249248591280825180157706462279734210633283751159271221260673763672402172602176988146154076836262070446210949698168288770269835731006020116478578733063561724334155901935268321018272068335409062781414324879208912543525634043701169134372695515774732721604578564623975498333324332730352848815380724228631077880892737873378042499953574092747553849974926550217622436535165046896888180020466314110380439827290409124793690550841102994194146862212362746533053826535852687475027631265260991431744350986471180392898474382232642446869300149822496650434648272395503586346375689878429207401333561999205832124123610253185854737077318760111949027441346520356607610375942530806503698308106559465549229987476140135048846406809837708252094336398236928092458321585487914148688938912798722954937567903237490869242200588962513071305687973807785924)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [208698694095027766174269825506937121283,3723878398533818651938318461457,763347065630008483196929464869096269256593120294742668,102822357649,128159419940173977735015083,15165884363526664913933218418854405305583413936,3367308141019678125708655864497,114096777973,5174360963117194696409208404110017364249684727,2436534410725430145578361465592,253898207106860092090805680269757623043,233954513109755637540777629268199648004,1143497889088565393482041514176965710650688576665824006,6204251408000324397819434540088873963841783298061612493599,757354908203175513637917530685531664127978906586721069,6204251407998584809020867955858217002325504147354171616070,3729330174547209031,170161711725259698357772349279891401623,472846642588568,1393962083591618358769424305634647139462043,4558128864216099740,225993748123297664182642430146966596511,4269801720039975841,1916598574063458259509621684160089956559783,2535602258996902140193845062570,4558164054496521131,20771653705711036570010122649643951,4486062439458417584,15165900697084577683212991300057834766845225909,83566982552875492912991033716283066252025315284022017917856751,1385337655007491021541836324386104377682637578758931021428355314889890964504621892717964307453,3367453212708381745758970981375]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5181967961755828049372937795298139969400818956772155475793181457147574002198923613321580686168627407950737200122426862942855833723733510734233371100229035337763389805657070035995146249000368289478607437467720827380831434962621336605398728439182471783043745302606217537167390139175204426216422740553942150312092100360409370292775788911902161859728328144929989497586335359352076393910995032374587512131032868024676865876525285970848523132023967016825097227276849504219483640278400740412028792482211119316732689055623155577855994455217549435884490211389141479294009753136781049893758051727038126753381607048208425006791404304420744189181200223640422767039894028689796425817604002430226905852921284742361615176392814757357656192976856335822988909262558677954367850372355254983516131135771288352937097538884721799094805480763610755927122399698256505796525352166521912912614729331296914693639169446267967683078493703466680315432266564074476408741920689739933492413849883735212265179865050524451235901597690961080273485536537076486701763634042642824721137129051962988108852477219997692156125410122808861372489623396505806535017561152564343249199886123077024848590153650551708712112156359947287609230875381334315647588174100554317318507869096351196206533362729280497740603168959793497666070088124889636160439722114214218501632107172205958378422053376029982017071176229147810813072220334568508280530681266057339711626915012395435433402948510537525185558535157624696274664618094467470989314875649389765708996331052591437486255778712502696755625958904746486613226219775737234291448041138795434152511530033009478565041344124495775634311636466125517341224964853184141996963012699009293553682815164206343599330525945994157610167703449440766866742165317069365239073784619380169895711110572546871536977747583901428226200762886999520666209786835031694126221431073903752722494029460059290635570294771690851390959360081488373913315576013655503763287466413170854621522627783820966931906639856836097816755839977509925834081243977407930372207752692636542604748000639765430832384166291116342777960650433131104354174334488946132586225586093126319816142349865149543871281897602960950555376487850948014215561135347155318904337674324015275305496550538030990833578862538393941320587006096132082954469989004055334517431614726353930369215975287710141078163153429832517193570577419233261290240506670626455512792227077354640100049987959472125707202276494784450176892640045462527801036145304062894565268800325640101466464310248703604391107116426431566882878739999986110898684909482578788354536389935154975501181012784417289235737761508985332782241897049352264413068952785272495092364860831500898810972644073315712335646248738287446857381327560842448965092616182194815976440145757165273799138133593790453415502113454560569474337624446947310814202454427983269543295427194343269310063231362342661717639956892074014392315076296408868857)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2476109802223759482598521220214,20771653708129330787032541903137999,302259497341730100159818960,22717170354137377332263135310556369,301058983327531287866420435,27747594227541633876106269963267284,1393964741804221002479084519859043618008280,115706866909,3050424506805154581182138690782,3387157494051966750919270116575,3152895787706756321,302259497341747719458073826,757354908202952247190305434375168585555258130792590565,58441194949686898076902,512428528086249,163513948826715592325604758328233831662,2535609513438380744113234324722,35274372424054317788403,1377623212498373719080254356883194757393659,85080409446566175637804836508893457660,4594223630059449598,421299992220591011485236829257127408317579734532641404074104597759,28559821554692257059485352786373889,27747218134252147846403,3387150244924393752633693908229,265991427100954327112658183,2228558057861086761056303721736,52243088962916358270217,3723995678507222218809292893455,2079954478262363281442927652112,3723878399419406515649801628945,261155133526670056931208477,3733781919438559667073520119070,6008056057982337377287469599857928904721618059823445061005,85080409416835059856608916077070036366,3477168185889271183,696981374102783347463882910898697907350931,2179007819424666690570567658900,3050428136091370625695794998677,502932032605588156948688278,85080409278156758284847949072724274584,85080409446555289696609179166680165785,2864621454982065562,1388501613280131897312077593726989168684459,85080734133502651802055275002784918957,5709649635920062280552764076766525960737664434,30830530399284500837738250574933427,733405280515068106928855896180890768400801288721673652,313126546044700558807412151,120903798879048162997317048,10151633632257964753967335595082892006427267026009473560000,151279871043618473493724145106590477321612292140487,85080409327713050205361769213288132042,2535609513438380735317409574393,295012731618618159744036346,6253339157256301444193587759580590797823486352765638553086,302267909957892821583474175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 28194746360363876105012705629687346414272754721813983780581213255152069610827140242113641295037923280012070366825362845982537661945955918331389573798164336700054182999610411112168039873969494003671422023655694278188839232505520346647133173245860269354602785180388481941772991131218987428838011307537486012384705410623687861031252317149352528127083045436451291249597513392177347891352018183860520423961049128137725960989229733009597034931564420057244654012142547605664769453871010556723393208070896707198772400186425935838878168674813567172124055384290711990777616975053786780565680439859607598341309990216211313036926273850930033198709957311193265817882854945787777832603607195298062445766971353462705098334053454516139607752713704260128009046271152683433350327374811982499879789170711066560782190402129601420722819467912711089865559568786894942923091070633833696034063955056442982470228381072718576456997920692979366494764126676948815243176702584017483652318618406754635565536029314374226800798594378423138254250370273789053056063833102302680993249194350424355632646303274471361742677675780797735950772027840064975627162323874539678961725723465201914920922688794015596548122184700138848112353083668909119814333280038022809570707372588559721164720794435202703647859373291298039974897882802810792000050291999758169019880648841102398339973874784157038614411566270426846853158490184981455378020228979358287128974069351914134449324219877585242861769143108203788528027399646402082693334328320837708873829432362388625117460454083743590380188191414902803379731042381920115810657282052322275678813196298669518842619982413042306720504349989250881632887941313349127154156237269558843482950737953359066760450458055610059279816749080336913210391649244422814086264817529826751656752719491046785231593944318505368210287667123361875565129485806278013680052009722285540705974964354513341787057649549554609470574689541249385489306164592017578921820119516189998270583727362671403300767373802537213572610669936351194094155757798934407634360085912248500818281741559500377341078280214436158953115318991870523835942087980525746766304952153593372866923062220087026223030432063398257186948803311273924288999721241175958678391938624338726647464017322546115808874549496451434834736435236777165283911325480284853237182640116014585550229487621246459716169644723287512415500222266400559078546646293794646433967414243296107594473680257920535790511605996542705728407501902270788195519742276659281362256063785721774667251152962056494366676152181451355080841566712111019579587978291052277633498077885232116629016055442406286920179864333638477553702060701556311559306210997004116625270976376746995538577117223701567777438505111925588828658944927943386826322018646576492517442156171130797495363425102462980143402733909953067407743447336474526452881213576866184882632870680118457033518665750996932496555722895273106251245023159504515415035696559907573848620818971020824524885585661372961255154298480)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20771713134086034446171294494174720,3377255186353266526451082472962,2535609513881156660471224086022,35274444560822589337096,3723878398533872664346716024329,309520579431803472500272651,3260969004756774412,37635663806857926159886,6277865081356184566142751337950961747344009166211897372184,20771713134083672740419935598292509,2228553225847157128276899802654,2228553225847193157073919127072,1388501613280131897320932553352704697347623,2535592584787088904004961873448,401548312415811247080608011266410812981394223652325042919037087279,275160580959274943604685319674408873521,20771713129248412454085742837116467,2525686645587860679074663116343,1393966071437825365387176421834016080834114,308311358410295443220344387,27585225991437814779633172836822596,35569538438201992588871,37635880019229707382345,4594197233455869517,309522645683371894986714703,696981371668616879535610481117577068818007,2535609512847940792173610348122,3773381483992360453135567302235,37635699906023689301597,120899075936034172304502368,22717160465124173262914251028999778,28883300214535773545686455465160291,3367337157157936372267916504676,294999742732520198994538088,5517630546505468005755916015984802767719372560547629641322,295012141214655439283826283,295012731618552189046369900,26713858069393739001455,2254113484646190218856530814700524784463478,130939343416618824950044408346765569655,308309292032646025866489465,3621195402294603386,327668424519292,261151591571659518334742141,29856974738309073029393002677153409,538787542871683,20690543876752105810274801710050949,36602664210315654475399,3050424501049752422387882274441,265987294813891301225672330,15254164748946138554231537517637267,2047343430893508856515712272018072604028566,34831632655246777527960,332092512808602,272040188702045547884981915,10385792154261403776670171677896349,169496123933995178130812131365122748074,35569466310229545758379,30506893262560675186602127021321900,30506893262560675186564740404752046,9679220397536312097135554548405518147987615407,464029343231664,464016995135153,36011575443127452577460,295006827147071980487454390,3909313615108517561,3909335605877943996,3909313611885719231,295010368921859365391838914,3909388382436470469,3909388382434504392,3909388385120890571,3909335605878337230,4017487970317315792,4017421996933459667,2720464469087760086,543190959206104,3909313615106944730,3909335605876371165,3549129003306856159,30108635455094245338849,30108635386924524416740,5608032602848489328757095657276252764856268261273988582663916332920551,3693384928871460585,327677014585067,48600638889405387338035026665803874935068672012014,538792912629488,538787543920370,464029343166195,538793987550964,4197618765568028407,2416732202847744535641564786426,4197618765567110909,3909388381899206398,3909388382436077312,3909388378676408066,295010370038993982719667971,261158675986180504375537412,309521317409705596817256197,538793986895623,3549056431244455690,4269685152475918093,538792913153807,4269863279803903761,4269929250501570323,4269685155698978582,2416724942208124122881864773402,4197601170159841053,19797929617176841428231210399313696,4197618762345885475,253900693057180352771141412,551988125052710,309521021829217316309446441,309521021829358071515524906,20284846005062992234076530401062701,393660598136622,2792522055609626416,3404848873453006642,3404862071351160629,26861179837974454251320,26861179837989486636860,26861179837989486833471,340889142701888,2792563859868561217,464034445012802,2720464469087956804,2720363298985619271,297428516934245598341312328,3188794843964256074,1822441184408178196353467166541,3404994014356582224,4629973125887438675,3404994014357368662,4629964329794416473,4629973128034922331,227298716170479831587106655,2900529283439931234,2900529283439538021,2900529283439996776,4630107279459364713,2900458905568948076,2900458905568554862,1584749446703605406305039691634,2900458905031946101,3332927624225501047,3332804475701964664,3404862067592540026,3188689285478363004,2436561009454662877050690350974,3404862069740023681,3333066162691518339,2416674169685748197033971167110,3333066177724297096,3333066162690600842,3332927624226418573,3289422884006664779654913013852831360548199184517700001125435001155475,26612115992504192394536138495111061,7181536916689012798991107872011046213898776471,3441027209422122904,4629977526081433499,3404862071350636446,3404994014357565345,3404862071351422884,2900384138241257383,2900458905568817065,4017487970315481004,2792522048093433775,3441091004450418608,4017551756753842097,2720464454055374772,3296967015181266870,2792359320372522937,1862040760768021310176846819261,3441027207811510206,3440890868369665985,4629977527156748228,4629977526083006407,4629977527155175370,4629977523933949900,4629977523934998478,4017487967631126480,543192569819089,543192570933202,551988661923796,543220756852693,3441027209423040472,222465965343991384744144857,295005647204031185825705946,295005647204097173703241691,27747218096864454389724,37783111678449780797405,309521317409705588227321822,229723652944902799149248479,20771604159083880686265386021040098,309517479982482315373719523,309521907705524752689803236,309521907705524744099868645,309517775202445088764473318,309517775130387494726545383,37783219778036588031976,309521317301597208548683753,309521907741557939702280170,309521907741557948292214763,309513052187373504032681964,309513052259448690256654317,309513052259448694551621614,309513052259431098070609903,309512757039468324679856112,3404994008987873267,3981597723841146868,4630116075552387061,3405128185109557238,3404835679313473529,265987294922175630145368058,265991427100947726281355259,212794558642941571084333052,265991427100947728428838909,251482546378114711788466174,268409573888082164520529919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 892485269468015479628436562982377694811698057135523946627962451643182998139998187733839633565657933882591292868564262761012172645595774612462047774352293910881472946150176698042682301811981091602132284925041052853803435504807995979836695786959926098179701820161905530146040052073106840387857668951791756828392422658098984454831906005213049436748483377394081142385715673963160942956441809582713803629905569967091547966733618537434566459158590049013887982045938937742508078559836833704063215421183481867333488831598376984329392389553699122051094957853784716721561857360176378378500568882495620679547676613435530745988659915357216743222891480522227349407847456657097688745632885062632016799009490782666900651037290922296253326742274507212770774820103513758442080863150583953786164643537109410631970491063041302122395462494429450355508767891603480538098231451083825288092576281098238282417714968785214232680771499008490934100014992241039033653299155677968189687533017716690339182981009691355041228152585978829723168442161614595033630356143497023060222185089161787785143047785822531357431113925557489429348953415850451929468948945505171625460114418197374831717023722259342747315502093071683614006615030568574199214431742475264171874056912959926586476648951372689320514294598851155656416303815204691378350198551453423885245177858706925994781155890709744036818674103194824507375341176651215011828675042037653969415383413050056817528837903401316295829566926615149466228264869411567735149891514554509003481901551586951506977030799344812644639852444213729140047461991699989286792721875057303437961606185490506675851322430885794041561425119096163906936135499607058044079895670476209339491126681201784370139647600869021516354319276296929878102559712961299645607904653753492274799079606593039560988187288858273304467998903218513352390647503212131128484617232643770344297306958494830130448510863021477951445446489854672578051459439458549307944254252977663100926509370707221782948452637742224592243682101472679134822367667865919821116560142079433553483724249471352375791670304116693750597440187162376582327749045734386236177570045773814609054686398346712734095292305711811914077129840289909836494670304024588548011355562061072122940636846876774962327931400049515336972190331247544208559105532658067213953577388250177581568811433254790894736259696862268444229788849642565248074192713453100495764506533565815600632878930346112763524337275026858425974940270937752624328452790326718362658929265925667299423365110463106435914771993743494183618321850748370504740777882841306541484339219374188823584273834848960058595842740419428348956859911466059586684799996005511626322591576192505374551257213432974141374011075050779814518678319141431343003501811517117913694194168944492342566103940371489120133348976466942264050311590469408250873220015149966933141361674525904164023085461111826194953005396804145578417745316130812237649703386528820758151909407722603128990103936274403527310011441143658300130496340336957625218123287609481693361109051404880978037997734775929206849004082697852464992509100317247022401226069053296585534621930530042300245483369379825612830731241223077006831100212745269853248477028195327133073650529340737911656555448912741926192270728643593528941699163750610936241474993352874850073839644096983128118942118212233697900932634315319785391270558474875308660702922247034381441705195658445976024087259259393738159080220926559532164550373682295938602266366928096496594080817347241593793367718166259258478751537894962693050105478202379214341692354759695431280718663550044593710679735923018048426333892114026709116028341417258802570128527789)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [268409573888073368427507712,262354761052225871796809733,34831632582670418063366,30108635455098540699656,267204780931709796950388747,30108635455098540306445,552017923551246,552013628583951,552013628649488,4630252431102324753,4522135253719855122,552017923616787,552017921388564,4522104459341279253,4522139643713368086,285334240503034159461445655,4269929250501963800,4269929247278510106,4269929250499735580,4269929247280345118,516831403192351,4305958048057798689,4233759698275676194,4269929244057284644,295012584026615990945001509,4269658764196851752,4630221644776747049,4269863279804297259,4269685155697143853,4269845698623713326,4269863276582678576,4269863279802069042,4269863276580843572,4269911669321379893,286545526587043738820194361,4269924866682531898,286549955228785302863786045,286549955228785299640725568,4269775323435249729,286549955228785302861951044,286549955228758911361658951,4269801711714316360,4305962459794518089,3188794838594629708,2540322667446677581,3188794843963338831,2179001769039697793960267755602,2468265085219909716,3765255598414245975,3765220414042157145,3765255604856696924,2139341748600321390945778544736,3693261764239568994,2900384138240995429,2900458905031684200,24794892168196845514859,24794892297952102756461,24794892297939217592431,24794892297952102494321,24795396701117885362291,24795396701117885100149,24795396701105000198263,24795396632935279276154,281713661005989285024936061,281713661005989281802793088,280502669871779273676959873,309520136601859309996355714,251482546378114710714724483,280502669871783671723470980,2540322671742038149,3693261792425685126,3693261768534929544,3981522957050458249,3981509762910924938,2540126954376933517,30107626648766975094927,135596509685301224903184765609305321619,223678138114762764062601366,26861179736819384496281,280502669871783687829598362,280502669691635288582140059,280501489100014571170836636,268413411711666180753928349,297427631382417280946876574,297428516934219210062246047,297428516826132819005354144,481642737184929,3981663682459218083,3981663679237992613,3981663689975410855,3945494130235158697,3945494157615575211,3945494137751351469,4017692479480082607,4017692487533473969,4017692479478247603,4017692487533146293,268409573888082166668013750,285334240503047360043430071,227304030166014491901702328,281713661005989285024018619,4143749286165000381,4143764709392560318,34386910944130993795266,214005550966207418919858373,33945342142012089970887,3134881389465743561,230931693140550125918073036,3711348761387053261,288967807336567059718844622,4215751927169659087,269622632606906276981485778,269622632606972247679152341,309520136673969689182351574,309520136673916904034283735,3134819809297477849,3711348761386594522,4017551754606358747,3441091002302935260,3152834207538491614,3729294959841915103,3188924607005864160,22286062947366245019876,19797870205722967851824703669186790,262354761052225875018035435,262351219097215336421568752,538793986371825,3981454772028715251,3981632903649833205,4630239236962791670,3981454775249940727,3981454775251775738,538793985323259,262354761052225875019608320,262354761052221473750298885,262354760872077488655479050,538792911581452,538783247905037,4414004872534044942,4413934498418929935,327677015372049,327677014454547,327661982069013,340888605831446,464033908142359,3981393199377559833,3981632892912415003,4630186457182515484,4630186459329999133,3981632896133640479,4017696910007611680,4017696907860128033,4630190858450252066,3981659311526523171,3909584125302157604,3909309213839208743,3909335605341073706,3909562118963474731,3909388385120825646,3909388385120432433,3909388381897634100,464035518755125,233961733657485314798940380381366464823,2139414292856811978797349843256,3981659314748141881,4629946733313405244,4629973121592471870,4629977519638982977,4629964325499449668,3909335605339500870,3909335602118275400,3909388385118859595,3765255604858532174,3765464512067809616,3765460114021298514,3765460118317052244,3765460114019463510,32173914188804359434585,4197792511221313882,4197726519855427932,4197862859297272158,4269924863460913503,4630212847609852256,4197862857149395298,4197862859296878948,4197862853927252326,4197726517707551080,4197726519855034730,4197726514485408108,4197832090420261229,4197832096861139310,4197832094176784751,4197792495115186544,4197814485347742065,4197862857148477811,4197862859295961461,4197726517706633591,4630212839019917688,4197788104585785721,4305953663701496186,4450068853925097851,543207871754620,543207871951229,4450033669553009022,543220755542399,543220756656512,393666774577537,3981536154948088194,310712679785004512639496583,269622631183768794732409227,3909531332636324236,4630177654647828877,3332995813542211982,3333017807532863887,3441165780369027472,3333035376365023634,3333035391398719892,3333035376365941142,4630116081994838423,3909531336394420632,4630107283754332569,4630120480041349530,265991427100934532141822363,265991426992848141084930460,285334240503047353600979357,285334240394947768404554142,2476107382894164710101504373154,3405110588628545955,2900529283439800740,3333052994590618021,2900379739120742824,2900458903957942699,3441156977833554348,3441139385647509933,3044734649991180718,3296967015181070768,2468265085220172209,2468130931916419508,3693384924576100790,3693384928871068088,393660597940665,402469310050746,3333057393710477755,402469307429308,402469307625917,309520136673969680592417214,287759176700890805498819007,309519841453954130643530176,508035310170561,3765460118314430915,302267467199971058545209796,37783183744840985620933,3188911412866331078,2972668238117614023,3080825021809439176,3044796222642991561,3044796200899719626,2972668251002778060,3044796222643253709,3044796222644826574,2972595670350180816,2337513710559445538330243379666,4215751927169200595,288967807336567059718386132,252695900208876776013214167,252695900208841591641125338,3044734633616617948,3188920201175380446,3044734620731453920,3188920188288905698,3188920188289823204,3765464516362777062,3765464505623523816,3765464516363563498,3765464512065974764,4197814496086471149,4305900887143363054,3765464516360942064,4269872090124399089,4017688111767106034,4305962468384453107,3765398553447903732,4017666091199181302,4017666091201016312,4017688109082423801,4017648513778921978,4017666099254079996,4017666099254407678,4017683713181561343]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 339767815257155830000013416467076034698893495126206825299303984011184342847577591295177062231112053065022134435157082249177272580183378748127713014293325012821468002098373422016905056245043709073815913625029936511663641909324355481778533797702548837833106091031036714303852643458822412951686716365719920268923702158351239327281906422936158355916492022846635590276257144317237287454237654091694524526724568055025205412960753858808691383102658061988208443949469417810746872866565358520924821665218677349763821545711794534255291635673513834654706949274465661010805609422261845725670467783347105836190503140628377030478211831467201345589171296806352442354715130845813370416656826721965166921284214320298315265924456188063429175352097651091433977345358025079744831981469954492922263986339735678783976943728434742488673521379208765770934619942880390451207622135943317923313220336514096424903937229350492272678200837702600780528611476398123307825944135784029526933722750123377229394475941927356182197659509348154964566692523749134589304775774187911722206904079311643531609973518236660993387481843041973291500185655908573816138077679279565309516364542026488640619973501614406008189754254840236044412017285023101010715477806263795411122781407481629948161104892301496455283738504138916593424125775247819876163186759841485708665524762514830738192364493793434019289108616275081627814662453798068425156726388877349471157228259883063121933428970143764739892270150824747166637872082480733466699273938399977617974081752342720280081315872793468797277446425062916893362274987543780217418860851048875386159497908724933344714796190877448172104515774075537223433701586886713587713715464544546915254500308639659805437600301267313745127405716482130448028991284124278549570841726816774885976617812788981136820374062373924989403905457122134723310044671154530076962730053552392371902529822882995341077645248553768187145427505072605971729694433957235336224381743742943080025113408207638362177965681781497749437961069695750714960285810423626547710581478615847374955444741999771780246670133251624456076649901577392515797565185313518722953210309749121496714081879377474260967489921587603003263706701853778970543679081637686495020171544916056191826278109864489186047731124098503072948652147046740159543972055601668809487291985438188293138374879997230203080840005119824714493235226928298327233729749568239984232799833553410794281254034339063996338205744390741779569265962357640135489956531598320497044880047120167866373735768570756671567029111840990395089774997537995445521054694610952236758117904382516560635044310904695695700517709761062931600296941431293070319879665468927418523227838753882310045182333626132180437884876365142384290858066613406947062493947740700134278388457206577064611729214984852126186050228152784510381350457400509726340784633676155197968405599753242493421830433301374383345836478027752137543473094844110897960682676720066285741216406412952028271737382299534008441791232375939920500458692661164206283389586228789140552557819083278984889656843172606445007667283550615502223663457253370745829081291415993944335187092335050765013945663701885387805980918303918241876521879137640547229027749324936442622119002835512099034019181054253200226799565182728696202612417118809134643435294971670736483125548312908247751573781991262611474098582839675433753060981055532228610732050530094949245621315612511140571943469868793076885357421112180725916857362948224884198272469638279152597074817729612071738330469253835043374569290574002200927958034887324735568879720078875669355339729818742427552428511736707871269761847284393465469896624244863022049034297140754869728221111379703882657829784027722531203640102943416677659307161094493178122351684721754995896254425292224850648136294205961360429102702070376188012278155567459758244559228346615786761706638406979415720774625933778125072924006427671719374041407080051031363658505563592576703344279785324286)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4017666088514826752,4017666099252244994,4017630922664784387,3188858635233538564,144901349133823219849134191889670353416,2179005396702870815664835015178,3188933395314913804,4630120477893865997,3441156982128521742,3188933382428439056,3188924613448315409,3188933382429356563,3441165778221543956,3441152570391802390,3441152553748607512,3441152553747690010,3729418120178446876,4161781306925265437,4161763684406014495,4161781306925724192,35274102256442300445217,3441134978205757987,3441134961561645605,4305931677227495974,4450082049675440679,3441126189897167400,3441134961562563114,4305949251964777004,4305949273708507693,4305958076243980846,4305958076243522095,4305826106662466096,3729365358919299633,4305896475406643763,4305949273708048948,2139414284150363155545570816566,12982267467400806311717228552008248,2079920626715704056644019040826,1584734937823747352389596230206,2436561007091750084027724608066,278081128469113808173675077,297427630913880183925649991,288960574339203587943445067,261158970269240612908380750,309521021829217317921043025,2139411874859382312565744087635,2535586537648440792181857595990,2188929472002606168336065114712,227302258882196275537261147,279293744088092273029689949,34388009956585591943775,12982267460147251430062648569311841,222468621639056402794033764,227299897410698060177748584,227304324917506126621848171,253898044223660269723977962673650905709,628617437096413976125208966921281306320816194844504687,253896560878381844193489522,261153657138559822728278646,309521022027578026697699960,178940503226575527728788092,215210638998255837792580224,222468621639056406016045699,2139341748600753815682359767687,261155132806010540784628363,2139339328978659500904604512911,214000090081355298722165394,261148049256180663871877782,1584749446704686358186202903194,143569605772624238988365413941470868126,280502668286327467560153762,166828499292906827820227497280958902947,261150115507762287208280740,12982267469818657986979681966961318,143567333845580147722294597092966445741,2139339328387931393361793921714,170160981231656687144048347234068345525,2060181287704068120257170518711,261158970233207414619779770,295012731600467404611924668,2139414284445511014554293711552,261149820359863701973775044,2179035627817570763241108288199,2535596211121753634608466637514,733369833881748897290611301026061107014226075137225421,5296687759160561050149970347601887023654390181725313839824,709458572396252800792399646074101446956643868134388434,6277724370165843471061116714369653680199899152738939450093,1214212565989171554516800363926843030123247,32470161141624292913905,170159033932141251440337205470414123764,20771623968550035493797628031808246,2535598631334360073257549312760,2535603468218824695829374120697,20771663611648611601989458031817467,4610297374281391633022981579079988678062006164468951036674,193440528647535644902175495,32468071220708540953355,288967954964510066754925324,1393954106114065040293544507804626042172176,15165900695090572202071140444275536405828612883,2367204931050850553443844567828,35273904049691459269397,3723985993964836054261940630295,709458575161567023363306744340053627825542249139024668,2139382852079269301783479726880,2476109802223452991498623005475,2079954477524385385892320916262,421299389471635987807568585875073810722792037668943336407252644648,2535603468218752640433017271081,6277850110828690433699075037393116337434977442547296252718,34536322565486465266480,34536232504485276037938,5811872652448824060516110550791870574097408662850054533953,2347304792507642404501835002695,34977260795473318556489,2178967919116730649118830900045,3050356800613450082207563690831,4522067079435596624,34684058707055683253076,2535552680641041085551484875608,2535552680641041085551486448476,309520136169463166354862941,1393950783449644545547652123200559959683937,2139382852079341359376980783972,1214212565989171578701220236793348524651366,227316080436573298571631918611824423784,265991427100947724402307945,12982049528298380028404998834238321,1916577303738237712725997696316850756924274,2535567196014765604528758207350,2178953410826303723212551107450,32141899810227363570924678478803779837597647620008477081351038,4449939106989618047,298632867258570470497596290,170160981439526634759410255400004006790,20771623995146403237001125813040009,20771663582629964478425108410545035,309521021757291681923478412,295005055701117575633974164,2198842661361722366229431202712,20771604179638571621174652308566939,163513948826649093879038051512513999774,309517479477901026290971555,231605272584206801386067586121604999265342920539245976796799654508231706162134,2535523666421370264075031688154,37044827386399963755485,284125609867331494414267360,309521907543375366842168289,15165454163532204073131578925150573191020295140,309517479982480116350464997,4269801719767413734,253898044223660269723977962672308728807,35273453658931121894377,2535588959633141468272687068142,646568328637391911172658051441375625910820929544795121,24351954225629182440434,20365975776477002337445484609942517,15253837913429559394656975781245943,261155133094205713235588090,33945288105411483808764,646568328637391911172658051441375625910820929544795135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5955685940600496492198068370050704624488805274760828582861801550291976899775730079074810126448716496694128054478987948665277774805926021579201947300191482867065397395347706951302695448521849350011024758110200708846243117783333663228489313515651332818754357704784002058815589313086523639791814490860558463004191349904879929530000016769012655171801130273993001417414050515286004804189218606905843654724373614902581599384167838664261179014237177825747878191009065607249119676514192076858033815999747254209286141488176649067883360422090280198068759858269509001328581000484478530195395819148172764186397309740598382903690723689253705038665148875861056705267841727300512387965799476451058366275028574648938709595892822532659044387062042717486648619061540860183038696738825066417812334872421910406625011289553496570580292460435201500576157167475954530236189097995736055724504271324881170310921972294803961803251344845324241789207030507346902608065942509724495442948936323603141386951529074501786038678246036279150154483769160599837620809936544915112707921307297329076829500263211745202641370856921746665956030819160177795300620100239100883850718686909640197813077176304002404586111775962776683879621225905858844704753931438828652451205263022324064801115798131704085483060104524749224900213773347980790037338632634347511619808275931504773756309774512284199901416700059936708642831160135081667788289107658948016638062906019972211863771093089198411439877679068793837199181471996469740492376590177837333877821226610757693111589943382435021066217957931632625324994621265874139422123407033113753347774590358175015847325663422776501476111768338556349740740666606486006848389154831845685143157020612953160558019638976246693766994000026194374898069366265098158804665292550950353332294542564193175817146729769038947559883998550886114744592256946358763097122737374783532288617990180137458811755015503375544086855712857439482682513638470733626157824480638500761281562848543459063056501426455029031155011156644812068985275697441230123971631916873639213635336711033693257718287811965895793127696668295299872121014590653194311810604247674365290401021453906999397875666988184012841773210517142012447078422922451250250939893974635275944139031686721396936135147483683982930913372162217061668163884640849981266915501725199043195744524441810790258016478613329056646062201113266864834667885511116626649478587063479350332574869630560073431371191490312356358286557309883699208267287674399254859682141095078660889272590753235761903532125768089295839398509174331346087541651927048845947096154524580203406284330139347791255770261313807074527235329052930575922121920266064688108940129980262686276339875692549166336147929849402525194885250693004744329040651202406195641874423445482819851267580884009089056492326871461137225311890257667591331456708320719957180478515030153568225916695008091142061655810326979420565139087203064506658159932204518812953472162648196871430965022169782220456151084390828899829535086308512369220501410276209227798904539582090947826156939815889716631936473845145608079663280464732453355040063538841688832963255668456358965543154046005822766738514297449707585916638356174414776786140007402739638785506575300504909227222262015317146757499440221895356222014632142623167396541606945855159707715937705589576636261567475833971442134593302051639935345725229061246897884157)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [77099920817357994243006880903771393818359356601344,332092513104897,340888605996034,2337443590205144230533671564291,83085188219319142924822189584050435085,13738544073474069125600190647202798552849462287,233958488471912458624851263858265830418,29856974723800044570442618959868947,281706577618392367849550925,10385831768338971542009828029903952,2535598631332954807236491752580,28558900509164714169729300489090181,16877005108871725987103547402499263,697485954417884962790712931617676081155576443226174730,2416744296533735573023362299148,3723878399419406515654096598285,2297877871589615669211180840206,295012731618629163450250511,28558900509164714133691718383449360,17850550866327872476104103329412373,1393940811561922637386066330777558029448473,2535588955499953958034035717403,36454964027177931060509,75730094260761243849551115246575363481278797402637342599820604,6277760305571625719175003537745202733490287373746946454875,27747831922914379166236754385319262,1916587937562055419904715625452750540649824,28558900489821163078004112812979553,696981374021534855929304634939154931463555,69792412859413776463745675897662667812607152371084,1198452906013359217077702768021,85080409416855611595542364773040043414,2254113484646101083546334440602290145605018,28558900489821163078004112812979611,2535528504486714880682568463772,1203363411144443282389293368076417704146337,227302996751809671010334115,26718483824042995843335473001619698351132763731854882582705638,4215789310565004775,86603829964920094075601389447665867600396072924658,397755486299115418749253107,2965903521993067404925475444071797642437521961937787752248719407101433,84173531881300445553037799437855398037662212208079997410227711]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 8812551580581010868790007613589922028590049035452908724283562220021468311475278682166558399302168952024367014321881582105453434638150906880756662418628580242928564913464483340314082484733650581478496873778130062290436062271975484501781301210586426261521194263172742373707463444545511265725895596390489360081389318523628086498745494162484677874715728966470673418524839677547467020117854129094926842640028871164368732826217330893548715038372016696829448606531052279411193557176930638952945752098123883541019650166969124749773985403020182666081034775674382893381488513529396463681228959955407861354118255170001198416935084569776676210107171840900040159174126362922212678434522681163461407954369696520083299105867759099485458975970076695077383278088113261450308095059601192536225930928690345699789340655241735896116651107587669160654413103136163036927859547548173672593056463397422699412727483464320337185451697047491329417818665589682861196405479228890827450099240877041467401041410668252910461050373598185799145729781736972332650265891115183511298478349644239679705455079168785477083463369927564120916758776006885341533184728871387671322708630319595323244724585667960728925765082914390614680671498657909981497495410530384921879547155735425109864314097343270587136329746793979988777275549378021655407888252006151540089256437702964467444487227406352509185928156952051210085720844112777443237302153343287723473288654862451767716068767376160401290797717352354285753195407721896079607003586414192164479714963462297206220207484000324508576182341861447182552868828528958116600691204431172869968794494776497203900450811681298445981183920119355433316267113277985919686970809016346721753312462274245649478253967486489048675998724428998368043815830838261840295179822782046984055155094818848098692273639862409086761283340302229692763682048478203912810123154301263170612692028384051809680285598036957417807752314999896172319343336136740213329826345010758826708742482919076810669912625519594083798546284050662483831067870538893247805150405792613550682138024580860237007893426717377849440524070412367145742033228025856070836952629951076815542287375973791264744827113212501436144582976081706654948349235800355927798521358294373076577589323790232040934236761573259432200810054505013791026785588478471304565809872626436820834772705757794923433345608784647533581154334934780329529722651404898795771715071548148484275859127537586706319156890144418297633248548255061803463709320727253574030655765704105140657649602927156627338642036202165963729877376956152265348047693348385197239591238145381208862513053987718545380808335526869093578350831007242835211079540168933199524578888457751213724603518198722055072612442884585636053606119451349598321330764411744898705153766463309010465745819330005834242336032726914779166697418525653296210832484790148860968065162151559635563279262042301209378399546222412145539763350391832066271033620478627199950)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1053684228925361957267776383987017323435209889749186136,309517479045548845933934170,3451185855823133160940826193164882669770872964733509752336571941041763,1203383350537975331182300942282685817435772,2535530924107241687664913036938,696982703249530646889806961069730915399307,6302184444848712812431662079537586974060630027070329992925,303475654573278418782074595,398136432889968234766663988801351998771461933127579426,421296575368185845201003564090369305441401759936470521952084572101,3451236868272117338394283210857676818844281852902440732779787296585696,573443013793833165901951853230688346505033415398280874965104943299961419618394452058725298053042821019621,28272127981250127176769255311533370623100848634806631954237397755163457535]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14841148383792443286491048730102635193373869186095895574362163169522812485712837307126552660022297897315572952060668297448699421642697105931026306614484920129257814784982542791705489519988683838075058918278250166555353694991144395227669982385130720624640461159995473206643637734870499489307238524484008095542556411922657951818099502777820194063488947321652561845123087028563734294318576359226528919968978752666954150867449639019130021128498079531781531822685521044283356582139814802060424383358345768065503021675034910961415267382950031976692467117575593211460386558463187743664627350620694373191570297128834518955408880644357249330160528737798831725866201053187099465303941240156048637519853657771161344873786294470698532565538525114912322181256119550462763685134643759521207349071764858513438833756682522625584776260791251705528263346251960567420967282073557528776384854518517104320956801414526424857101829968670454495456285613887813201882187946016492349022067792916362540242455550496499160887838455107223275566489993049480035600999446331637427334733920979573033199059002973565584063731767826131695613605750836694641448470033390360183555337618744423686454965275813520539796713907125562127665649808749104361343297394934634186726935092005567331025444188888582453982134066193437990785879936972622510947879529139716389079352703453316171437205443565695560953557129618461172608610252042020337985858766194617817314576884135884085506888387947696026329523245406593516664592994069548560773134510220847096599857996404513788396497632768319111191175665812625647725847362467968391113697895123625941383329941791336501480979457902843873301918106131600087429465683358784529578341643459660391644236888494588242946788671691699214306519371153040592228825513148246389613941724220967019800040699280450986546490755563272471346881772249280997575916374841681170303979092276247532679351345291571019634597838910352189089684728956967726822898765605421570353728809312570846269564346282309446957917211114071677977046137737192201205530102755722273621618029118842481206182698486001559937019192746147567732628092189900989051776541246509439421531946664037423830026471391725888821309876341976148907890851912896157102340614379176485860576121207746564471956289326081974162382195535729773541402540277234039160348463470014944238572615857986085143463247801480693562854363913463594353229684491559581937201477116400015209469520005633481684273365844817863128180975540843238308632782561409696821396010427700563562992796294441649332562285944140022489925666674869038360849348635741655950139608600981133746502450892291088569751636610103927253433505068347765739889914657253164282525076638616302989589529704909560946488624566059837616495484700328495924594240250450662357045929410709166411620220)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393962748367885433997987246779476648933545,6277484894350791364977450335834302091632741472400461674915,5321207676850476717361841790892509161054648260157893917146,15603660420616804793129860280927832508421840396965052120889419731951020293716408416747,1393355174822833360358319564452307019647227493552783938115016311192118909452827133,2075110045247815534521025708542972362127559513187505618081684550275886341285100031]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 415509953503111678229088261870018649364785560891066941116653137949016481340301291699415336262586541886788849076729628760284445549892962926730135730625782958236422630663225344174989915377391201162178730194281107796644909320005219880279418799205009343014662769346417089469852641600765545205906529045094363231093165703537596952160722702645219527851098150137605232466642696435093271515241569225533437606556473750174465012938095039629554210487018020185747681147467233013471999857012928269768487940771394088933241307325161157469389340585887917477335213294287098982372069023683120747151332459307644978649860025385871008135527142438606399239069406658546721365122273900383605893672925472628235384047281309752794406080646334501776707524249288341589251491917772948945192208820799974220904490443913913969912294501578767497249894110236359369315000945146855322232219945079715618736609885907411671061558824429919505951219111661321827271922272459976161356665852413936872628451528994015971087038297399455174598361393697205818250592962140855067911601019543120986972969041920666984754733164986335815388078504992526156779916319285836892448698503947233876692863560149539852474430885175537324144234691893563438051288306212825864244995944821651250725676603647693076887091983351658810285160064877771507648397994284753795219514495543768075009652271780829926886481888547288594333649796658198828150053677927322209605705018584037846118477023283207348125800914140628212243141224836596837157893225916837386128571676528371484882369091954966902406981484080397713445730281425306997254749401913613777567047801419084796597746065552664479849416265079993349520233459334850578286705249356211744523557613689027307029581841599054900015447149331231886325589317507249988167765654951807406767995481102725358691832056254015134766717501480627740204398125424859655563804265764624341316500757430858560121857975563646277985985548338032192454224477695730097526895829304412624256645277658052798942285794512828772725466577373376110722564278553930788582209771647194861670679323998114568860633415458779677531297258257189565942926085252521975547790688060084944070550184758672781102667100242922320209989933920231822175911661352912248632035922223639033972328093449783079038477459176530788565297872046001554383040664713693357588058149616190231297657588467316059185655348891778323041264014653122839898853206932187132558199562794193295018227373067841107908029121777211592474185360823707368490525143253240465039918949975778491887949648493255003864289059107289721874702355066684811467703474569451135657578490005787147029424271394357151324832916524217949828741027341465517699603381130242583702466002669680297147901610180736913357532785000403611715854872549925506158825066631341937962842268899973214635559212080264)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [383158964110601141660912626635675530386027936427162171,1862040760769246302469631130177,17038771241278911402116750635217791651627547203,3783299521305050677263940303428,4610165676909312916635479964132359643515462585941194750551,309391820716335152418302604639744787344447186401733892046466726490,3433173181830339333178855869521885700387555063961173244566,24296978145744293104988904869122958883661792202360835397235990447843064493,3433173169407575415866181064790564622299149396885746629311,19148912316904749350100104012774132,85080734143412216745436443131925773048,148219307322186890113778419954778913529,295012730825764712262679291,4536605889483393764799709232379478356143609051045526125468,9318339220644875188706648558524130890985630257109990128546,1897363773656328751365454030937405756205213873119633344707430654680734753402436531,253228318989209752806616308317693295545,20284271680679033558981495206329275,66990828633664632266514308452707706156661914970008081248030429719136510357374104906478524279653022719]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 625126578102858648449318668921579064607141120067820886829904149118673311453495882663824432122594894388884610215678625808188369432129990409665492612886905974726484898424223000365316894603107927165256534822714948987711804077069924278592950151643922657371928385839133956348342919001613940153410980359921985335272840646762647722221302012544914691368456922110991987296733678552531767260514293008235269201136302160553415677376874021434063849906259221805450024590409738392108839080249427314645505887017192531971043607089683179673576869063610247149974659135039738836552285413327431437714375042898880161816918649778358722347314599297418544342249717968882311200400385610661350969071565091436946654277204264305628667847318100629569560713233228034990108781382457317825390859925617237591687236275993083651917728460228029213595479529591449403190813477734601871578999600095760194384249992837238742551016081685330209189048849246506101485303232616588284349071296595920073440765769650038911177599091835613917832599748088357460221095676201639044697618071790915811487279474008272442483681755216685039651916187922434931677096117047861915576052770482958745394660974156351120295180205794524004540898559687938544769725094339435537718984177762421902381016880674830432892129575780078925136492787620600731284994360961594424112429921470571039990755178686869663468292081831970380560528747463335540408913915401788893659884714610951934470205476513555410139187948651174538977648851509121361114858024623686164336375875480553719158363877663371212619159666433271773094927308319003884050149412569288901839881397798514561088254259787026926141210203173125555789531328078497783162752765537144797843406515508760751882691029275805841093221379555941625056615159770134592605129140485959834418634147854526654244476045774926978549562864574538355936085981002133873747575456309362609311663008314758175948457722849359182550860354035953384670787475976524854951484624475652674188414609125008303503477479121851322664877067163154320121059292778933337493166552519355989688339564779719325000834258410784398083692970277093939314757209275355985142365524605026746993626160456865787460816720323055345893212397938590981666750306652942195829545479770681018748878890931416163702327003778782199665388305003977597012697836152737544085227277345075841557267203038772007682030441737522345474908262462979966558583966066735604967309907830812849287934999085360115276405646924276188030970930273697808158412240356580339836469667283609780476710318471508842089523143596319363846703851657278421095885695539979955003893144722969740709894230603254009911949966764687412442930759169200587367241443570726688628282359543742978840137342977634708154879010111402296854907367502170619429112548829992269119137951944607115355275225229935460450337243236889760763693)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1862077027363117149589393521680,227304325025605711818472466,1307410975825811763841018510361,1916577303738237693382446640609456393436186,3268315252937081563728144907291,139582773647307166123072249124260756808947792231456,114634505277,215211524946524076824804460,2535528504486444589916928031862,2535528504485831964019036929143,128623563362609897829503705203651732124662151822459,2179001769039679858728206482640,46770907227574294671499326759964745500403341606135,267203747914057069894876409,2265004514635143648297930482963120938237182,696981374183962498648047078115521352318225,2436553755900015486608018259218,178940502614072778361290004,18743006656268116523824427928141079,215211524946524076824608025,309521022045592425207643418,15701118573203650442364221067878255382579690782,696978714916476474264982386881187235282207,4209121874843481996410426244384,85080896402660028639841881043818790179,3525789856442185996880531569957,1366659066207492733503746379583384257019175,114633653544,696982703330590948569117677810396588457262,2436519902286258062873483033904,297427631382437072156179762,2079918205322091903617055210804,85080409446566175342656931329540635957,2476107376105762890976389381430,1862021415593724234675228917047,2476175091301586310109243391288,166173459780890634394043350048433978685,3585247971820223806,6130643719493089547006949089724327213682885330715355430247,303463109778391991545773417,3733781915305984538622388878707,309521907561303985727094164,605611567831868535036008148699592690417246143145771672422046252443,1584744611001624076851811728796,288967364398536516628856221,278081128271184132114955678,7376718482563728984942507998377143965961580307812873720007662705143402171883874376505243380104703]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 46307805397149830172900461748989624335009233034365915694884461273931733861461034530870563488648612104893829032669419771509819058049090554676580071605133951029290779446590325134866288628643097186488386303326198568041896559174740892876164531261284672430266119573308186273643209051160150626052484101754969301826145762936368844267783519388399374089325966674542595489963774797420867864914493139269723922763000570543141215189422523713304856358718438539825161525934795295284859791730234025649841798692609422034996278853457433925578775415590268010981313802834348232872650848259534235508705304799117917379628267450468465751252381212252644695732901496192821431929815265071102524820949075688173578180774302856441440367862494548551167929525653518886817208426642381697955829620868784719086346373235358060955981971366530241530302954437524209051720470706834924159032568555279998624269880920879501402766611196914140675776640387070642590465099262207647769390966654456411952241469756520333687165537995506471401426457797508861360139065588159778519911897106323832029698878815853988420560862271499159028720244803060292252023972809507212961158868373192679313130458709382660810783230781252265061631284195008820027816029740555383507063248788171641996193001179572274355065410878127226192811436692451518241441067421252398395612511767345703842753561771005726732761634496394071024919414540908807101553337164453308513710145166622280331832096138326534328689433173476740202575879090928168395136343830442857535149468081586700918738922647529929972264190191411843068991412878919792130860685352319585526377714173397797917759088483430003978385287743031836359120359606893399121302337329070331849004018992914998061468921953227215716173001836137500893645155419118699063562770342696524503220337803747971591710772542207849851693296849531749433171251511269444721461074489786234196746066874685017730991340356515862929778728018524398315216399128384740496336069673960858083942218850709820392880262500301682546040675220848799363982285829539947450551435084368679523258147512009178559501135343167133166743199956506069195799327095496745180366864062797462479779369427894097277212947804767624162692149067107787518467215099720760275793532327830107382657340925277575929724448882969427295759073996948936312214195921617495480977939546033082137443827315211221429145243573804189849681397299896014491189531970118105653056679365432947978235260235120558233320581419797145613815260351088387221077672434827685211036429410454901480215788402699443628719512810250018411942668716261188860560878523049045834261635872212046738514868571566115712623161118335442995666582054435398678779329899782477984097308322286565822130030468213758110172952461352382236364197747401249967221815595341421814221702540808046891024250415720298320368915013324806377518919612345492112636192466753621025764609055466311400348543694816267485482939726674249594999192023987221721006085936)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [85080409585234804917150802399112740362,20365975771641299059039754670259730,16876549540894263308899413710618131,3397062224620361103849827089940,822207279377142393703076369439114132209178,295012731618618142563155483,4149729768505872302190252539478,20771049441046023515519247469788761,2535562346734827625166914174587,99064266365,3496097430124626995241842916990,261155131941134673973362305,3496097432190896545068362776210,696982703249649489134168797501668012834454,263574018381736817709792947,250273620558495683493510865,20771524928510009045533165497106189,309521906696472113339318091,29731492740854491992724107445723746891864504060639509584691059,2179001770810855476200010039158,383169194622062457981340012810585812997040748236259265,362036716586623102234049926474593839200717745936889862992483991512,1725635715449455312612049778404156401781158012182392565126378927046645,288967364488604090190807030,93547256272583660148721346280829038373472014450687]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 34761423513618709854928014998401133759480356115642032068597787239508502633503269024136766848970640415564753978969146631424700650945912289448347029489893539723073619996948474712824412466239990844234539303175061543692623452038554031912664241536126670342742659690544543421090244568663225278809642597545481087638436830585480613957841932429572323143637303758518641673442079562673839847900536386442073690301035282220417080616662939221435034829707260774635410702480832243294421439138057630224332318362128821178328799083222133025756511403593930419828191784761559216442800192111387849608872216392671046051463780129648385101083579112484755702058638391739838963454240118000610086177287551069152216177855759533178524185698583426568183647161633666302022753278898440347565666999900451644246557675581856284110232031075339197129610540156622620622911904343744278677137370627823632405646350158400359056556467540204420092388427341529045446341768493606801669785752952574324723295504949653788412450305170477350393064386563421394172683825169557467190275004614229455824909083861464243935219732853518959816379315820125827401721039652515162153265520911274336316985257154250582363619766394490296559063292186006708406783785288128325225391128862450482467408193492418698326963371187205614676692064902624763427574177332982244999382803024124248571678358007027872548337924704733731944140240974178078818936491934182480900040693035297162372234257161832106692411414917579536652070432322768373293748874682669930976436919255436586449542675201497594874924313438928628473408297749178492948505569043027626131707198989217243913632915897936890595440411470274217857898228347329300204726467635773821576552345324975701274566978149320553036180273304608195722964202728995422469535803183197177600478207914427293028740426495592916767915454178985313247000796826596111037498614880742243907712061173006449840831177537316237107233279896533437110166496470186884762746504650162661454975546570782529098498525760078223669957374863218109527903950448107460757089353123653232694911442888743243497527243330779369535980068758125268430883982463139867348785002422355372374736314288798103315918200635075590663247332496773557790791881350276603562869804103848935480443252432418733510293307540975810873951347711353613699337989010286680602799912416671003447684505713258524254305109331780655898812054683791590542578329718505380196084673996384293433185026967643380955606800670074747689861445204756273723582426288218279620751636327537521541051093690958877220453923714593656330505725012934101098471053287204530640464208549437018432986786150478451424334904476601841052420706334207257940120752052008001437164464063347196931521186685576513247031266060109888981385726616693897535603809486326489935369277929070831964482267714659421686758690997045679517190596957213962370755967924647376996875889333664013981556867822752130485789933348)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [170157735154665437418877463789403127811,19482031767178800021513,227297536119247087384543243,1916569993308789352867437735080220267430041,395143280257683154815965019562824309797128449475264673,282921259344760264836661418,25714098581367318060393817668012263579144633127544252992471278,44193935130203013937569849197040502318043843355698280473706757,843988009397500809115655253608614115295498,2076159454562699464001039170744568310707354705439543998011812765810964,1624356273226525499034433765678,1624356273226471383263620120879,25713975957760902478984459538683893213274773286672262593135044,263307447655291844470476296235201401934129849684489689879122690507,1465880602580131108274844877262,2535530924109241540995827777999,25713975957770036953431650170891697146190064936253743924920808,26517616643354120906608266181287713690299610424087559285391865,139214632738668173973764915650392719368200301330943]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1592281754347503404671196482458813491101070142953007107715311987965845792068221605922776334389831244852415240430759915806439011951570160737945818577189334034508720937553664551714397454134264630768625282163717794811952319677651047978115167670149917633550489699773776722419329052076191734425975122809132037423398136275394686898700551158297406090017499823182879158472067158721360819414315723651354174108449316998741616655932791856287992623523220895667582763330582261547975574082662619205875495711037207798923273151207697640726617608189412029786215168901184770303546911241850100819238240205028893518311832091365910951918011555275063506203001380847258164116832322024924850202900854819627156443237629385318289561126184243217031181021087891243897106471829485293236249119563190979678538361864569493503585523181602308245199272512237856104087791737945877374928607403151310499110478033988490020678234365514306918755476101271142889469038615459922561818748693920379292869552722316333299990707895676536533548692866450239940779613598508560249567987398171333329467207722587636041124414448776997913861348361495015499286399334259058374425580137405146860059065658416889958692902456321214364557964059087552227867494163672548416766004325091039168454544561249137304929231483832013721057348928774733647820973405614395419382809947602808616743273267431938618110405255232297905563405900831390681274814375018342259924233034855043005368342435750102598804839415325691260975633593940149701911872188583528965650746164923271341162077329765569637129505231078895615203013242253615676845512084291080119310898438030477226409230946771705783302307943447035358397360757961620188481941130712487101091212356655261991750003997274326654085295294557354911853253074505347217265206248240762476486939529902847281521479472722359968692737611911306490832889169239371030890435752976117017539745186680786216763880115212133702956438841480673675095521937420229424537107194002902990664372085430535276104003353292831676328439370032299665322965199569819633844391554814351241031250675866263657225482624612987019682630405455801336723930004482956387177718992484620756138607611277128754661319307208763004840547710098358476346862232312321509638464929629156305338439653916698058699437223560626028294465992877228874471895972289356850772644682980597360680479082008182857781884203878383337078462559436979861384554214016562476060260205275044357314149577236953358342205857062980896179474402305681470516037137366812247623461167941429849134706108082533897581987551932996858438626023736691892224570583472593911106253752687066438986462185771081814061556434789642159517891457679462258316434759235240467567424367475003296328557715147039726354991130260326317456796550582320120418796477454459583751609055433768226009526105090820909387373656205800058208178025)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [128619281042344424000567982643467833382310622544399,15416493375809273989673173392966232,383165175492559797998314952677295843218736694421766924,1862006906713001397262152909581,398136432889968234766663949182433267401337153408877470,101555229588330609163977632,769287696693425692650326119820398772809000534562718709,696982703574187843784167269321830695420926,43390466033237328575318134516075459836734728630560479548687359]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1198899002294073523651793028772569567789653011296344373161777453431601125260519524440724119886996701181424412057322240330852905388833414720002287499361576358302209916281690721659807948241209171176373107170720362137734696813618185529646466086336649905290902086154395530222741081232532910981696532492347274440153402438232597469474911148197018307859494127801043495659260187246577119690144729538087345365471669703388792704614622723558859250333068962714177399540950785139301219300925399647636234736754098957011440258081011670230769588152826892134935027903774110021562364382798339688459314653392469589988663108104307249179673334905013129508704450910154886615883671660252320984504045023282438181947719071690540663069438112863695576360410115736076956846926614925321526075207116842890264067394874584085893939059739712828537434516097762045082664449124376164066265025080830852611745945017274285370002824905463090386393859218168937391115546607661094501317400388256311787002323532113750777425825973216600109678656872104273029077452354579834602999865768502284772389512090372723393330471775286131785242530939594683544405676256119421460145092430837814648153563461997344475503736681357826687412967553126380700710861411110584456759878453461439797005983493883183705609348702897414090560731044220573522394702606683695653618334896528155189632167952073420776676797945188196959495399494458804994190176796025502749005139846603665922874898881904279575595232729548983943844165341809870361554365809146996191376940702839817656240966515011107240432220001668498123374536365884850365785323336565087768384898578656575712455885967444173538546185589408079292788639419427183491415874584337466717344938853549342384643070662679042111580307833958516146948265344787131201272102294460529005464626541674976016494454739740728883019070242482556473759935940614727557836652470517504240733624408111894803847567120769325255785020569312764541879322304511731424318391689440661824757136855254828206289703170439613195482955453920846939467598742035769939499013322625562534717041953788016607560230582084536478988755889586008929625358556366243259023989150128615818948254298040261684754040245586348635005340405136617031425617152215981816526547779335335144370212267238822715994259262475081868487653236776764016888598123605105926073099204431410873226202621914950980377459142135845668377786175736979179982546642653919019282977310142137078409109763542107079885732410533876165646003021035938855257072363509925409791344769742923083559965498839921851501107248525404734622998874462410583788585315751927882847460014958213905382544043758874887147371692058582463685730817573204790248391471152005120160395213484761614256238290736590340171132867765207425823780842536754516577820607868055131033361146267945086835453635274897496803179514995317)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [696981374021416007640461382470852866130997,3138742452291900391002914458504836176225723383805030843590,238176244948203254122693831,2047282288028364849369097157541398073590987,506845536882159421460103946813624448204349006525823197012449182930,383158965002641839967431576280588875082661760074138835,2188925842863928054217504736469,309516889110017677432472790,261155132914114527249056983,170158709047117440191325819968521389274,27155877354625513440478,33913100087572523981766689873872096,85080733846266708632088552369308714217,26774038560525118978765806822114539,1725642294253685972131961834442857248295117147852685870076845946717423,1862084287410189730055487112433,2060145019929407421476946593010,81488440516912331826547758967668107009205654570231,17850540996659252407963183596750073,146231631844632595875175642670782006523,1393962747637243261255917841398660347643169,1214273716805753064185319942016451041314092,282921554708838226303337773,19229903306032594525466783772099894,16551674418184000769398235051115866,80427056746302973590760540080161867115,210649493230988939867376207889517752612542360626469155414714238410,11419272027979309335485849679804865292444517839,93546676540340724245679851678708480390840759207380,3387273556539072474077889086937,1023675710514405512932405553099498145334752,36453720791757076973027,27748544975168081707646068865156581,8251972706159904779941908111781124901233640935,11419272027979552773945295719950130108555511276,1897352008884211154971466503823961225948575912287046021930526861271397033485157887]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1214570600011679622744744582188655061422660114288496840609905405899457454076417637663505419717985760359641632038405001015374982954494211226096324447664374676991166548416893608020425603193222404673608209308383493861768992237115184948569219805999691195698182026462674251468594661915770594780360068266557611850395051980798166700134724587167507497247098938289116250223302561870993728586531463375807242930624311590788404246198120792793838715097747926975543908544049717831413821313680072014627022015638989549993390350897502614336398022972515704940848936168698209431669634508914206424750273707784617111524840662574849398144781841213423666783476770269950057858916990475961566297412832883921458640974074485526038232732799185387488803546178254387119461088353870893675803588811837535005951010726186823728816905380047434582815445757924047655746919181364699070740457993066487119348712823313152131927500607639063041608967998282691031926266660683416732384937689202185626002745093397866218632184877114689464462719864159689005112618305864871623975492943345310489032278395966431198269606296748922121162072385657166182250241603624184362171480284480087228851734109460507553423716642032830747881447534935944990039726207661501026722614203056689264613570817075998570456031906413833302655778364254203341089204547256373714094603552821349176270024423162330351754326121789606101345183704130521617464388150513983522844061124951040239837684172897371239838871631302554255623211678703306167638804982615150873078679234079586003887729724654864417091888178057309599342207636883479049387380229878963911031909253401361122931005068123910676830741179292562412152232034374938833052577561471603941839854258872965374109211485642494438350426704850714416120721793479540356231742733001013858451288476672671800923393383690596503459936818910109181659537530536402617368917887923194068670312170019988732398770527482756906421359817424887387229382609513788887602233491210018491215465765571104513044287683659240722652640206016423997377280134475253131951569139126176548181415097695385018204257805741756104292568042838247461100472989751953668565679273353469104938169395943890651659003571609423738706657885988779412595271694146052602183248561576564629463288253726795212444771268802413554377301764414999645470454830849034998012365236198758633924546077252694080580344857636153368193097749486121715692867903192567116399005617582418320899000008965399151552257089296596899475358755992818758090914116899663012892610903596708960514840708015941865892227006019700092401785494856085885614949448373184431097375732303900970314120265424745539721619082620246765688520342394212551260156591690254107285788804644171977985965456598302163490215333770549416454395999821342050377158592054541073044616528187724752294519008717952641395141653081852705371416698461070000680671865142991763199090700264225118350546594486956312515317534581972099153732)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [27747218061667197404772,20770772142470139824442782507386541,20771009875323865203289469905422011,288959394504172196780885692,2367161405736433252528250472125,766334008129285576809480287614196562318130034286053063,170161143778169461150926210684360345289,93547078051767582522187787124387058048439151380174,51427412423214623895754581127555710809243398301990649949210325,210643868849733359025549338403296015737986088896923542638270236491,30506011840789780536712614140757837,85080896432399603802361754343008126840,20771505126306263556753721259870075,14136488673965775650778258091865927998561884808325542087804057929208186764,309521317247553995839915918,1393963412008169172878099115097922611333010,383169927915438325887851871053598931018802057270151065,421292758792245038309502047609192770012848119590277064109910181788,658863765047480833564429114803056401860510,1059689901629140391963401099589171803913240115777292208,2070073923553399467178153265077,2020556327442670837770473981878,2476148492572930182307738699703,421299389349075267984132935474863579123764506285719335492242917316,83086567423172195223430199457789429701,14511042591980373224521987186598542088248002777772803046258929759625175546728462829565,4197832094177282047]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 8969990542051317032061995499579615278121181581737249594056961872165486951143120477429251317703884588427430429446426169347367957857373319818740559070158137088652770104564017269553920373057973719042353738177478326757203916636084028307919037127459971552461570200871747599399867480389171099360617414406767356861062076933376762121674100845991510382595399279765284320149766300265280080104038741251359730957504555733173806637833443916225282373513644877956241017670724387962242602309308226731132554796050295160439842930167772702417349303366744124092956043085543797479889976773086537007838648139853543694734147706376163311038654379437330578325358770279530157333893574046309258439668625039447776774839779502862011880112382899052964137260216113502636995791515142715332454015520626364400187786380564691100284322941743159381034132681791924658676371603326687919546859144167053412934085945551363584964212723943603931194070521844401396213515173799355674142135619790622229331244689642773187664416303560924826592242652665574514491895629672065899838367426064507291120739879704089066690943658257721284824129866551440734185740366987108886013413274026812290827858489657273229880168738320392405097439119312609329047902106421671510551189234179743765737169393617210135234689929184087227707166061644502816023180427964850797303765983920954145187529947272823096038185296643622027574241399051413832281902500650087031357529619308830009601755332485901162778582961465718477842365254485374606491077087394838648277906563752906536250677570755931083152207891564590613023734491635227749737364409806015937793910238328342777106789259655772234859990678797126879136717235754687942115268374548365399670294933813605203461618960833535069836775216735598112710471244738948811708873164231203421944777367073281431419058981691309971499983582133074192427072147734736485326198405053799700596820295826677643906700286019694648557084403658341329391024814417043249471087867065314906704771733648361666946497473583537743752163033049066968404932716005283231236270339301087476003892025054426039224368768062775747541861081220978489253103590400813167724737752388563203993706309819944338011440011746846433781700486531899963066908613097202389887071985136934641498774237133217157205574529467207821764195285678613491120113186315160479852349017481725302979853530701428898000165457160976308902828925587201711528968319827791213209595013930783891343238744863469154821775731483893675482405745453872405679154072154412394236791486982098159660556738158129648135233253416384433941786069983608219522782121680386952822595453487424964997916466573969163943295891756863473868651535129904319184843973640268253475666518369414400450704241754737622219766533258901904067653806551226488575484676026886159360157023226642710522619969733718860402759444246937030566485207721560677494232734109481553614651249)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [309521907597321788165474311,29856974733472189069180194777516112,1725635712034589431775419430123381757350451892801693117448870672353511,1279545450722970522794575584202046189521145,1677034467512700373543152785162905922914556,27586226269962689858565979925825849,1725643939557376037805630204969294544102976806481021285348187415398826,236611995357477056886263443175060720043,236621487644028318372981568469512669614,29075095441968912058799,162184964378315542895138662998074640816,309521317193497604560931256,5689177227842784199685588382411881165428699847652677667305,1065687541604814125883404343185045218229743983030356468,4610657738878253677161334410963717902884736837815669235291204841523711]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 256152334188080105102354567766940548278605164107191686698570161604231672727588008524161699914655871579901563935521271288271616637231632010144599173906882033683212020157579777917270806278083803051979202778855148712088204429208921796926804350183686119054873713951967248521166269419893339810459187135400439183222611406135712283040972121553534480613812466875242593121586779243119820049923428587017021101361168248761314732284420933875211786880703591633577401758448786554416461476224290878239947129945002884907804177896344444391224709489534576153131757590371735607922212293163917669321130462820054824305830228038058509462674076422200697651680828820296041075502171849885134779876656347259719467478115091189049119299294312646839863450589424693482151127949625187309077151515416060399491905606175227633869712032651050130774448738120271988547310289076383168312016337921524880208467948500950231332267680108564793216366548833570226219398953958898843370734242400086593619398975975575865687220993146705298812865579207281014231560306321857131097399723404017371050001713361969180671708409516383081178227569505165957983064322615345219392491132853869985925875522934145992839686631800919224548641942407455938181108328168800206315864802771446731330414675658706269079771671883604303062763213241659079531147703174634915144752986471325298313088905611761358476969091320348811019575519025759713918357453723329199145548903631959843147227262856409801521281171970139058410909185666877426353664335669033634335933356581642064518159551321752152762392436219170132258410798596639007582564858026775977506706314182195845200747682283842821621353153431888645001922524088278403172462716825915536004502748855738790759675983237071308273107184038721694647417819172998921042811566516539130611350894870138513077532203553260513532101874230620982065841673511730679484141032475289632867416140387924989883056688165666691100325763256023247101547048911026356796502057424969689418372521604474659016568664666795641542146024256535730927398404894254877055833261003646609549039121586071691642092285247626246517257823379870717756170297811541437731010023118456171037780605742312964003970972388857860746302097707219380175426456399319577968891452529761814617891072740014449841980648006749077680227613065284098471226679771051159526452331154601819801419864859772890471300513283456659266309355310435518314466124704571516369734938619954042667281103918836378815925930060379904465652188842913568307058759681825267392845268760179115879168613726407537367022811516610130928736800115368034355561834015639629470914284417686988398186596610388819226460223940642405013221491418960194373542362378912183996419108547249020695119275620064428928876602970159414240888448482728198799001650271168289543504307786675583332164094157669641009232930680777495002053716865182745243728376388842)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [210643868849733359025549338403295691209528910155913717283056667201,227305210901653616742779459,309521317193286483294440070,28558900489821163023976310447590023,8251972704830270848738650541472343243308714731,5689174235052806355339772103938527711880669031341453265647,51428000841639209242467271603807067230763402508902674455120649,51428148128849754853296865421718295953497141749057260765367081,1366696284591364784653412115331547983825732,34643504541972847946087474830396258,210648689663866135996375964289572714697336476764895065661562571714,275159607076763946997125635692680596422,30587141450186330066371035576191943,1725587990192200679097742494819103891308216024206917695497194594257864,2198774960039219646396269218762,85080896432399607344208680686349732812,422920384496345974424642530801563271002711925634620650826368437221,4305823912199506918,70711551797489226831757082448982600669141229357776557461523441,2794063140905959681026178448122675991539151014869374018478805931663990589212904447]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3152920831756613057188115802296620074505133568054432240045917799470780995418950148182858827116152893861800016632618620064528085223821422835370804195558993661990218950321616538721056228126597745954330511254291299806494517080424132410822760676736413333815192302630787562359960968386826116014421373631659478443269271492908725376989284123895996870693820432754954195412826986363363713761145026762663913719779351884443723136305253189590364259744987938266146330722154102317840304695274568207672467298056730226154797112769988432567885040479208936776868657341627850493967627605282522080227229119134220228946915576732937808229236377434419331218587794583186106380555068178858376639342468190597550091035596240411824169407968672693741536436174497325493988574453151197966884355416003826394178234926748593889097257282387433123019679522789493868580445665120007397342507648460709911123279608858983575805351288009117616894288290269635500733437059158464589084927043830013879659284689304155876230936845671045179622050816662060304779656879012737440307443637210270552817542014989972510316941863671818610058817218722019059705415004965308623222819913129664335812078453498596338867831730700742189306394199692590989441659941756832272478516090052365077841463368561978240729384489048731019211272550608470337559865596405477203613651227699392484065270565618507491738722947737508706506706524928769324177480486876557416264629597220223614504769000441388397751588471595583570428682806492443247889581786986284364324530855361284586601865805090149511451600879557518537972497940721366639751234540003703782488633897138148920693822885383393906819221096131079720058292174455727186203029781767901316347195562102531053242069453792471671556762736777788354810725972480250464946779325886103039558649274926577641370140978052288012868975059171195884071715918341621294656981648343884211879204886250365938040962400975097789504009250465515379139689067837041412559383475409358809946561002552392985222156193591905409820955484016878332767306194839457635151424633035322463910022805031922823146832161982208014200999755719705016649919137739163305111265450724114212616389886790958669328401014483391470006380034188357593714802531755268207265822400228705761629568154700402848671515355198348517875091254275531427072576378363880725539680520984751437235175972025115857680849879078985825266909558170526585408521746997082461374988721267569670913459690905453217581291704684924158550015209706937579933285329442334811478615757568342628149212983792935447532452031162768944471365282338298833217993798046428371594752676078408286958783967052329749476002019908521920565509575035063549264270094164936362834745524334555980571106964767214827949103260267325001128714847830339626163459791539193442643338971933217350852047005713467214997519021476627496622196127203280468977649511514177451066390774616310256)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [20771663541514236550072381660646506,170161467454786049934808116672653577329,210643065209008871960173644387097642981959963892445992357691018462,20771663597138697861373962836724962,20771663597139435731136911218789606,3387150241825214643048379272423,170159196122080137613480484889288035562,3763492480676610742041685413099,106350248156693229353967225722731285744,1862147413749195516107245573081217633111284,178940502614059584221760819,2157006383467785838435974074025076857404186167486938313113894113398158,302804980446915141045474345911788121611397217428782544534003830170,562759980084556590592736363305061046272389307714588061,20771663611641675229852597520715166,3496097431895766654288593309089,318448676297449982866868634627646839657769451485253382799733223019753937358263,3195112441032377090959294149130210656138904668251547888471330548927957,5983425351520514654175731701460566053508124490865778150885,127326162886492099079843194286592131004177788401203165968922251458036836709576819530583551]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 16098615464642711549149831060400612081232087139783534572335523266144343131153301265646819703593526759156983836654131806803439340695241297683050579371519939377854528382985553860124566619728337882070472758000788773408497931246135996421482451090009324847337394737033469723732823267657072357658978280245612602888795471971974540829802707344672550518719624371735304972534296456864154546993673015678655959639795889092618613621520794221618193402526932205983355517294371844614575052666468012564076530912197968172604079218506264909994645662581106474005958720688314947915702778636696400392065232108919319725306793854703733159992734053153733516020281692916000581733672824241922532250689084271131356900386999901835584105381302684167848904707633974534942875860581128822604367428367101653701169917000730918077955031636242122283933199426392676178519179387325301753094305547966022434205159148526803681864559749438114587708267530553944159292982714630934182946286161640088444250510230187930453008312361919157799140955726732568410325201602982581788046762441568914296568207709060226050336823553261863143859925089852065649684219405164838558486159458333711040333737746929594792281048272553355855336841554184880025186737191020018849381195655900826884855815782257643930571865659435362162538168075219710607916679554066824814617283525302041527684118020576122044396366184233626343542976108957971941720569930158948183827128586623254727991810763019665173314714735083297766157536085342692191451504578713338980260548456932645665754211686359050179858211232189474778493177871691357625103377511368092143560914357506139199107556864110756820725529190883387829499627926521546252753566187451151039152647473621351287203123952624902375020528677529264722489782389170311345380875413676201385205219745857910658408499784049973616997994537530465730208404135819033058152892005052277224229473292102323694499300888328534172262757024800311838254709225176191893994028841979793040344723226681006086383769828138434746068421261714828771972505595993009289605438474490537473862961515015154730336585577945911807018593123853427366851007417294821427845761267266475688593427513406415368767473953970833000014683491926484858499082362926175026554025950510844296092589114145895859879697558438256753084955414232751876423721346924203484138695467427930636533737936663896572965728099047591762066845737324888669910951088640613958553999564332339210935248464701485314487061623226334535839100283127004297254208430902315262677358354726397726468310418892926214392911120160538531257761855635364727028193899843658653693803996504883126317265462851407341014514667438501275431598757975904564823669510543196486076695621097472454167517694118059395544967890380604035621771576695079034386822031142523644695868243382491832477976151798655380263880864811768647751343256)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [25713264796021590815450884324191222148808166790625945775918818,2416739460829466498525267513071,28558900526089675536221329599483632,93546988843340275389030909641097106570318193413889,5709682299703567664070817273000123159995272963,2535598632220308038011507199868,1725645589882870091431912457673032046239141621518185399406203958087604,1725645588476799302705295966573815215440624344311257779846260227198959,39978109979383265019645327150839933761221063487923614638143010975305486335]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 22990768113116796512615980118273619821550387311354948798851505094971419188482422489877587717316187944861137025833598428632691568588746288671232590307748407149056051591861430902803757903316000356908529444595888946910163688965059922932830635228442142933179881412745066889653351762508341581636523092870756112543913590550166629324679237685818628346012638408461253730836769846832760070775235110900798220751049549437734961454147976337496228243963960690020494564521629766071629291864833127651540479536982802065163396739604186505878982900887318080950889153893617584550938729596415816060265067657406510724470228875513688699601038530535339735934206378946198351057192727214788868170528719009672233178620926542409338695468671624860412982016550645864837307452201689131853812549553845533911362350485869582507742262868623643417767752770070756245944949094912543378032120925784457421672872154674990503822084826462151051098647284113557082429428408756481522951855368522639940857423513692219411818337785101741965275991881678421405286721907422779484987273113108471757762097485430289634885673653291312529629706810894643513473871950897857001970065929998703276755959670770253279623693470785181106695715115398673366553508457796428547739573261684444963808548393288445665155638867965720893062951320358715493353332955085082453927707434018102167994527741527085400134024416013293599554189108059648198509723428396611472915759985491937341636398824357700383534376330496131694304435891093179907382063437692038130592717429457286331094267224824393637616953425503590616219012627603976781521150045450068004747340847612100017144605897717896841783290475826284192689481663771453149386564591059059544412266863994571568177763120465471772693383523224640142843497049875955052827353415026625654700034100918370044089163734854987182428773888347099158044230446019780400202977246465050553363437064199118851226132436092288323545030847065308547028422590686765959615690033134939923762042902636269667525512849953219281833270974719864595989710944546062909047804941738676369830125439028211607876019230168507379978448747571659017806751920404568378436752360623172636878061579219749495440997248293854396046510996599380523235805107160427126625413886140144686999563209306503739927621593520453460890715654880510164377738824512322217913717128937880241289680340589091091180144924467555457871015823485349475758126801360614034350436206642449922805747862860335280435692938704039112088068458874447419960739442449796319378134293580308679601324117999372725624702196621795975469961229387992554314225130664841707749919073806203399482843868917678104575180266003744455054018026596789263361319032769058207847405855405588102915318172080634547495027264880711649416847068460721181311747116410737690004007694443244463367480803910795048)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [210650095857254505882138172175071275386638418382013755379981635637,10061125052635147214813601842745401,1725645590485177556028194301980455040810723013248797395259854638436460,696978715322273232442685178436080498790525,1725645590686044811560568086423200302353368338564072769482703742849241,3387157494051966757516339892462,14136488673963565424340555637513949329206741914568676973603573425695510984,17850105091843567815125831564972501,28272518989350921693992408981033474053740804797798880679280983563091628513,1181544793663738137769156596524914416603624,174442366805115908427858226705154661497953382105091354337514508788,144231542195280534396027303168565629430,83369253905089901420479019547850103512312341121161730399293951]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2888326286441915106186775899060741217305569727111819017410665412359400502189316758926177841748348568807027300316189443677411042964786597515437847212554767984293018203199991851849101467563577910752411372336545805913454427593934052546035195688445800332044661772413639096255244983665128296685125013496072814784311334633708704894733326845800197214373133196700846001412422861992355415314589249450846439635595075228881307661865173764998731454893089863763834608079066006031420972985387343716859699928753352558500542188221369169105007982243799960791706045447640077727635014053156038904657782312661088791157791291196230483909058499783222069849795126358993019606267211088301668714266947959161447979505742275601295232898471408712296330635072656808180926958684126195389146895494049268365722205232615274100036482316146456841064756943881363110393395766182360716850219374215034466777643950385490419262391647392869396005819450688406670489940359884517701136670943282735009110394947001580628307722912417873178342989302925507314654050255659068428813719407520468885915938738579097464977719274141611425075561666704870055850289173813695878600686992639540569975887426587052247759742035031631011520330687095791861134883927919423224284005949849933841650596003403336189957537870841743895774228436880451310615288004435168291507272784450307871043126077842385187565673997658121365029207901116495704901008281327496050733168749842377309703009779260294157474798902829659907625114863254339381140998638741994398566111223694318884282834210120429310485423103183028959510553901296122897048106981749884517914141643572172710916629771224119416984205782088941415414370166609312614877535995671372559821480152570963041186126008687228922845973160998702140013610944053383189537657433463781578785027142267308764448030861194923483700234156227641560926796926268756279167324978179335060801048677465251061821458200248603934976063374032706892179500868376432180117226221997031172253880638368078602933991085376154340930062426270684897565296776988345237752872686657601823929466495545508392327425745676002430890445283190828929214786717451521891624693993498588204958775837536166734649932779185722608387278989869404729838256194591582000284947017698596813672987942771428693075876822408560571964905110775353094865432401562287884872891799259247879559602998591935526281394054711657382582965360652776701844107800036641026076662053691062559507408683205839995040596779380798719145133866042140271529417039755144157223601404781190119806658299265154218337636526110897764538273836477253758375938074844142506853876970065026344595111044254949688517524561237208564783342733893992580976094910723248535267139084924858600287164899465913524189018307980129492715200914631034142501695596745997189972705293537590581209304476583679749819963325872)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [210650095562952505042629151362281219032054203167886940483348746851,93545918293216596827508197420268712624887538700901,680631866995914133150873128832839021384306,231608033727660340671626850416709205881682784048034654936123976152358985454206,265987294922151439010517704,696981374102783361977486432549151962485449,30830530399284500837764638854009554,36454765969963087647513,162184964378315543928678748691175363361,170160332115212391907878313500628931460,28964152526570973050110250131805061,210650096421212864920785272050942981377952197953709752343547237328,2476148492572930182280358286289,214410426717087930004209078031321338875506543824661296596384193615762010035177,2179035620733156281831045223403,2965949592102444498772970062418020796788234590643014587410201782932470,4060590835221856577763650655223,71112820292201748835280509574313459208804546846270451378213887]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 22862646831225372688694865694034937818178394141745730823832675962776702477599049283398161732176568888314101098654456146339125404324248691248921120429569097854304102480002079701546045822277508561346286911600306957035898259206728097081906036626568604549063247020877943184308912696955640551568367151888489695329206514125997918545775833917619431874252067982396907128961716212644323708322910957801354635218078699315956012153179105845989249152250791511290701637502996812640879723388452149909245125942290901747886260263934342402036183139715297968933884844372405580173144868682960609644164058717726763598139223308721597513622153219477137963401348937261141155768121404646812724156077437902462298657873231180472710085719233366794940594953277693064643511949452748673867933755433854413807369332697701599125229589839906132690679185254502491449640109496020352660175422223738881802958943316027054308393869043833628042807232365599036268514485086396417873197331268723279079895571794500436546473560862249014309306977647063881884253060009819700258124119664224812951651066958727423902022611229984565865815737857488835445558252589182927850579000152041724028905433205911660787821839041620007517169397949885483713265621099794169762232554419507990711832453240286259408055362174440537142184237200721817901624488892087031777125080348488040926354638129947927997016820960117880481055633689565029248632571124823629948432977963513133084942827093859878700100849055216659713981748214538382709444544494027655882600729445142265843088762559178428348529432514473704659669673277115610584679427391024811958306506264069482570302825242008705503155641964617608240845455370946926815319995274051594358900807499043423847036833590386659999581505966369953854982247443433546473404337358573507637968280898247095632867045031760723964538163014714406563137755264689298038541884261410824416366000516578988040900177591234171243914688427160579999172263097721374744976411501442272961579770204698220103852905256680574362068125836107716441723703058178480808401976166110144514567761003031139610449605479340253764899933295929214734688376523933816203933343199215620451381765033904808141222796091370865601713927791008665557237108826973733809288253863042525467952541472398324735119414105134463120371062454886763266778138482345743136418682327378512094387671011773762234862507013257148090816262795530780713295352257436286315419423266849415383993079137805898711147134911200474325897921722650116913249096501795612892146491259734180974695153746607002456890085299966743296108710981862534207161225262621838543078352555001110731824156864384942337637462468940613468222911053277378572189228769473504999789446767970293336688189518218145430084803908204470706747966932044727241692253432668196630569078806815198087152417688392903973638691723618955738224332313232773593855299453)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [252563705050749298268992849781542278180,25475964284228668315058910382183514,24989077542822864854470064651555932,29074608980639240213616,25714122993524475713211564998526426321950993284534368593138928,1393962748367875472442148667154574142264612,866419994678565,1002340077676399148151757280367881810009336459990045200052703077989196873393109968802139755840,25714049433738514150546363797869123107110179585056503780234676,26173997131326944187474260299834625027753500988184147605482531490611221971,309521317301526822622418389,93546721130923474832269878385766356003574120338907,766334374218318755886404798232554387774798948297397747,28272761660129887865365862468666324566247704572455527464341624204978345471]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 263319429730938506928422122211787319706962928140016605462623049677164032439902547014985290400741614536059443618471566633446372076306037672556186796320491744966495093513347526486549930032837290160517441597904794185856790727485921711198642997260868649691983850215887735211092515042370341703519160251121076456459125260974264580645824178173703418796562763810594289254214733005055318693116656990690020788539830253241367715329074329651029723751609134003903241115491314180842772751439158334043738862028712631358301167209892801955441961397942968664447667887310649622811649140605811564804402051367101932418642346481891464213857215648316014838338465400828387481517138650162106479930601290680986814109625514675357585596551615303820983200571322082325968194263987937227313841628706056769612053743562950485487609116265304872365857929167527742886718444742826989081303799001170350469791058716128040211714079849212288238136538168193725116522151804099990371998460282937561859671422822521416626674383799263739617552641358153662992126028046740602511538673776113787733591835365162774695536249910606949774710417839315966010217590380964912207238687552781775577193992265111996144123793237078427050295480764614508776778190128448111444691348764993651725976679398388342176008501752062623047939511945474049731361853122344444426943354315087488231012254823836242525587854669868934772341551516478416367034066067152739290506849946412125425482080930695022398445286953604180662959299876630968813058394991609457646404249331299685598509549427375012440333867881782273487349150615752770548101879428661877271414898052094395468999562294128426477130956985662275836251339611528549575510689588927582851404869370193287397372899604490325481313446522341621244549957686062175830142879136329893322361374974287777685622657216182847335237649514429057777457102890413465417678864274076342515369183941293828469007377254603237799795014150462685880848728255693556738119749315228826291770224135322520270481108233554527592460699823215566045510606172129882999389635708158844863398346201022452320918017948325361034533523416525960804689022697813819264752064225023980051807570377504751751602749856709774289405689681223764348070887271159605240660065673443611661642563086294380286131371864438575157234941448017643506774215185004651670811617429359586593822549710178227535201251881062431899881362916006410087684974264547184203763570786926530271655943619435374048292550445549360518197722186165007039092662492220019938494649636119742522176182739996248300425473892207709194230638949627425266041301127531911214212285911218926922871246521388913464251998086177379369397400269430408325175091199846758128668104060155327445902818075616257007841094967049790021153449269565193316575059648417487573674896699250453018869977639082525621798091082031325768875743307122943023930480241708727749413)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [79291638120817755065834043360287882895715547535024,20771544757308350255089959535925099,37766182845395556633998014424637580245814453637731269795534736,79292039664907070296948356084098290285405448755090,1181545458683641757362024921431170514442135,1897336631683192104270787368229999036007155666904574230788734335702015900121618330,2763647966797861138347881489201471825188011602295620334163885524670400,9679220397536393276309708894305997984924194753,1897349296774249867059622932418972420116660769815384548664139070869111658882488282,880103992102767392105512294838846810784904189998915586049889143545507277076172782368069146622,3405062206894528511]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 70788946157822274814277058048274728277756518853461174489802504589411449554280785820996820068303097919453273293557946757512706736999004586530080881720541874974286709439529490015617660694008838514996634253228920741542393800502354568028935998137989986216736270384783570553603766910819634811319244106862568243922007119374818519158546506584080169647592364771363074172519653840571326744878240833859040164127536503382121692009690822285069676277336620425657865727657845392701413892724939776156070362551174303028793149026147071806645163210724613052047731003061562202131676381313465866815940917842843395831219632825122551435628367449474638071342952487510435091669920081276009154574498169655851004816071044986682528673795533213401559345298429070254953488213194485434103870921983415281370934459984833298159934427701153843088545233481362606019564462764584537021594930177471663064409009954515740280813822770540999037251176040642900807554512284030838589220615308496656084277515391856620654769980729649481716435877633012241017642219481345497899876034328987989546994818630895482366620957509379690824245115037783327609078074192634967956838188192988224728176945855522376101201201968107578653608917027361508139169541052992331223481045897699733238901625909144947331301702001527471468762818560279364929506160852766047904106735442911095777833774478086046494253394580324984739681730539148669510123354141421973018055444036521636127660732225494445919265070423761176368506804436493289728350516743725071372806393049680384482532582119757049997386234380865221120516160472588837404249008271143689512441735440288768077427970728000878623488902182734305732833120681888246082178052337361281984113289163711372108313187826583280654304823209804117696750184939264562335245284080799910198084008791362691479389052909538323107647833760952364429485010317917783141637985565381722899200994316080895079368511989503642408564385951479280776407557559541064485655512694594941392415712847829218437031838971788063753103895442174105917151545229288778863194660883761635774181874221202589866734512580071106152113430907076531869107793729633300952388967486207887962991064531296994916901411527302053586673801884565269535050774414413640064890074538622989396401530233065535680065015778751517477828982219680141499634539342767091255841977591539837671793617082933220289283184001962984524745472517185256141363461846208146382105388342418513305202807175952964738282863187261020576373977620363000039237928269456964521755600302383493481609482635424370756719840606778262428215334764690505037641919257555209260322012506342353744165146938205865203482751501478553107845735066093673814792147435844480095945013034639834952964208820080778415294204214158731771347712952474996115770091384381247656583843605424966892610322897027349335867175125968857775969)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [34388009956583444469836,5395033893104598703617467942593711546035294537277879638124,5174360963117194666684139170815886702287149166,20771623995141681014752196869380207,9946818448224076266951494919852163209087473883,3138805309285158761905254620259086542683283835638165952853,2911978684108687362814353126499150370414637039083657916387833219012966,85080734133479679407415410038395656551,5709671416650001142848737750096235078928357737,3451278010908712554009607015840528161818478425776738669916258946144625,1197937505223938105140222443771181164583304,28558900489821162807697973338233225,355454697449954240472196665883374330074566336442801605404703218078,19482031696802539788703,550787356797947081073721411858653736838884940675701152,43390466123021392081796137983558657388163016710440388487698942,261155132806010533268445695]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 977770336493361300570672475968798806710476953450312024843345636885584124095534038203387338354806429806658224947944633713692909310491362466723214726025072909632889635187512115198610068550295422737160855129122717940620361986096117239249812172565063804416903460079273278659964483790975280038024312947184938101198749471014968969541971580963640815191366500734730921250621300061861634029876214616096568931731406383130064808713715201645943613086098384819506436775028351713838736139763215496694257482490706282198109564253844508060286599766987608611729037013591749375261996974288660413884056841633171379813994423896888000731320209343227401467832571404070610975212290467119165908078082427749866964898760840029745309914500398291695246095599804767510552200430591664664908990930811809098279083530279534668108823004624278910100035944850634415513458649589677319476736531235219932980526275689590020888199074344881640631498988122772223361473287844116755894432473061028652235007783456651646412726940105793727025673914893559615172602836605153897538911718452036959121726290871007253820263356514624925004719912523508851008331246390745434918400566142873060488637034669770903161273583586329133453193868920677835274345214466639949958161080547877541035666013142896140604930090817347678258254338824404337376928648924795485486354264973424124735075117332970622553947852822617620932495518629546254628390224831191952793537339522354679207099861387408342659681501699765492649524330256789002587432862317586422184655518479471909513895042927117121892995582121471628800493919629428876124672888850603828544171604190537854218366398833835068876886482210156759573363926088115428485955807472932728400675709891307951289951967827052826990027964562234810326374010794894470047856088549105018016401581542982517703393517641283628955479267528897427995178592867376107055692445406175264616936811306056420723885578628905759052923695578532015004460968207383337818020095883517547180274532273272212739597595583963260672958021290305927975072328186350677111018132394577322973603710554664146345544840260090721398457572461718321325446461228693749842103947080584810805884985885756424046076319232502092835258892740846374448096379160603363262551401047073913461176271488824823894297958766490680254923105787467846944773676355575146136013569604714794466512751120220406156532802187141307449610652531130802724238366718922074118558679168712983168132779985362493215574361685009138096968248415101405319230247319833864452531875904006230834074478117637906378993479313429822419456286229240565555476785950771119854725773358609480172634864656120656344815422651624026497024652250292670083281534213401708143670005468606939005680863843391487449291748907226408859445646041705455512887928827828417428428402044285696611712099879096653276050663855236698464298184215804463844855412110173813189026178858920535879526247391225)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [17526081796417994928203347501472260,1053669611143396757917007701444640738124002889399327242,5296687736504520183108395923787830199966311499716142455359,5394947063826139743259161181567091753800799887677807024794,5709671412660775642841675329738924394325793435,253901430926938898808396445,2535523668783436422144662133406,170160088815503791401106830765908253347,25713387416616947559335377227321419935363489659543169400199906,46773628245196810254692401023944452720708388117220,4100244811620358978593323834121,25713951389941762972703698981433143936157799476816882205874981,25714049469656378389590633915642881555945551076120701956414281,5122653173201867000424539696477879243434997635471140081911437008984906,25713485511297339742490758043936890242165979380123738390813546,2254111490804156874202529509173364601478004,1608310523069367210249626378470538702511972664318694642933446658899428840609045398,546557873295577102988851978801353527361374230608731561692533543079305796344309680870070314067014030089121,7343339614038723102492610764810678799732826431520892854226087146947452979726306997350670468013055]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 304190931898402500247206691508512787791721795388678208121430877570220016606032004671918386408943876060789225518302017835067368339736274538074400785537964649055279880405826306046111755062548217591200294603173676498006905491978727444191229364258193280444609096618142252244236196203215161691253513606484440312959238254151602597510592299494640140773320764918771463217810405813954834869359356127291239746789990174116549090944045128064119715577912642544338954692014205912117562918527215279834787318482889059961418891679889897427896681422012276879799539355258620774598748302684557707711809903814277746688024881556145312638593443352042260387758669351102499252225632132348734866593660925360477242979049207799445696414923097283037044316258765061211384821864049772050063557786617085183597527521218684775850937758609601373861001859365516423797569447589354344652990401865919147149815728549297423181211456061306269252837091486010824040634650120219678163844186402942210454323612473620358013640907785679414670740494589272975652761222535964443399487522820421066541944348965842001143288558831910201060794005858943217982490486777109801217935209501443099080811167629654230523386540668443100166041053951695945462346275661432818580195617859054548574242952492423090838951366521173089833230174902184281936684213814529883974094034438611801096135468399519750416504886729826423126286030725887297641916766635470332332735598332550532050857942178927374199100380981085344638291125093715662332162583046581096810356132140401800545120502231622461791118550332814199006253199400768424159405189178447936375277267663404232202032200933021527007543056435763483719924398931615751213745145806612980284186311415102815648096316088430705388411759326490194728222632663353491705511597246105122684505378749544798000463381734610709898961784781243778807168883415591975997192296477967795868763594681585798921391232770644289900525696020451101429578175696462345159394371783320031803317125500332279294929588557992752750897779827282427755942611175081118401209887178000687834520747502843671189899871901246763426544479118746431408303218655645036117471707335247359375797864468619621128949651730265174573787045235720232516210875043272159758510044090171701258676307488721812547114844320549014686832399457617363515862413325651205251249258043224057837534429811630037141104080290289594675260573275284301245981042223914234879771283898574267869951781274123596614149705818713396386471574609950632157806976826262780679114427301965276779755391813044752535888433378862645564870837819618463523217710262130200664579452743387114778352817686411649771038683432174299077176092158143673124880692945631305634428668544197059925565023559851814257097795642758197811563380302182021385438176343380579249280560508022096758321791375830228441834434858456682690085686147676527935769981889440227920526747680411525059576)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [383147272008288621948597956361661379949093449613335590,696981374102832879576696538417925685959724,10385851615283154761030480879705165,2535569614457565370476894116986,46773717464514480085734663698425381218877042089096,658570182937877378986816580942228696264553105737735309,3138913074571093255385612081385767333475617066963538697565,210649694711254653535956398875095146791715959882592155101504626074,14688641868269394141647443772577394012113219513227196676542781385047694790,1584742191379025358923307441608,625323873681868530325261193398435900365403747915530157770704051657,14578213926720745734094594510788563975036510974394591101143915468476014043,6942609781920348510943261401628633127485411422193716781685922995871760392693453441413000884280831]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 606248740914989308326562597851973164227100665379122302911632770785154272207330270123839455918665819438645521495893064512192384386963107770294347173262149667461153747913490639388497662088154698150464762136440641148607049475779812535260336649709092759649354766226772885526420517547124758853806570748239412205928799701354636131752436095485673628368132071483414287034452581504360679786016482480100258069274698298559708577465465729969341093257725699212683063187465932432520008708960633882931226386559194738705253568690351584446924826517448049362215744048108625954194434982613055895604012901295815314799634242013087334625629964268107559689368366256439773917019207106289594276825795168165696621054933034177937548757276374024188940785871386606090868406450748937813129493872310574168909566007402988038295881755611862188756702420792596481944167250153097319259258024896486413085074656362156289443177499811510131892485050076171160403346607820097454717531440495570663971979248961934950311013818348831410290642949677288112287010711202831469650099823178704605133380558274599240730469052557164797640095575911849816895043798533167506163922469956438718006883121046388619111390829494024133316608655342414017434649408688677869312341962733421531212120199430927910640208209724451951961652592536412568823608225042904962970751310015640607685990833874271581243792614801329591277381654048043096409427549834800839516867993442253034412448398438156480944359067526256537255991323720743326220447837691080979423900765571114296801690726719359560817581331153644962167500774727411187726694873491672517020093136543145062124415803101915597143255249762553264084270389415329255392762065722456995039109984868697092331153611011323834560407345179417158210635970792661896662055890718574658251217640040075519923996677466138911983533812868371723843637379136487417558885233932019044552316824177605902660064808648034562333515825792097697437060069644394057871374190418989389687657604179963079736945279687857697322522736574636056039865822418499365190216792466259330430003135788909725611931751755765284259373686828570297580737321009448566969852413805990910173850799995834908337446525927022729050613051082223454793920728529752494945362011290051569137032780552735993008344595090307279163061614851713396992918336285588617703548328169072790135694085998451535604334270012653652065719359567928500190866442001390814137397950889888694308368800537833966191172068838915319784167433002348717084096635404741539500388705529945766420036272433687645363175537184615537650891438038303860967055113958294060170798771507352415164423456133366613416880532654216131992374015830148247705485210385818112769098139923517445697757802853267680574483710834274687903076376119563312257548819828183889212894788778171996971834488153263628273742112146515514452221)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [25475914766627096899847914417217056,210649694711158871833812237395136437916273458924852781057841716911,3138913072012350341906240149308625179263143311242900692656,5149659193996671700787746692522007792653471155100113520127912719048397,25714074025502896482856637767293602869326371649528718965497573,2060145019929353439854069309165,1393934830117289168279579051821067371831036,25714074034482362542617705296737042481535214522294768509542228,1725642299074622713531667991938479722848745053169083561753239804600211,210649694711257646691309652564271546808614948223534714662347497366,5122607099074262021605058044366735283325076479578715544544565105418187,170083767529022184551711455446678625075668134627037741424925553774860769320912,28271278678753223601735311374309841960948569310806387271530301713002422271]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 42205306500828318105529443843331142944012147469087304971302412353571155793018884472589765416593421571401968919913439181451208010948432834392291205969885397670200408977780918893664830171245653536302447649324741223611955141156185305084728088915115586873842987367725877861943525080873456383662381207604537706513620454777129657973867227255383986010989672040981785975634857792620292173952111179789244395785391155727679586537928231577459686838475928604031531974071619615132772907016155348439339650679589484470675377223475081780905116694716705957611253435421073506764490582333513186689937034792983760500014013359736883487542132326993243994849386205848478103360830779683085965166982705993149500280045797678366564321637928834685250516766684980216386136016202480084397209696168697750668802016621885047824422717121037806923735872980030614499686640400332122099824068100012041866758411842944972998240910451261852247005964591757143257086671550964707441303755592558875272365484183583645518818839576584695239407757154381855999925209397899100541756192621694538319074197837194488608701340889319672981079950248553331534534091625362508864314067100638949368381286008693300021034297850672047339846180051686745612153922064372130955620988995155267476056690608327391599241877331764437181615882110866297185916087542235046414912492504794029027612085644715351524546111345340678710114645279361918127439985260233928131352449856581305238721948365421814822682321359371552274006154546351561276929423726057728475766590905189580901801700266978031393479382007611009761548617103845893425759068243374713044116605037720692693147034541138169360569895929572160973750158098285389181863050165168004902735115418563223123187891791437871891638388199795473921856606219215511432293614161835330676257865411439502451279272265520758973429359404725823928567108596717283317502911720063856463744168796796677423719622793628932821238462764083365768868782727464815061617308585332799496750597301196089992626265870624161891968211941891487361882184130924451733904629626649318074342900056692757338213874898666831087186374413839146280180885329164870009565288401415686358848302549087026627737691681782789314733305988602354986774344285288429718035327398993609464818657674488870308842888573897846476133791498172657512558907304855374490642877684383414030253249397740020838768195229272909006103777970348605124503179086563363238771826259292633581068140757891200723269227769162553832723667929348368586608347154321288895789613679764166941389785396944264208283145524663963476067141051183663418740243317655171175990530509990596629290268052372249732745223471737512540059584967074285386973963944056093800700960609071676636117253361379617065933643200520325417466173283606859004079167359867432917611113166792344389885976954298432299567828756051585864137716306701285228)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3138913072013286984094943729544186590475940595673608904730,3138925035499288909472314190649042259099436567495981817922,285335421148453955318243396,1132582019070772789593884838958237592608838,83968790560857883665128205353010952274606923972343530946846802,114737691882038942499511123993601401563862595952777,383167734547792601836480748780250802410310831054413964,1053644765793973547315362121225319403101574807970930890,3783443383625230885503444672790,3451278010907339438004991179423439082882151748748216279662782438596891,25476241667431425252390277324103965,42075580208582377565945899051981657124104204755534989960193343172471316878,83968790560857883665128208676405539518717547222981931212235153,3783414369405650210799482790318,2003737441877826417766341115988331281703346,13952217643278225829436912621454769532170835776096335902184414818729657225803798357698919837098495]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 26459049548504807082684912716195001765174735959358443834982755961507131869241967054643235925391583106077571561319903641469053095310628212002297732230712015272211683793010504630057333089537540297766726806368143402930878779847675656804237566166692908938051418163587126820711623766580690156207354352972681288159878824008186551917522141541716330564364181781120888201488844411085573650462227942093947005507734185877738185982873734293320899739377506979326601364802390171006992635550276142222916352557651131555931898684185997256887704690888836417020368270195104446411602788201994254073096692186896732829408329417500433769519758564805501445864309344455192742023217809647272848829537703329067405923102362082484686101451574056728709748066629695388280383176867101942794023717234522089404934100723841634311957555416676842456164021162126963364600899409329918782554054966529942216219304346782361271275910983261577850017183758252144132038242254637390928960395219313281108575128497299557778256026391353113281491338617818006156693781833577205802931405045580802254825827544977117786237111143690580265435566211638842063357435420536701390608499067755353945538508881697205454945408543921368389856549232952658006279629293305157420312717199783657468472573079452045192956133659225535600007098280278850256467303596094299225580790073898216808904614894360412044460156268554241529494354775305967756306920452155455817759524000955443058823786959936271850328448537299663899832801540207322438743400329340882708265596053752691801553221053319850815397727928033992085687724653814731159445244440181448191919391194196558941135389633329680192692832699285617130551659949640546428883442883832153325407350781391008972292168460186361048868091077282987599772822831376701959275850505713396018979754276786824770598632917651506348373701826367487119585106249137425311060556616100407333383216349231449814775262803484533867922792860545457641323770983185037933328610332452503781844508901180214078529255702802821814044655693410861616563236037139094673644767517963342772053282563855136296244166084173108384107477740960780236673987892266562749981252199285347241211070084703094854790970584205353829580821382056304832780499523605760098577520511531821091774666557155892021652145872171402171954381376291652715655528986193646549147357715337593570394532547016355271770572187910495683876748704538611728229926686767012061366972984284654245867012210871841494323210868597280533005768206599462230126902047883023659259478114163780742715347421646572748145413587722196935450842606211046264252480831511213628338965434564831224454431276760951576932228667062767462267550667523411754254950032453349242220331986222034923721870242787001186320928455831544224484624785224602983294139688053589923714246974095316734567144789071865828538189396809883141565620403545981691278814033984691742615761048)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3367337155829680722554127016513,2535598632220019807639113589346,19960030355466986186761991059464806,2535528504486714880661361877607,5136179220663047332054368695574662616270644930523310510216536524219150,1871978128940227150820040270765,42074771372334552902156640522640911988589623486024194354548545688237925364,76533563282869911161595418956105030218411253097966751204140026,853402082087267786870841335653922496646932785445367267480660406226551176087372412732438773860456466899967]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 546765497436865642275522694326359981339839513851062765833098012140219801621566857634887031885569055033913741957768492477655821932308552504028740759782539055664444369268116387650181875622082662239703958153195807743357977790820859204365899830437675200677913389096041815025381560044219423986359976412086745127166506374404676069104252463997843474074265456728519272874122235710935812416607170606331582358121609031805655131736501114237135094366556423092871974137016782891912982223715448909861584350456992572761866374030336161454644962314381871304214656979307091922934853790492197915644547121928645912415947218472948643522798812297330937048482603283516665694449941452846620800167499577949368538589811993017845363128764956038808183268510933363298003296788154496310739007638445267169287592352990946965928599514850044418274293463505007105870685159276699710180713683005653302330255422845581956615040108205887932044211453667672594695741747697230821392445186129174454776632652066149627260652435613587202891993684918640049897436573122129989509216611891860241902535558185445337491640648360701251527219274712284128317893105546745913467967009318810822490552018828549649900362472943933433880817643637026080198026873264423161018102413185274087238413320401004334486234643497595489443478956063912660155040253092926400617976131753521865930119658932224317919182362567927582648869588755030142407238045546094968650106342182400438110613252104113043735813114126571200813264238605511452069043107224497823825036186490179928192416446663987880121528620973338312012149974756037835469312874898744055697114715170331476489105847895696971278393057723982658101410563759391513719207134522888719443167047007404611874700950097915888304330059973814484528538854027421748301187061828689460309905157981556972704811336609270909713398144937452115089714710186193572479451446823632986637804902397263319076680457711848059826727021047787136164045769269942862441835661635967040824480014300666382421318349291481062916145429398591175946972422355217569821586261409275204039583280467917583725804600763609652576659101592043376398882336468530088644691227582633556459766077761523686472714966799715707840990537161635276807416692610979033054994644071468663774926227295440784995810246408289170144098451100456621581176331238556254679870655697601559430115246252054929386513862087687583674570985109900542910971273833238212102829343089479990055059268319378019800486468347406235274685839128701503149064088280402391030633621171609185570160665015305337333919175726044145553457318783055861050376443247566152330882436829252767977908595255159538380179838732599673736963909726355322270074842724883206283524958179794649612056652550806124737681677425626364518245244279605875992194010126919713307909848631107908442948811260245838181474732961944)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2535598623364970281461831853209,30992789678530975202189394372977963,3138925035499288909472313866120582661768917749934036772141,1822441188097977417226865108270,83565927869654366254693435583032465133173774312646450940273986,18824235340775347997534425465775433,265995558306801545015485772,295005056259517751550960974,261158970233154638063101264,5174360963117194696409209141979780315047683411,295012141034357510748792149,309521316328595364503643479,3763492480676610742041685419352,34977260815278487692634,345591312190401812982887006099947725663047585062807531551798089764341371266418,4129955372563208105190902818199,18596551996449538074029,2535528505667036179848013309362,23965343841799105663760902994301427071780289077635838198435862612114040254,2535603466890064579184571409858,23965343841800110907275925055829844946229442377245451277600537190328591857,5174322840856977451371709639765039052998993396,9023716914911287590193906278809509151404905559978089735679]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 412731822407948510577692336493484098194350210978891257370912308688918558647277850892709819482909074042736806997675833053711716224648904323464947724649179665269392256079789081908220813962364686077760291908777944726326253059769591895261268805815044971229086840995936971038419773187174332302940239472180591367926148764266887245801842605558530744571753569668383439880067139761975683656078949218126259508054147226823832958543747255209428467864467021303626225238907349594477394204519973565348346749205368595736188896477730733773463855822472353517415351031850479499584255565660868112139059645576579801441852131075159944912843951122621830367419253416143190010367778144804884850892722164231061656281544818954335936087126746350311616308829055185258393173839519730102737682062648640684121860957371036935935557053885343908974541237433956374299387121700826671686837576189056735588947819284865296936667922283521406663153298218975966458368333525993997669624739115392911956394406985813208086440559745636487851965833396410520257342851058802151922301409528526567354108030316811327965230289773327009357972671440357503749871287433574384730400592628917139331252105690183502590222741304662401002546915308257003244511844399305632114144591570169574947115507310582865559015742999234445000588851611203609865553909786437095578039417940492652484160466985861220880099856856103670278953834558013756767827548454519287803891811228842865635099494935202803313920568864651384678515534590137167699801900659396548706757033372504391398641969926169822701865953730837309648888647041332780777020665756590783005205447132397869205735740725488498007274018859522340917604773934482027002829213528009028592909604985468909717358956378294953319982586909461548893014989777798766499497336643005065186381942913223177825199141665302841823842669113693614378425772838416966996104332902044864242689198046136283136323094252080920461350386830092747835472990346945391306702591886457731658999754902899625121186525286819683796268818518317352034085670505803917595078710878613983439550406200691162458518577319731635005947772670807922126472090317019536539610457593539770106333069425311365837437364697168850733976458449694277405893485114593311587153243433207008379038304852373613822571732661122503602529392509182961654148678252375928821867701753084664887474033016159812527480579045005045503416938306836424069511830354212901976444397053636369037481650889304691359218029623545152413747719465042666304323443092694998765691001688585873124207654378947944411500811209048843161289161673342673286839878709490248989098895980999988644530342732752234892044336816984494781965232762651416488248192769402942115533905667845312458573761354752515260971579481475354914493458578644265198633829605483099855237875771897146183656804889167278402128287256388579445231476497510368109017473131204354102324332499685031328777)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [383170293290853103796066174689722417140712127477671438,139583219716643022757180121281525983346585256879636,2965804783280751149897267929865136684085305522608088453674667763721853,377182886458134060153290605522074959534712563228501632,6277832112066457991883334463282903981228464064354465932963,696982703006072400959157512361247574582949,24795396738501280458406,35126762262324090005161,1862084285050087471287615645354,2282660128310595799843307165452770002195740953251496487150167566979957764779304678,87048562294651247594202858,357111451652632730801841672458676847855544743489764563116504803123,34536232504480978462517,2535567194687464722361937258295,730409567712768916040561104438254665990005277121865542,85080409535697858171204295729114801992,32468539656637070862155,20771663601974991489778396503762764,85080409535697858466352200908467627854,2925364862276179317103517205203895212302894266548836724625540303447904,2925364862276473556247363455864700014932107125912091522536999555065712,658540951299449868091886277734930964181363800974845821,5983524158168349081091899418852219038240949529919904835474,11196161130149509547426120221242460339930949539,15254035992299359008612283017783204,1393921536620168840063261458843944339662770,19481311094466365253555,1465890276201089980684429846452,40640852871619103051616832219406006203455648708587413039426705831609526203,3451230273598196406524084888961390586872352306524049189735175152887794,12282972617381296174819104716005003614264602314748604418237386087429741004084069202732434814691327]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 827339700188192326148464835935700507044726185176681058465464023688727923559251060867526551121272890252151621187582738497448362280991126121807752374569095033715701639112201577246195617355545056218084074750634148792028617337432699538284690458337495962493442094201949210947009850089853147682130385736269681965339462991224203078082879356071084704240395967962955480139429885545223727167815864842260152573801311724834722082067822766699494153686101924373527117903269524908282420528783453320985054294653445505730034831772169088319190371898035083897992262005681216232302425359812672623890607699235605368424722533309868390164012444072563764681878714690049540577912455310777880906312533827545932961265051454207035786123847232195386346586914094024868015392598760731471813940394120378051655497280715137149543251858309403903542959984611631542423067475478607721804212832200807112042273975514226541468316735626416495755326812907711053453603282977168775857807804755724211803804369002524606837116901440033443323561457128823625173098433060010579340637211234355694110892656527340464285864756956640414529608178910606085837973285685903227871940199433362840254033556853893751151804935154101831966493825230844726054955277315656155523231848889860748997762057743336620327922463519829072805780336607513102433286097942766113640172148759778550842141305094029486043657681337300341453810525498604606348246178865545722990226418239859963858728055839676070117889740248053785649606888299786686735260056316827153085707184303463886779463973389317771061211160390662706066850705259990712425615221977745897411462961892043034324229929752456801866462954704810163737983086395358765190079757025170976016821634370727640235773946959283443155897081064198711179010302533142344576609763824097873600758949862862087875103903028995525474329205376956009945132837731409244269969267036498352956425325904628421938299180362456104166175366933951832570326162310151857702056132294523231547783449043338866293856333369540419885577998122642151500803113892162743543707528515322437528005480757589346374220927197745861223124908561823386554101042111297496698147883114598314835648623026176628253491571840980007231706257026209406161649410149995160623390136673979168061114770139700520295830437331063329679724232940652122085005470464007229262950015638293342796646976628671631616370610518559364758429857102950242953820207351013443091542676810969984622105745476771148989995060370714243450856547819521981899361983925880783917917326259744343454112100835143448584274292330984382983568007629416206109101859038740097051270891614272398608777228520532780322047658140971326865602119635857911916635211029463880526440307213438526660392941923901912322542528757605174322126051721161662759770522221434986075990406565556152107832981228933143762510653992374174609966344635034289739921935110277768025061)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [357100202914512806706957822877860646797820438855912153913040988189,42185199317173407004378601839772713417727850742338888492843753513712773245,357100202914539745835977149507424497642697118017545045089389537507,357100203037283060562204435256563354848517194193008431656782424434,357100202914608588409101984358483564013057385812902918135893879218,216683068182629600141556397684493117876,3451274720098601631579652843589494082444340300101142498154709474765291,104451502589085952818085683555404444582994844999261013142862810317265295085430328591114974029272214006,4583548050091207662646925954690038161522548537004597414090152828496383]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 467999420214721486674943975383631979748216598637885737528707019012398780721665149445352583853722658489150851750410432695916655736522867939645126304917999293872438895962650425678684963547413126844070768037412675990997270983164124425073254526946831724029817001033869844598861052495307947138092349240697372629014239476841772218731260014639785159548968283041335274715185693020922878515306268274683841733209677681551274546322035014215583688795765599945286182442595379471096208471329146413549636522680729771378310381802383166245610406758230679477298933783060859945777663967559500299545898017231446878596447867413393361905189862172458329442454121105090200130049462139378847773139558068362632632278469166263322271286774209543040207914011350523718162763481782227553058638294039124037231501195770955821097709757385784498682103646328025281119025964997735588594595316984348744937743870487121532051361213965147620332373287785010993021712226015666415176239800137237804681095380373913842371606200511975314751119066445575409030571868207886149789776320827561258642652036116569956005540567992220836718507137609314336570580645554857880948345452173114472779579826194092431369354816203769219674140096965516156112697886016778390035220874875324654867117870292785390741696679492478515010300751114639443480819867262265293707390750978678568872614717174332391121056297678489393590153318523586159979559949065715456750396504493058792142886535540872969524140240329135008829321700079188504398697026642584425148904651678379405836260122906141861019918900454634587511216265456176096779649544721915916486556727339540186588928283221604922752723029092727289047491608724532937451227436648545515022190191531345772003834765425601577064179336720732140780812401557978367593332895518824742543531425959464525925452654927702152016619868116510235132594152950871579004699564105825457874196636459834332772383327242621832586087464224309068671491940891908451084215688779596281415333561826358893431492967843708899923555580005540487534540976658539495852892153137233836273718529231326443648213800602711891362014676871120567509191680273218145995269703393073262643829864539862187718761326249094333718585557475868132294305743734833423531838236587604832904018364367523820512475365959314701577828975229858582843221814983916608001758132479618018348873433924084309274625263707804148056681747584075806251800713460931904896149073028039958871708934097432243253296215191690551222458170250034140184748805107788569475380559258221795132468509171586534023260923077184992345519075415892486673789644365743886318126339254089261602142539826244001981541704514670261809398767251691671693149331899327009527860390733056701323123830073771239018471039333943401186344406108968078556824306630581528943725969291273250717005)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5983572038788865088123161797606243761160524830465726409261,43591333363587989099970437362695570026464734627086790302263983,10385792179650617452506596968000176,1862084279737208899713297312505,2030448966096610019133438323604,25714098581349414576122641618295267263511350521601310134266847,20771505123888708074341511910157280,20771534851374907582130056791616483,115806115217155608713157930810721476777087218050330024657263107471356700552184,2535528504486444453575875587065,2139387689553291005825381067775]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 16930946937231054298509184930882504234724322182659873855665513528833549720263856410347135944970703073234014065794148807562506955439673333646128269911648774737925056526011959666951034529159536557700629434044678583875999060098310898287973563214687901294410604651170276383421920889567376114533481899166178798114534886925219535936834508904026598277736532254081613287069962048675240680033901947904678172376251518346804482502128344389353395041246316607294983450406765339866474720546328882391938259546742937087829195593213313153015675290479648812468345679596200254215884050932425319178192091318254345260459202627481755159756310151374878397005402668925121422979829109315232333832768032764695602062973108963028272370616585262503683487283749913415499641091411436044967356141093169742197652310246472534403871049827381774111737517155201997136841487549971026325099116529864731747782388254865716020211609579478149068308977798548887263838836541999485129198764631307577175070176006633652024710807684126357332393001780711770806738738706434206221924162406755632645264008349289564463231205799903210841114569318292197881472860299354938610227982143274500177350131307942607814965304964317033049035291831572413529734326580201702530329943750283520115907721863859382247421495115173960513395633665018522114201490316438953003720504134736868334721070642602397930916481404617489666648603557624861478131039874122890546016556435065993355264412989135617861764050245593187189579630926890272347408982694189060169193935605754845559504767276762302132297836003799800112863957627408727598599428284061794622243408175850520208955700916373261868256830091263913031499853618380576898853703784258386696785540560818440780065242919082854831035657256068364462568371107664807051600024583602340207694795146317456043747252744283955147737497920390743333105988062175419864964857111601433691146099342524815644643372798230554798925656115145490278994017297539322622052891254728909680139622215509572021074591092801234054816466165644570415130285245017959551370820483305202481756465706467942701505752872136448419822569647402522395140208108763774108018309441925536785500912708463844678363619385876620265248762485661558667584955689580892918364549208239484331949326030506632028067849128689944785841891405562601665113117867085871920131635992121466520022236253837170164939018573488905101508825672207502729312630347054488663219471994491952320648862068411127421217891790484014535980525458727254491061768468173073146414886263418970501122542850879214303608874674978211716004393853498051517575093310312148055339257168926348307493226652467877228058912052271453218650454718030772900291745177368887708302909836470766726179012495923716145651967601377437286887853571378022271657724711676790520948449009938282132533830566761169644587363344)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [30108635492477640698881,646568329886233642290372947367375849179129173879712979,20284588605422479766244762825157872,3138913062877875894715607941534433049978420728534644714929,286545675079834017578118579,3138802316129805508216078139112549140916323280590268165585,362036716365904821272291911059259568204510682759202245530893053414,44193934959574524477794963112377627330389913152607368562241013,34536322565478410055158,20771623931068611458121400266485240,20771604154242273945168182605442559]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 14644170606345520997222222702853717375751012077761220019786465568574604819551768519666086810904723048749713378869001447553787666575161578797767490214180987985210869069891041200888887055120048982759585593865933212385206650762934588103829202399720867982682898043553502921310486842189136556803551346955165460150618394638029244536623454199256828180175661064493881338369096530613434098216432122741545860213135583448781842130764632092095395634933660667885598931995354709901018921912075051790214335473012448621470054058796498171307764403337562550020579152217024463441776325303014659765623192088223084940642810138889079046877370317697681354130752191612712901894706234511524078066022253724998842032786834257769090558617322012711194757789358806736368389306881624526667072876124486983339547852738324684171599029223961172868545416767056084279175578755678475255406801299144870147914460664635070778310994246623690822863241531304160784504221420983853433736309314840628666049832362955423674463123691567314348896449718518124586630001283110083144367234404937775252132198023704200112857737693060164037918565045584528845677211759230843116699347982292070418574327710916626236171274780646951549698858033567765053554460734726153497602351539681888566693623837167644941235468083740351510574614396115544665471163107435960005533567660724266289813730130132296539422553346533633159235698032245040379251634564853666279661608064432922508504397877746665650545342405463464627403735620094350884622852759654436600966850885771118248901745670188135401026536824761726629211632905885369235692827590277395874321588728471080848334176122022811125844115358701193486844991810984246523393855385839763673861745430095000579839174041205466533416819535768789836113293234193846665859717256520154882490192786863040427786757023015347803728826633016234141152027375388052717321313632475711878173165407353039747527329748606472069067683879615835784787356467813111940078603209234043172790428484205399543904621238970460899164577794977931425303659240184397437471478385190957007889881302830683496939858365552126704530030489050454296493075922300859138566115421494168251974732170760165565424478557560299752031641812651440664141205105387036023889807383914395334714288402973870566817352711407386208433314799047058001456518215485244570831871799683850458274200022569290842069310360116064537002761254335877851936068561577744588944734114681879398932438365182108247199457129071126893508957333323642550994610996988738297040611243826298595539915291390091770609749218578639816258141636385111072181165761413669229794507665315744442389051252639752682048621380548384136504957410063226226357209011257122489612475383387836009802675809931590994367229642823195089197891194309929178810031676837438374841240204554593351590788440)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1339498958115557432478834268451795490369028,383147272008288621948597956361662560612793751563562930,454574999820965605759807411,2535562346144171509243148300215,2139339323665582931502223388602,85080409565402373894641550811883794364,3387157494051966750932156608449,236630168396481928782963299904695988166,16714448743360997212434284463812551,4340533261757804347915958766114208175348266254766965157832,4340551220689923870051017652993432593034011786866053246921,565753132672174828649608155280626292482167739964092362,383147272008288621948922484821259153261848365126545355,383147272008288621948597956355616750851033498147778508,4340410536542314397336111366291435323630539706799466377165,4634649684773069970133622750115349185034186677226515623889,4340410519004205535492787378846031224759120214327432736722,4305962470803566547,28927161102461859164116,44193935019438362382912173617521084112455688926584732935155669,261158970233192013135507414,3723878399419478584238955851735,411052636684676875802013656,3451235228192005753576025624616749452774831839988642729450764023263196,253904972629681872006574045,243562799136326756149522980829881364380797659219825115793239470046,421284522450130473232376197062203582119949888974875949083201531871,302808194322818061834476654653851191611434533837334826140951801824,411402656946774236170189139911128448545981228852685291761365839841,268403669200385184256389090,413471373767621662277955555,3723985993964926137249604333540,3723985993964836027870440353765,28558900489820425064035816133423078,2535598628087192530390775525351,421298585315777467710418337003658006546385871717752730562704338920,3367459261469784698387616657385,2139414281789306021509197721578,684574292339903478129565853349689673115215993514996773037126610923,28559781940611000341638938524413932,20771604146999492466574563649810413,30831451430294897800409577956470766,4745241893438545873956572743234002783399162587036792183154607804280815,249922448552422044208484159472370610160,5709682289068445435367653928243667139820318705,696981373615817339213923635121848692043762,9679046146374939158731400520604048405415129075,383158965002685397439787751089412298244005319819030516,766017045262893760116902831104655811367424684233571441246378156106514532202277236720508760063]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 4381455202302697260894232659503381425280315090742626049306490007170754563028450587484185019903382260475229867734586266781532376219634490686654647437604172808442139307531739553555980678349548405878537828527181798491909963644901742525173361317218361580410721312057119766031229963304496993368136531485805024445507270089283847077505586217264616474685402840964703504820750664491922813315018444035226684044465919667398237151531234144998201065058979071839085712169576468288948273923076550105294326218717898347239847681623578903150773202026116517975508326146768833823062305125002970558116661820492735584158757887755470583482100910535734795279841615070277430116576511175206638519630533551099566990563272275727151735198019092905978023220358823163569805588054098067961602542605139199952445559993167185158099410046769563903855694868376778941060530477680180269273472003045486145137252627461934208151224940683641958326644423672517388208067094655691634988508184233245473811570557711369093269035130242301468346509622802527772471738561218773838392268399245552664022911087940605579021479472013727027390901702415174776659930119909187026413314847174996165883065277724738235201240033824540788073431568687865186058289743830678041303682018199632537729766671854954222224154862745876627840638705942109046149751300104069560490105538098765375216062072099897278482046896479328278474453087953263822327173082420852985897279301119210155677436744324650708673308314685350250701214569644231961755956926300007449643139926808412680229056320604297426870614688786319071929046389807857022245345529670462544040508423531260692027651552918317418475935987684160683530950972692490799128415534103203660215743826736931214163596457234201379280951259201253994964654008376994462590334489778673324549479590931530677650532987552706939122310589444855458015891877620750914686741712312348853475396559165861290402346018078890205469361462196205305639464176001069801630573840349843737993231233595691989732386605647614596239949124644676020399814625071078395670461695388657420750584360059831313246532490732908579203197941496425377758925418344579050521359342176830343212329895336784810237767938753455967446777990447926532611704958822923635955951720149752310901581546020375619123708726066632973713085335283745720866366772742811859249109744468408102892748543029666481794174323425920783310026434048107924985768946935971891812860023667496001792593807426542646123499207638579138878808911501752043303342375369479470436682931952911464191593716528484465069317866387610958894126992412231860778873094801821252447883350083165799244873722958742957623310775129961387861087970867074608887149569727898808336176324374082120818586432401415206494724984184066210498760914076291868131199976677747566081792778421557936646878737303731737733380751492326288030057554346361170953737585307227063544471116035622000643212887409861260842804135735890239444813799645149232971870045677528235570453416991683350936940)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [302804980446912144599422940148037169734854558167029819670828314634,34536322565486464954380,3006244703282874847298954895854168905683940590618037915984715219103781,111947935784,4169529558678970041954773594154,873017064452139,30937186684573605237287984791925628386315967655580396320878639,21842746636452204703795,411420333265261085063220101494144201334608973085616902482554155061,297410510623926146120347703,10385831803405642486952454503821368,309521317301386068491071548,1725640651762235560632986509748099371812883127230754824888189066833985,33945450215193973846085,25713460892593828390853851852205514605065357792668505080131654,28640030157249989430477396732702797,309521022099574049157312591,143572526677257799496838896751829086293,20771623995146403237001118296862807,412262447948007033103249496,124239058352607228393562359410718467345039623876701,696981372074324498775601407787229225447519,51428000841639209331996924799563935590616830055913654638669920,85080734133479679112177364690332020833,411425154079573469624190843109615404124504205482656554626759159908,2198845085706867772596064841832,2198847497065253061516075757673,20284727295819214663316008589946986,4248764971648702724182182490219,383158965091953712448359063840540139259225665339551852,43390466123041855334923964224421390335895423896405338120155348,18554916981897254793003240806308420325017874648,649561485373487827235755832063880149168137998030139612,5709671416650001142848735684060898821847707869,3138802316129805508216078139112543095106597557929964368129,294996496465969952686633219,3367308141019678125708656046340,2179001769923538232430102606086,249912469606897050685832703600873992459,210649694122743441134569286684548190095986580086109395354548334908,25714073890810174746397195191259763637937701087441815083577832,38873614709879865182932777993900025073294397711209399849931253169986630138,3451182563407751570350604026591273595070884317727937738818046203949564,566288351079350251868160763676315152052735]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 12319421136657372215392212921479807030802598463266209214287098341202245673585593442975239326033068679156241063490197023988130562572080701259649282263744504382110402146648441807169720218686363801409284170143880532034644503753853142246294235100833642148488447840763133787501937283204381617079036874831969860743183372333978094214190933716531009690718506327632197629478689095476464322373180720718962608636809533749467233882562850606879415879530781563615507447309521462038368254389516358941334352086271247703747167761193363274503095340335877232661377998710382985739767973990371848507043236795216758270297996863060703688291362094374276193936639785798193147155186616128321749842775437132945191410978490684181290333101394426959972562435838809584678446347455512089871816243572789091342259421081383710940994340137977378341066814319926101284839297347978995932832326377448576218251268416260373361370721297817332665052811138880572221941239437030030508431358703459896745480975100989224602273050869037289368956916601461216064361226806678596062789732387504096107441163493995286867940506513335108914291842514728821072121959108499311782131878317332026023440863102934202010522679212172908654538517219973232323349595298413317384500427839833414926534364673358278620179319446734164466438499512612814836469885212176208355521409982373075223460011751344293957901127912062439226974774741735103588587543972879585215221808351824957825776784312298552505754254211050376251466879436495917365764925125420571284051198889790824745595436389907326984436872771978222311579395450501307219084459662960453675871962601031081551086918431795716989525272598774682778308610476184328440137258124157724206846048206834574525530353483895359649516059054519220357401458711233791778225423634497282594636733586827471649967519411448440633203591022789219771900521097174016480244931855099296219786241343398902488438868336024846031357336683266838891908375118728913498889775284417705851452223260708541560277067142023091282884187255982524232366426346779494414489125605041273878438445964066077802480448192912226861001627826560768641103597290387280711216070770679040970451119286406656308973686554257510436018078873310937841638458329008082375467521577503921327230931818429605440472671043253569990481939883051897608791874469237834768850995516915311171394055536713328482524005724514096574658855989037223274249166792098748034474359200508501990895287357502442163572825327168214805063239298242956077427072433663059205342679874551886441204360680886453087628544750717311188787028720054936727811407537409693907642566088807426305225466828552400235979842807978719325774792317141315406529493601777413567019794060244471505556032403712931209042109894835291995652954981325684712389306087793518283246403472068397949404281247830090577478661116260132747408006651247561580258808721314942515121155121917468806305888465230121087536647241589634284566744767857296291202624900118941963823020994695956340052549563902617331452295762827528940259229485)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [5040518369665793692715454110888896775879979522,171899645273911013416563970713572787205949046649110328647769360478355054817997,383147272008288621948597956355616750887071091259765585,30992789678531417924047163402220371,210650095612055219343595954837736156700686961383009946535123645271,461828554846790351815930713,24296722105250441700461333371540686685273563874196474469097814741309879136,14136488680552614792212716853470957542015092911952943322492052997335839621,3451182563407751570350604026591274924947927121944639744185536371651462,147561833257429197462560439597172552608,5709682307679341257258198414485883061760684967,880090065169735353800739743085161680722892362334884856152910384195611702486369812356025185204,20660218414142886973457362097233441411700746197647331815471504612360547207134590844999538129717936574238486219815729911722941,115806115271087020378419643524015244627459248528302791028213543271754799412186,13114423170134138878167013501222655584787214077200703037532917831173217832177945179111,5709606073129739407595540128345033180401267698,15542744492977783991143183050378461414711004421827539564538522569351208923729370969079,841170200003868970083410355687115895282246667989578751]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 105305828715971629081493353555632377188397426356530565380976867141609056382744790871007576104025062750625158226089393265820633865900647440062753181420031218284484000072992125080021305537143666256114724105676825569024553577829741254406790703656618693032968079873467237431033714340768475914066552626631544658524741856972634554014788326155107035237741966442805292436693848118809275383662895696533839824847228338089021543379571268857444500552348161050968590945854716442853819242852259224017958723437706758270637729264756223624125439376171878770132756719963989566680628408452767793318166525898877231432453175025788463680352423312963039247602621021719716006282584776583377070952410362856796778766047514998377462519450999699889192238320316134607409712982186813004372579443346369171280315584883634470232083592701728636242840054677198887269239762578707418186202665907062566355900973736625362511224569592471243896946668923515205177962947155544082939826534850364058208773167468570354059116993735168066647493114247233335352583088277164292668703492616081984281239305343526322720595176632961510930826860682778122119421220350613336676963806569767659789939894352723869787772834100797124130598626932832520646503527144299584398456826240327221079818654159454734577799390048957351499816469247199253505271976113258692042730047576235417883307853668021285322150433313791024554471078020493571727725432683271270440327726580691952413411565846776806305378774765508604195649998228676358886216221871500075078770464895671480949034751102545077531068553689513377235981368654558890598911892128913127210208710222488079736680712851772425283376102462022933754661985361937096748630270321551752274220590882264503779883799932992672118708146785367395283689518608690127838500396150528862570257340622552978377707796340203017583731486164078390127840288650455516914379252382209751257349061463541590799793808825133984851408164540480449526828942847559490812033873313806134258918575271492919209471603131960742448935273731462921925811394248405971305296247453902832451807640411035149884861762117192466606960679089641629709629842930966728123967852402737520543326439259034564804650025970642677622023324349269140195697499463783443393474270590287670431894667658196710564466097139021437510008066488027091541823766802912011837842871853792668771379655586669775436056789852239090489266858210709455244887954703169551256561977169548021824776449911297607139501656563498903516257002063041076765457013719935597003557283898197718572708513235947604169870261432182347758140619929678965226971715891039177513966990818800063069544588895461211232959677365824685155619766542778415863800018500297672418421640320997426479172945517574048707569741668543830524299701656603151796105925249987124443921838232704301519419432043911258356988440342932653400607081378259410099028)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [383154944981098481677887526887094787360130097960351211,9813504042794500957308707720564586615788041711,43592142542208674999939347987593976232243167660477813302719984,28272316755177644104743714701858884170206295628029692919075096941914650106,20770930606056988493135633035195902,8631661454486706159186365187215588321692570175744309261823]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 16248528320004991336142289429359874104302898571759313550374073584881864049796009124601914776803660494599085146446037499402094062017379601596601309137441069785646110012045935615380487555020028810374064101526661886614319324613529358698069105069408170226593426627527323866762231673841381913412293968515703329737459666806555170672699796833973262935773725508410377632781630925556035434640283705653263503094107516060003001137483295146759000501068594048018291571928383975935827223081012193731884566408561704456491638063573489170087823987817397361519591880923947249482671053760740373046005534525236266379733676275773213651202789056131698175801875970876490941193403589545988509906024738715843950462534151043731398013281010578190735204955027721424480682404421047314978019385631638131035039350975319548381540935524977363664668031506283650792641865713161348166907998638449300271412975828305972908337169461244002289059471636072868316027185634882314043553478463695749827621758027754193599745620988841510834219084797268829505430986466192678951895430537626025058568847932459920006854486527779820474120337121511230565466525785262500136513999168601022509334316207706581562568330464283853226443434597224131819572039967916855383931504138101687603213279982950275395292318921689612829332484274906956608351212566092703779925370946806345912051002401490644511269133392543851470164702729465681855137466820813110954048107305550394320452624047136520836779833391029182756939252609182204746078495959264027042816067790088210925034906872133914138470479345781510853762232837060257829893523809662660131789274687678113026854505824411617090956846597130950564899914821163625344530461573857148946854502105741558660233929651143879315776525748944543932433362558035404482895487478986992485690163163336573467403231969011222655669828325682269153209136246581276889387970845449307975216022917080134448999225627430017689361849889484116536253557777618645051635243972772559028091227494205730683366266899012963364207039161272204703841391165652829412540306091606106284935609433655395552939085365544868609954878775777649907864299782972951504832953999405007736012326676013511330400538972854796882480549025127172725118100331003600331934716572820283749058052207236877587829691687672851715115041915920879918497145239391256510061777221863491529703769269499642328820221193676524517272241684803457637789806026192382065240737385143935947918389990911068145823938829062247027999892139379719933540606221730198462452892943421897548500234647081985050675971474099401215345827089152007530305460011655093487465489188699567497585860669022752585247879470455707402240768015130560170741867019664954341122761374510599060972892222138737275951207269000025223347371964389889091256781923807920282341556162444322980796308705)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [46770907227574294671459711469191497906618689288185]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 506 s51 30208 (Replay.Compact.unpack 506 30208 7554556022220164944690898418596325257337894181465063972691932389424112461456635350947120648099458978997303466943141070578655661379879729846504585989242929267149542399880062060212819497104858039829136849374036476928339336466432767537903791583738631723034533547447224576295722255043381775752800530321814236185345981186634935147437370099727773492966600475853870259789173095233425594685531117532698915359042770341695111991637665193837955829499288642849523817694052963234009059029170642434046428468404286616505292965877212580476088371792109538637289150529206267259803774910287938988208149227753192819988792654497728265761078998769269047946788382983744582980067684653153828678878708860001502700196328946716070452136928833133015936091904666614788008802748889861216972067850335158869288287055872351657695946045194328984198544744134143930631073150437788920646612094786449017659409314784402925936030348051102008002357746877503065450187746644212525585587049030496908877385329125834960101521251654379412770204597293026138674859409354977474650089641552486898635466108327245571287086332148033196992170804337554840687745953673963995439126544752783803778390297562988446465109507778144138289266759215625382599211008261811972598774040655150071552832509946656160290900472570526180425697729827529622537536850867027391756195726721561994821776379988103523412538387839329504933603677821060111664103539205795532315924335472588206871949618937445813199256758085122791855950028969716008463364060743325469664622652052158203502715286466973409584791921058930633747134392761634855522760790100846223310708316594929642066258649708754127245701833710001666317427642512092089207895068916229031681831641910886213732258439658831867499249572585128852731367368696769092679059200443926986974831434917684899648506335418687878206627707061911815946943459400826019529013495965151768050887666846891685958370531670749363384452006113240645753495817742140240474071819043031423094271738884385403901241111674997010462783647339333565478598163615527317671848345164297988998254103547523465129649213994111958572492308314832388329963584750575834983913427806705511845862924494846895187336998151515184885411064356923853333551994228068171607016344310001476944724964379971497405115884228145772384798405023792300929858153944235053864031863682271931892763037638137153836335925071968658293114874676931633979366893682285735812505376248966279654938109082414315927296863549519564991809602538658724979323875333326471203467555480558070319868921282675268266114806076933971901810508050855752305105272988824861631242913879276547996577388857352550464089247484364963077268742384621594037628099507465261562614585490140159321383046530363808808198070432452647642727030393926939555626068949865568175660)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463487658439939090288640 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30713
  rw [show get s52 30713 = 340282366920938463487658439939090288640 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have choices : ∀ i : Nat, (340282366920938463487658439939090288640 : Nat).testBit i → i=12 ∨ i=18 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463487658439939090288640 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463487658439939090288640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463487658439939090288640 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
