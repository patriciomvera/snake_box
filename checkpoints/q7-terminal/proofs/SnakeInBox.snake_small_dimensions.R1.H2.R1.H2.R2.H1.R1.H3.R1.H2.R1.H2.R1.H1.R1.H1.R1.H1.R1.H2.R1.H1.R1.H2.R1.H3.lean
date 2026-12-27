import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,28589718409219,46182978195460,81367350284293,151736094461958,81369497767943,151738241945608,310099059052553,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,464034445496345,393666775060506,464035519238171,2911758290802637288882579902492,46981746717,49129230366,62014132255,49129426976,62014328865,62014591010,278079800105610851337310243,389272487235620,406864673280037,371679226531878,406866820894759,406864672362536,512422084644905,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,406868431835187,420063108370484,406868430917685,543208410681398,420062571368503,420062570451000,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,239715280654402,178141553659971,239714206650436,239718501879877,239714204815430,459650896138311,486040249208904,521224621297737,459650894303306,486039175204939,521223547293772,450852653797453,521227842523214,521223545458767,208928955142224,244113327231057,178142090596434,208928418009171,173741896601684,244117085327445,244112788262998,459651433074775,490438295785560,525622667874393,490437758652506,525622130741339,455251237245020,525626425970781,490437756817502,525622128906335,208932176760928,204533591281761,208931637792866,490441517404259,486042933760100,486042931925093,552014705430630,490440978436199,244119770468456,525629111111785,512434433658986,508035313406059,525628573192300,244120844341357,239722258862190,244120305373295,525630184984688,521231601340529,521231599505522,525629647851635,525629646016628,516831405510773,31947657334,33021399159,31409672312,31408623737,33021464698,31947067515,31946543228,31945494653,33020809342,33020285055,33019236480,26577834113,26576785538,22281818243,3664450022650534889795930886276,66311590021,67385331846,65774129287,65773605000,65772556425,67385397386,66311000203,66310475916,66309427341,67384742030,67384217743,67383169168,60941766801,60940718226,56645750931,302267762492004626020765844,274910391472277,266113224183958,266113223659671,266113222611096,274909317206169,274909316681882,274909315633307,257312835670172,257312834621597,257308539654302,556419732115615,547622564827296,547622564303009,547622563254434,556418657849507,556418657325220,556418656276645,538822176313510,538817880297639,279308438048936,266113761120425,266113760596138,266113759547563,279307900653740,279307900129453,279307899080878,560817778692271,547623101763760,547623101239473,547623100190898,560817241297075,560817240772788,560817239724213,543220759761078,279309511921847,274910928015544,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,270508584964286,560818852565183,556420268658880,556420268134593,556420267086018,560818315169987,560818314645700,560818313597125,552017925607622,398064284766412,398065358508242,468440545136856,30506893365331175986269552153202908,454574999821002989960433886,468433028944100,3723878398533656513547049144549,27585315141255268490995351576252646,36011917996005155180778,345287726633200,30830778016307463190435649757778165,111413072118,102286266615,36750057930947762262267,102285611261,86176993535,696956778759917285346620280948422588240129,468434102685959,111950074120,102285480201,109798592778,32470161148251430588684,295005647095979992025796877,1938453072505124126963317885607733932200209,250568889313218673551303019961871634709,297431763849446150641553686,236971304111765484544889111,3723878398533872666546276143384,3723878398533872686337485443353,249909873983393047769216939650610630939,101210689820,3733781910583005487027845075229,637615539443058664672567621270640141873319481126687017,33207976841616005435692,2828570663971066157,112486027566,101211738415,3733781915305948501027127824688,28558900489821163078034899139006769,28558900489821163059899554081837362,110875087155,94768959796,27747505070471363116819264557584698,3763492480381300689674971222331,409051883999548,252568979091303194586183087567119716670,16949764273098238051742470418896503136633884995,32470107067667943395653,3909597323735077190,3909592900726427976,111412285769,696981372966780231897218115857675073884490,1911606726309908463647973577036,3763492480381300689683561156941,162183665868291610893845926274540933455,2228558062140731386156382589270,309521907741522755330183511,309521907741452369405120856,3763492480381354750475570647385,85080571636512317136627024050283909467,257530126738967899341623646,2468265072334999904,3855294611787321697,28558900489820572764194748761084258,301055737060873274921718116,2828570663970148709,3109858921414632362678894268776,2179001770663443881926211047786,2179001770368223919152820293996,3603145811899355501,236611995357473429665866564333782471022,295005647204097169408266624,27941558725207616250558744042065831181271736613596309485270108087199011327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23400922810159367081687473114097289212026275739462501923492655411130657504037407408810315049807662084280299483787760410409889818169232662235916766097097902652777364152284354939004220170452112564708559385212937706384009444064632457181096936480650836006458378534126599035610232668261027758708819715537485254205895843799587665018676817847639429583947738478556248608097058713677321457901662421132482172539555316042850295792554748497952049222401344397741364252571733927632814200391423931361405368791306187855233898235960807083806511159978980204406569171843121322201483870736559010930910075242989973963413354721431181704621901323679463191726202072192427670415937741195491377838305497833561175756127407534389864659086749401502550096371992277533316364308373903261448530933114539860422453563230459226312282479560793406245607892241486314090180094177130312539272509061491268220359060635903066223140031206121445958877506602147301576522386729533677026448163178707296253095908173731061160910927408970573535819733746796691731751973165117041920297125836217141490117107555448850295056153078859640695565810554432966875528852371236693491220759232638714751317298742011239650540983551746300706134996063683949966620387368746236130324564383811769335431906855020223591211348251864036330647364984787520791552940248957958826177667221647362858995954697501337281125090065410512137245399501240026477605931168981753990572812142023838369618162008154929691750640062974745748258087741909941502674440565216514044660188367873599991279305465672042838765870382765703906331566898358007257644531452252802346003815628293220811080165558032725062814804827304046215607634432815660652716551693275918376485475095688338808410063045946595153047687580519044518844437653338265467420348411516269924354738879714394027642760901576696268761286715415435469833254912797474634670362342121794961328467808135902688122620952855266081939324990986110002254793132978612187929998825098671009177365199675605985610690205215298666921038462405557355628740659846990345989176216908173959170920777631356076294160277320700146532933233196624541239538963272452107940628731551712431994476882511317996988059221715164785736225227436979048213756993832644262145777711759855491148411296195940139878764847570684971101669129499795307573538645583007286216016862837783109449610542709197987956563562630953877265736627814631049417351780417898986119951080967329759556647152629874417875573841780943816732569911313918288434311189807153608491818288866751249028145562374080237307921248388923962411935743792139480542684051354047701785955259552452482408705698541406831319396265402814378152814402675392098281927058499393403380873045711179790195619376083172850484012347420785044088182439581037853648576611930307454946636874954543183109251549312453331860724235208661417318918547721316714285308426026058905961103178386315789363743011833268193302224163308018664398780683944481675774163411904908624786660862942237959619933298762600592399841355515131093826775545732611672086848290040338591332226656062719188494890347230165618078685683257281779942924280956648496204991608860099963500262946140762505844744314562113276158647402146996591316047587817381466524157374646027134141937843292687819164573377572630817928864827482176748228131160631198178870094629494407277290061757270181788072918813306062890584451496271961746475946760224619734927849753588264906504670376056435108769756076676592990967652257606106318505236879565733912576912320594132729678860071301518635450179376395936399142134312846810091804639631006240696602743668881780388085160623289025497907699703315890849211367809483176531674832788551136995289719690840402907841967727594256200155153476384437762556913201186980320471144401900270392837869879261743489440126809729017401573400335148235993933044275568688976096658019173232347178375820480998141881701500048096886786)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [757356369348017232982450278648933815048300617081098756,33207976830610420044295,30506893365324092436534248543588886,3783299521305122741461758972440,567352831906332,39195906592,24795162540335207420449,29517817253581004345890,29517817271173190390307,324003336069786156507730468,30108185121534821667365,30108185147923100733990,39846372423455736304168,3711313577287062058,3711348761659150892,3711348765417247278,336089347386791491111817775,26861305980577678692912,31584104822205959606833,31584104822205691007538,340930363327552033328271923,340930363831959589640278580,32173968282603196322357,32174472690159777059382,32174472690159508329015,33649960036470056161848,43388579648772437709370,4143711926126645820,43978947499132458471998,3351060798986621504,4215751927441756738,4215778315720823364,4215778316257694278,120960507810375,129756600832584,402469848453705,411265941475914,398071264023115,411266478346828,402469310534221,411265403556430,27452034198080779260495,33650536567599693697616,33650680691583862575697,3855534333513405011,4143764709665116757,4143782303461773911,48701314078768254816857,4215848693592887899,191337842971228,200134472864349,472847183614558,481643276636767,468448598135392,481643813507681,472846644646498,481642737668707,32174977212080062009956,235322603573861,516832481088102,4215875087778288232,20771713134087215073809799312282219,4486062474086584940,30992789678531565876379095108883053,38223563444901229498992,3763488852275532137509664199281,727881529561715,27747505066844585657975389919941237,27747505070471363116819277444059766,101211411108,111411237541,102284432038,5709469936918560072515004891551619684361605818,5709469946223156062821293514314445933764678333,104429884094,609134273761984,101557443197612856434627265,12488896484581893238355989401732141638922408642,1053715655224404656260171102906525287379524951521137413,4060585995976298829747195679500,37635699906033354150670,92082574096,32027385062549857801013,2416692306082340262381890442038,2466271564641497293737410827127,20771713129250330392972684065051515,4139811735620833014505708589948,4169522296563682141103287571325,3050424501049752422387882791806,2466271564641623431916009689983,419653684047074223209553838654693453721373265296306100997473833867,301058098604371898172445580,2535609513438380746304740889485,301058541002038669656855439,3763492480381030438512956445585,459410703171527897864082323,3763492480381300654490598871956,2069121502376488532259658396730630276780949,393640733709215,49016833681418294042674896696670310372247231029824982048379820,3733781910583041524623104545711,30506893365320402961618717065876400,745383749050159555478813810957275983949677660618396612,19554352559233979247999911381570502,36011990053599193240521,547623098323914,745383748158053465130343045965542476846390947089257421,218002235469401622465695805461166822350,4060598090105047969224826229711,15118200744936184794006106570167854852288032550091091305768848139149348055704184820735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 963716237316436546157904757378647509989662008522215495019245808988468890391495917006043818090267598032688909663422494878454331898157521550295448472778443747822079335635481530053170394197374933748196674133946146990197668267620937144969679999302434600273286943901317982582078721338570509304287170382988702544022753864552503385154217657783632196246971064937398552473877292783976640658480139815751369432490483238059720892080996795409268991955015129965467139237142388069100782454956311049242943178080411762969676028068723787947689637413011673622688740424975130363859485075304184920604321613053385103288280101937608712250414878800268089389715208714283977022681444135398536028913000868456078097707158705621004214110158267458886298850778256322343722665699286196898068584664466295911914623880622934766028028524536108732848571982792023759903487541568877273442523496196283599663700681137146134388056457830134174189912620812108755272164859577334919087880055763722914372574703846269465793611390960269164431660754611526677855956204533169124621843616120000815063081721522948736917471441461286029827616863302121195657079752189882288612103619440505750585535840311239948921531080346416756207235498436240978196586708580332480299259790005702468777973229843785923480498472493213325172077719279833359501621252616125763065296282278323516720691253346763753497621593077750038772611128992123246884576347572398178913106680822227027644331308172730601915301235532349665223701331927046869413375160452684242432389509849574319771255632165265280794301418748054303390901647521440789038177060628063103115072710065268364412384653374207302559740969740233388325911939123314463285386496531947953754384332829978336434965930775498196736895386662350986503241814727545142371148500595523229338596453372937041227644441487435619941743167340676407430856509246035331482226323311075266270129164976531348267454018165326325525892858459010707553411728030754100691645756616657514414673452648081235948783781957400359093599007167045476212586879738276106423554268244334677432461131039815955088308924014935852098096102495641944924677119925583187001234811866174962956698388989297063115885550438273159142045391554534420935695509376057874859664569472494260926481824159266218355861074652247074525939907503851600451960249081434779498737966081761086529131888527329534009048307253686734049162329008262739679035414231319342839296533988680023199086016534143612320137561339430765545766884510893306186497410927631356215213519263115824340906401748600670222965158759312662286355919326077252430226341478672037640993632839291823586915103080477088598829606990415563153423684558840989969152481933824407577475356104238731022380869746481749576036931810173682929467276698005375598545929448882532954510224342470441331326978604500674599470271315749662906239701940732877937947731219255081432181309281951220827609667394976046049053308541662332897069624437425166784406131916777433645580907487610348638504649181677099454627224934856898645285592007785390067525316829709984147566499736624198407259359367899402323131840445432217049729516214731328710844238683673228455836154399853013253331771158119932984941714644527217860189970333298514344097297301240573522563635157413230297744)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3981650504696468568,275160580959274943604685319674409391194,3723982367187467326350918685787,295005647258146966304592998,251482546378110312668206183,2535609513437948295185249834088,272039746142385536235869291,113023685740,3496097431305398786334775841901,468448596137070,2416716486811801317281138250865,2416686261453242209024809800818,36749967902938632197235,278080538119499985328542836,2846466286233031797,94766929014,8608964318364792093695503382267157236914361471,36750256177291491480721,110337496210,383170292220281214672876385393122718106148769381520534,309522645467146318597035217,102821303512,3793203032468739777818262508761,696982703330798930958641621352487905662170,9087618921352024811394728581338334,3109930257630332575125210993887,1709724840527343379986451813412339565073637,22717170354137377332263135847421158,1137534236876143166746162554587711680593435369649476848,102823269618,696982703574227489305465317472948042208500,1388496958548881500465190639003944322733304,121361502024806451666719498071881588207587908478099974077502063476464503177029961008682495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9993558759059845018618063497684251171619812094534027163566662286144979536487852307286527983389390689066718701141077612876406340315122034983307876987880836668314798989897861199364463006944590422914511998403413125718334706240453290319684380721130961556892876294274187823277672461958717405254048859140633249477359345985274222646714338331439816631083643437061448136036685414447022684458850873905551535368552879507808209332076903870996761291131850590363359589339103347830263861986911819201135111563533913257830438653330549455886171730968047690726003890132009905300222354455118320746835204315479325536676283671835353755445669989549169644766429503407816348313679710112816086409632114664149589729966783724044832816841272289054186420404781179088393729870583760551441530638648196028216306224023553527475819673325180114330326041669008972236116538546328238020949669602651972211695607544134517161113035036231171607746915651230421076273493240507909225048947124320572200155205354727768079138669174916718930306471738650291165200221855343161056372547109077540612682718462472001571201128234206500975680506446628396704805144748323144045212717286296643572645318612301859675573905574177768080097344310411745374292527231432723229334795503828547684565951570994212981099997283603521134269895515996449111296752654741219823424749657310932375935047125557382743771736334572938654259159621144257436979821392567082396830812278429232771664912026326402867470700274376360052960829072852702265642796808329393616146665266374844249471785843274981464793509494493124613393134590977969709123953068520231661482751618133678021982221089902935962406353413120282602500224345230146045673107364041150234204981537980583366012111192119237518889242840368046904279455261132952743524873255736599270745872946591410769584442316018181603272741083888742109005147229629823616217991501372683310017816738632622585639785051481393855682187002025820567374158380838058144575032499286362233748290601855588448713365741508198826014744149482714343430043925335217239386323383931563733577689486479526597560419913563074966053744644492953873137391363522156110249272275160041267802436787415201906059538314021967457211526667521545877844250947012868324922882155831333336051789109195182271898226436693723761534655744697368590850437202402681286501799919431443428016455734662934999483998295233642437239213397230828941423435919599452761433591089299868974864997457761957307347259408888262109889090877260453340685681901650331797256543230093817214954054829378934901016194167909401602398009989346328872076200935489255920345791424216644531845734525232952200362829774948456915822408504957807572230039024574841125414008744786947244587370197051393873127332019355195473505003889947562400075242953561619009750535871869199965094112336358131090404239862372554633877280883293332948095661570804627071364917796318347333)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2069121502376488532262019579972065099388443,9679683183549491135212634941420743557280863778,101553901350693110162789928,13737890662200313272906749523541115590641063465,20284846161028591721209543445681753,4219006047621419924979259283034,22717170371062338806881139237852767,3109856503562993133419739551358,987861115283758384816159220931956333818506694743037570,4233764126655846079,637613710826493975226181672955443764653286062159370117,297428516934245611226208134,295010370129103360006690718,20771713134087215127826616226355128,309521907705489559727773625,44196019524696080702415050708506038284023699098228983255865304,13357427280090199861294703049740069438315798201713457280309060768473708833293705222142,13737890662200313272906751589576451846110844927]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10504383027528136556955829740059509282095744580832521695656073851455137699071810528619488507426831725443855376468932456033883016441508914142053855425425808732999806384338707494069608039873132514250948012596171773782897103698824031782217407850536160925871437768744268166430400768119638189159706670682974843382183214091071428308469260998526883417956342721135578585088624425878930912155354509501612396398088806254092420239105567848569533157270918030748522603515458627493447299300184265973682245162642866230784017890521616485398261938405664302377281024355291697001451959630387766279822224712101629699025524863956372992001662009851213617766311431564240063376157747865085952759146619384465356736128912772211547093410083559529669986695378502519388911024635642665047782013885573168243798534862568606498010213822382101004765766574641891531769924355077039685810912257241259484939473503145689913330473733508318167507748956937466978836711170390316736798681848916387011901151957374059995683286897430604711954179395466404516043744232788437336930472986398889948957381255625089495386408740918494430620509562492353214977202827292932526255189192368586565977092883225014546404301668034919692539350252564604157388426412696037202337445264035754556927512213680111034880634488562090503903181314131717873174497000823389454893293938155643666166475972679696561212496291175979882386214174660907377039878561111712867284791317572215527151427378281404922732956050019470940612110278807979582574681279789724854190659404265100436072519007263614082037084514941606331873315272895123886664282209489004306621342370880361276008446012901459522743636480551010194403115162556719657987985422084163195776338429724807788839058216507668987467944102363980460972665357563634796873850654124220440600676729257887593435767066401669370470799205024587190094318780983937317292503492529135948306987277219846975835154656151400889969663426997037842367926079805539863616794663741653411592420727706319518955210294805857658742306260801020571466727554001636645118123633802918806344893107751994667528327438257484671491161301408747228808804252017273177371270400541786992381243489137957920803231525016327681042752392823104197165670491110148669411719138518816074095617684013545728375415704062687359619781465978882602899292447915768763356010865031369273186854259880637454749105600932580686204591764127252150420502468641158648068655593236481502136703417315476313520372977444874577256548844800308588612245008964415907715950631475636259757244758608559807368083722602656258126272015180781334805645706022324993114710542978692809880714747093636941312039040508532953146058294796996774859849356860559817916997863131427031526630896339136433508243059644926102873865684023384601484035274153815573691314186966759210174937451860904378788470935642278924996947973866729851636550656)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [110339332123,101210495004,110874171422,20690533973234595540424794495195167,4110115682525797128192438310944,396610794333890454909751182709382760541062323102427145802550417511,2386957563523451315283724343400,2535609509748563508814213519465,86178109546,696979375635865440794415236090391373355115,890609250474093,102284236914,3249035627183230612608454298498507325063759895203225844362064180091039,2337513710559841927693408278692,658572012045118344520138930444593268063899332226390190,114634299567,26616099857885025227528314921008215474389425930314720435679689818365302991,309522350427347328759077072,20284846161032871924516318848424184,115168024955,101209381244,114632464817,309517775202462680950512051,362053791578520344599798427669115815789780573469441289746475981250,8144432535213107204771142243868661627718238565483792624812203707023409083311443625328590465866239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 421275865595850741310301758914709182608962956460914570719038462044248313248325013497942569584420181186026167810709724194868014327373518225799648929174278873707433123900769206554444521142569220245900031930050766394739215533282637659221053304136466480680173716735981030764615458284529589647100006929181535528776970584902180188818435819998081311741156136262219075648265688106293970451273367204902093126465210308060844707239337551981129582367098694505999428149397312689233012471094248234684819896739154343926170835773875892909768921613155588342220283888981862962969712463051632732704779497042955827775142838624771777727143001185011732924885465876025413591876914329534456441154968711499642468678976291536047640896921607730922679898410273996747195057998790091269855547319059592162549120456821797786238631880106157059671821643708915910668894229347991309199194677620811482527883581748359594689959729357618258009223968743329954122863053037323716460513756558874365630980560088880233764918243316011682428236591848275792390161331220571875855385556145614593079335936674634202259475704757266815704852058612396493057643519341571626517429830670628695534042222795083217230379477857229201682367723328836643242269847608277961871180110444945458542959567027823889406936750234484659425242180405440237055861167076450266141929961855589340378918377874032542831763090055777694049276805353666283988280960894177880864987356547537609579708610386267621370316798240866161313969253408296414603135950695127993279290810878673011746269415025962391215207399402399344825621996524597847244520376897271283008152165708236307996308321185600981894626677526692748804214266872019522055183911414748918988602482955489181326957489116028397827289875963859722945487220353901269196006557962781694580820329918236669776036863175951131472914335197875992041251255750265040251130425901392539485932266561564267384828470766915430768767439694520703174847151957163413631534179423961115678612929089256835986258834170463672547674393805354857077582090598770447583288996850976963040421314928332959464678284419886321350239080659010031321922036422495289730464248922555539009660557594635294158493559960136589530599871031173014422410866764807806776892366481953760321994511080074943630538437288039171282186699693205191388426632981362253521382795328691107314770205283738117496112132817575288552648409907092772210410432687495433685321763802873877481652731755783264773325612791012545732515163650207854790772503939884603924343645047090879039819819473583830171971384095583105684270404323233059694036421956500403720485436018658776422951822642148893550124907108080067619631185299014650503606980651405719824416335334707263598325564935784622538434944093381118054563873649788894413689896067609193037685824803861053077014302355530157589645193031409178000121586947307131302269543140564976312740732211548)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535609512109710710468713060926,37783526058004213340736,85080409416844732296273599627350252101,112486947578,4149729772638447439435330886395,3733781919438559667069225147132,3525797111177821447951516572426,2047223800130499289174286087117821508852497,5909940410886059517152320538693359867679883978180517239654,26616099862829574374350941633049018980717850192272999383313509107309812607,170161711675713076072135289223885757318,33588908374265346747397268000873354,277818063226805817298431785350772956050,3387146614605051960193750604691,20771415992205140432098727211342746,766325604004074834072324627678942909849351924737285035,3249024104633591895738969835443208493479236252162411352248604321979375,4799061406977603544010983635978940195028952969507216684153079368653818,85176102739062456466567065139476514893023629030896343479786495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2428010523116645340895108652045983314734545972691988659751465813072287758789191242587824804490556116079827910703937309120478227742391274960217702819549734456876660382778804291456316507419680311701058301910423287470465753317967875542190895225346349782142695133036259438191154563861571607456429643535828208809405637324895289544080032528933334652774161299296200986880065992749970105529614663418757084622349380733374806888908481188550212011464158217718706084556556114639452464871548673158929209487415248041819920121591853625797346948062953605136687831498737007134029071802291386073377357832786696694225591417536110319852254621534636732095557861453739384565459408827904536016951464737159108315541866025279888820173944055033593929590242203008997415182535663674792232129992206261538260366357685490643588942943170517823188144913695782402873289938104336433580347204661962864325974650896725702283160641964147535925693948523466298007439238403105444922903706858745055190232019710939254553636086764315956581319704508565043230629196480400363326232315077304124388679989072240247571112164430291084828032656551273330603060083580258106133974990610316920785354790506337390484693797392573412342489587445519227378098180720627819676242787138021162552992162501763192029756383812429038647936566544253428356570464099168409850766332497996201228282973261344970228422565704444592312914787237110856123386707024095799351591220098366444622708839708630706390484716355981720239966058055021185541034216689175490810695740140285617602977309761766963175452454387546571874870130216236834906749302103212959647413166688038027725981551042409227709081736312887768636033951149377833313061126764055259147871453642424611320838263071920119143362456363491962012522481615603954043862005388676134964995772620700641770174970697104810598633141916443700019469184346908603971882294752006884137906575537245550003276452661714009745591480123918762361675102895357209261896245730500932928824428465969326009837054625393084523369254620696547694555538984620547487333256829445449475105723210876755876301168011319463732934057389742981577714880586344973376683615338289480784742601049681844994079296340874407205088767065475271172416531943332491648241561412746814208058779447571313132060859791245796010500427232842386104501525332081026469779732040412199123335742063703352532482149379683421814507533751260161603998687595157819206600170329996926348270429800665283780179397760972910633221805429213607925250408463957626300668280649031313741140981916655035745383878940214106667464672930679817254077879998446120600317178542934612435290177286824284293659109259201652930231477386622675701172748256072274624313802539950321640550731860768713582312328827785317043027893464317910140902195551880392475657551919026631616188596386012645086265937262823553)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [101211872348,20771693319789193640304440762834153,5909940405039562193543322940854059704006935787263205383414,26947666773497544624622674565811385293131228275274094630654096073386695944,2535592584787088904005767175433,261155133526665655663467786,50021856567974881389035384250493786733036680631506919381081437,50021856591931816228163544885688588510921991889706965625544051,237277583079404843588110059891242179981,113021459854,102284041615,696981373615926288814909220071280999538069,309522350427347328489659798,3783299521305122741461758975383,3783298311640982981925327019416,50021856576966039461895099003282855823907253768430216385469906,123848300502519939930458887691575663838328138766577110624703634323478944025332081606270463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 387143214690749626036047378571669169067464983715623167032756003310470662165135493125692445490700376409365098348287876341676948267017778626502772824479523381551679466737546399929958890827763409529715765075776030809490861026757746943577610992280271313927287372375402340713665940419979012877357640085185109432596699095145655564331646428319418297531633406103991498239414233681596107771528294921698597819270338210825839571347627928414294267835345815709046581803094362775178943663745255785409277805252945597973191150521627216792688259512918844169962773931912503535271076530126976996360165492678851861641781841027871429785129032100393092670039356182049753471507095630479095554812120258509038015516541547844348836526758736757917344608250791015547497763661234654557950761387697425324438233929032764086976408926836301466393325260729000402888304028955502594334317513414634812059450251564774455312351214402868165717038231853034380297208178994852682741681764000016301115901088834793381150931365307559775094894415033144718958125134203543578901656615854752234130752951144761581975807738344328823222664955348706891246922715108968003617069873692322119552436170464948409055214851364787990071596339523684149962057805584411939295477490081699212894240587664967602404631568522424435444718978404262138444893730440315030369321065249748224336035317005971486454881741516609387603759563697739733546222336556520156410190191301921873726308456293195554806060029481409234512271376399384048921957114354898278591238317555002966969441900894852436346781344491196447147881233462136159100304166128861652091774979773977514061099592353801808310503765154466990535609744978188409613571532552430396287224221068552438561099542596020386826398432054329893408365429340790461241483877524853547725751614983656196552542780367375520248757660635917971509068535120776131463604725376469961232450448791665119561275863099722296821213668898796916490074299980988050751407806239744634466939325591502301852243166570869176739442309507360295968406847048766837162854418805539749743386422420566756145569816756325252061956631239436551760907196212918216112343250737918149156617769350839467612273554739473497638533887008398987244647729114331940836132110440779361390619816642881411036164609597102650548243593864324479498036308077060615215631690370252350149705842956434422538037800894170811877507690557925791598767027290854842634454055184636674427811391515625379534637606993355682874214452699104908652542048916975866470321882024562923730420166457066696074811565056410224895018466058847948444266616368916293000347949171804001375374646593860238455762504889789135449245165661702576897621953425058036084135172558061848971919425045468036851219375532208160084494159649423375717287822036482387131623100442512516313858027550294512093736699814597314618067260)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2047375331797450693488095628601432407678478,2416724951801295813707712208401,111949291026,696978713942792046971073328147257774087820,2900663432448319118,233964330687431858985564340726730333842,77831965416836973099826149154964889730082245516947,301054408931359562184466068,1785945435263309837466267668918462792867486,3477194569871138463,298635670749404501880970912,233956541588431926896805751359567568549,302259202013680962824380070,308312096280054001072414377,2139403405146746744934171713196,3289488712828334049208834997239720298450714542915743618954102317850293,301051014243997462827769526,31732021037371931008696,36750112053307322605242,308312834257920928134241980,30506001942105612290022095569297085,301051014243997454774673086,28272909954656745228777516976565249643100051106674534506717006986044055238,110876401351,82955902664,113022508747,91545837260,309522645737434884141358797,3909566521305734862,3909566521306521295,94768897744,3477185772704636625,4558164037853519570,2535607095586705378292838964947,2505892906979944852955986403028,86177914581,115169992406,111948766938,101211348699,309521021829358088429117148,111946931933,20528264756611389824956225522441955,279293744178296237845061349,2505885650621626557101383458535,2505882025614262411804075499240,111947718377,115708042986,116243078891,4288379048182891887775764717292,3441099793833467630,543216461881071,268413411801764561581711088,268413411711560621195206385,305890702523649436389351154,413470488450011326327758581,3783299521305050677269577539318,538817878433527,2139417920077911419181570367226,2139414284149948771611616124667,309522645665377284733542140,538809288498941,3367343204000553657863777165055,4053725690921361152,4053699314453061378,1225163413347464398971616966073839002459917,2139419128709628192471013138192,3733769825604958437173826887441,3367337156567550485514051788563,2505891693922505007149987012373,3356868820584547154628046405893677500394949290154192264693567191654184,2466237717226872897385677889324,642530211840993306454961979872010243284783,152878096391655033524834200723002761009,4053699299420675890,924967223257282963825217566537584527335982922650492736,309521760167592162865585986,2828601454055202627,2079929089491877701312470163270,13738402495404286789200062148796603257789751113,26043881727981985266321210938629968,3060342529211794655077980970833,393664624467794,372358007887384040822153044,411048357058066173695500118,2047372673909416101696358834950747172675417,27585225974511820179247453560250202,9817835170175732827109433073606492,8609094984131907308454216425767499300405387107,115170385764,3981650504697388901,3723869932510838033847187840871,15744968640374217482894302666854972003862585202,84567302003,3060335275214119078536250466164,4053699299419365237,110873255798,2822616937747872391401367609208,43391765781041312338456198232527255566855439065396048174915467,305885389230775280165592973,3733781915305984538622387298190,5296942208059664631142525230886770244399592139269375762333,18554916981897254793004451798469615983517802398,309521760131528172884664223,2466271568035752169513573982113,85078462236196931347891602451451223974,4120019207563023184390914056103,33588541916203553834712629387075500,9655298583894582734454872869576623,547622561390512,85078462236202976420017857306657693617,85080733895791564201593695254730121138,30505942512520507606339600282034099,20203716492392019095966614821052344,4053730104537194425,388074043542374220093333434,2525703575124884535462131933115,36601799413621196595133,295009779743183624014012350,102285090751,85080734143383198393100473984323559364,116241768389,3377206820907361338047855206343,37340551996459176796105,4269795122701574091,308309292032646041167405005,393664624664526,2079920626715974224237244030929,20771713123204816301605542233120723,2139417920078073660926666219477,17526111601279579430322238547599319,85075865770822368599975559560033869784,4110115690790947402684741459930,268405146561409287078223835,327668424646621,85080409288095339661941498308821917664,111409930209,80425352865410923026498103261363052516,309522350427347328490184677,305885979526554850129715174,58492928645972421558100986090490568680,2535602258555117275268959969257,30505982130228542017157719531495404,3783299521305176830838654836717,455773889440793453876879342,3050424504443899282153278152687,658851136975565636971691910924628455464955,3525793482629349026009961340924,116242685949,2466237715898202841750119161855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1756338661735195567740524749058795225907571595938550272437191463525571370859874960856634923440632910119262097399616046149852338727743744503600315721988103678865488949277471264321990296244956330336104156327180099405817107706877414882624600486804299667653298536507742408137136173654645526577747187988956592465243451972695249582600022690505416233662725009226651959016137643622630268280354047643986532197502004723983509374530623289442001375786606401628305427840649705027178584288800560442760438467699267835657436988629074030978364674661964614796901224664834475708787646458486028807731441830109760398260701284191056266910783825837765947426399026446569685496552905369641442643006886880999546306216651965286129246034888444699736894469606460632830224947182165753953145782949930300571915874846700595775214960016225164526409919732880775617659116677230660594703609701607109309076921906757728379471857078948008934443325086203741134664480061867776844792606669918899330062795648244908140999308786531825045850070593513391714112052796355755973665299450980115240431680447193692049069680204476828598244671338614947512471386825749004454202545144005406587289572468469497294838738879410727333492172154892243484513903127482861612027150893682235305031455163775364779144917718315310198664518374454900328970732387653322404291433326077386988948263354998226686002320316451201080746311388136483915261157800419677254588513240464091547360812488520166681847744594327277169567615432923354583021451637134067983401163451085671833223810308788643702653414993084223738095105435946279011084220377186029979654334505827124148686875337669161321084817069961276661423548234044524215836703704818322974303091115109024422160665500833955614092292322425478673264164080882126375988647277862823668208050943680560493222258553520329237294480783147437000994582877335043381204057513010753969446459316578238657144054596450176592663231552049725733380656720913342383506700799960967253209823391275505925250673783922961516923396542750303064146310611312718654745718338631429547603148418171391903176772515833431305542948721050685293315112814993095466025028633112972039088828741419277607279991968981728587856702821414456847334596812978967243650983284067374461861215616043340455802538707517046774489241058388494077706071178756458613503003674094945230543212792541254037697889103717219940421099372312131196618914881211005355925717542367563630283189992371770501568903749755040158761079380407952128978288115415816193784175447174687022740564425483410870292465858564217791104977599440305869686925268850413132129646096989378309456148413193720364495691774795751853279847561533318358053157376087280505038880161563073390690714853328711156615232216360634863236206413806256573564096337219516567604118014845532994326289008828975128246835203517625282060798604205652606339121940518867709648040203350836838288387324576890790442632064914564894621711755730897102598037968932399205241886074375870865144706261841891270439078258705450998801152213456334599875772398283335122156073498153785855145637542259565827755707609966697670027004481583715444776203787689346236036965204362581507157031368851943855034970032772254040277569563212126676732958094476152694058849875420010602207280019204735259015735961823644903082929678867937260502253604)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [113020542976,2505892906979944852955986403329,301051014117843888650166275,229719520333741153487626244,77050191879,2783002856490740222604595634184,166173702545806718897714114393339371542,308313424553731295431008280,18256308063624137442074996703797283,2505891698054791874441326796836,115168157733,3763492480381408725488492257319,2535602259293131225977212674088,2466273990020489103136084238377,3733733552221550857218802982954,696978715159736631650144885105955707691051,295010370147111160102133804,2505891698350282099383929151533,35569466286038946717743,2188929472002876404135522213937,28558900526089675608296515823444018,28558890615315806407566541582213171,15254194488525728526929091183091765,2535573241236033216411201970230,2228558066273594718585722773559,2228558066273594791161811705914,4070614040667678711781740519485,37783417958417406107711,1203380024952541197647945583918601238224965,80426164181598483535150519161618833481,42185973751597887160077751101282834089289264968882945262231626,50021243560770665339327199755855700593182809529524606902870096,86177194065,20771544739177414800245473228103764,2466248598445738116050577989718,4630248034129551447,3855518929074495578,1176158104351267937225403544191090550906974,43392476921829632833875131566439075205292442763277118508507233,3367302095947641991225313730659,6106135773694638875504178894943258683233354568034064932973,370281917996879651430370842960261426566619325737771203353735995520,128285431239443295781565647435125497990,3723878398533872664338930376839,3723982367187467326339911819400,22717170371062338806881139238248585,4017683700299800714,3260977809439727760,78433863750121253229365445259921334417,80427868003075456252084547428352139410,2139420337929586730020476231827,309521760131561166825889941,2505891698054629703074910249114,115708174491,261158970269176840963727516,2060181287704392399250813886623,558584391508128,3763492480381354750471275684001,2535573240645719407059767664802,305894982168248144163709092,229723652836803212342010021,2228553230421985696149980946602,696981374102783336584288512231770889920684,2466248598445701970702373593261,2505848169197843091267099697327,538817876074672,4630261234711535793,3405119383649788082,14686049306118177408229581032956084,3050432971794649077610860650677,696978712888096815043700384670390925533366,3387150241382492785279350120631,4486062470865821880,551988664082618,3387186512698874105117072892091,305886717450398385488666813,30505942510100442195689713325318335,3405132584231772352,2505862676308110854167966261442,301054408372735060392059192,2047364698541441415170712255066095569477946,205376111140952779020607747143664017728,43391079190109909200628034233791588103977469923999000912109917,35274390528624593084766,195420465243364511543771608662612892722986689790786350757599346821404771393904,85080409565408419409273415886410097009,243022574271912132051640695,3723878398533872664343494795640,137391190420599654524171460926016194129685206802813,149555675637343867218898176021951422850,3723869935315049426208776003972,85080409565408419114035370538346455436,195420465243364511543771608656401376932633913151576746742338086361568693625297,10036511496777868567400359551052592476600803805,673538885071745976042430540937029080466568558887313903,4120019211105194383101298778611,3763604910925408868345191473652,2535592584787124932802786140661,4129922732009773215860739908087,3773395996563116707419159273976,696981374102783342633197795423546388783609,276875892503038181134443002,152379966749810827114994022398941781764156842189311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19654157349247696875407365203719805744218432585363631686198533955814293553892381831880453451771977528581062116252884488296543207522228752457031872147327983407251641895172366701061534028224320129412034273484522682368928292879793202975976453338339172058098303579809485203832774483231547134933619564475879642231111786043276630826407017339039449644959373912653864338505978104200388400263225336485323839779944607893110628301820144466729023669107516812070788312799938843170800287619276543053435833482736944514812326021800949896939067984745685025835592743474534706614596358782180544613856975501136764834229260319990712036022548006019086427547798231122656619769740298162061844148883925051944767169026001562689400580064859555549283029091469553505861557787826433910071613090792774617918117080616051476506934685316090998457372258541046893183160715949205287438488851672031764330596934608016106944334207273851178371530091373917755315516595931701111633959827393549498798606501809204305161864426214401278915779083702065205413856793818529314870944480720307490679366274248862373192419646355927359013483161423137564573417465780839465552496813409833678082096149957327766728713303882217018449329509302670635503851181431923780692040296734578441260794960119587510607275440683908151035843148165077331800308282732846384399436204419583882564230102028983065021120576016912007742952819701893386494002762584219686523937752695365621900215511257822720234587721761827910849539626379269686060912890455565240456562927499199051351780020498593405130067539796649856115112509198628543477976679858192930838471381171308146330894141160685446182634914455184124551434296856702094556223229108579106188852981060885506685091911335178194224316787401823925053160973016731353519631555564654924719343184039748436934105421329723384536798369819182777496849735739675066579384595429688975561168431224792431844536703966404276306605112910544899815993745181576559404313204815763223726022401770305865233432894192815203973515605089306275773682242875366103385180121112282803182342428924690354235189542457337123756196121890519761378916999789869815906915477048208093320534019254400655254942446162601941603596048037369975738391234508883722828717058814295744980735990993806639079205368536016648219178319164014189132058714938597112042941543501705749802282350814200152803754681578859801769337393947898009982189482348284722119255977103627842784567028321627447519297524832264395350176081592572809199659849100693550103956162601573029282353044501597598720521104014809633010922467423157638312661217472383318340528031862738597212667468336318598152558011109052617773552440941475341320203777188969583919882727084532407485125073779517470343227796934827428369979616573250474610703083096364741397990231130835835958605156342148019435843342826098403023497905851580964637490793411698826057753628162320616739174685044897755277732036967721706599848014268620801433068003220176430200155853387176273017868055801808201355179963741348145783438906187375365754788996327451399211786558124055740339376128397965452982482147630492919155794585336591030127965227751313798297363196961788980037294643770638185219365209436493054750)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [355467755513681389027208949583482586013634065024974984619822850879,11062394778565036960462012813493161023825814343,19960169131705718057456368527975243,85080409585204574687299987454724547408,85080409585204574687299987454724547413,370281917432846443411709653352695685804585948926680481894853387143,45200429401053469054941723398939210143882850101267903709356955,272040188053505202720514976,203564636778422787799794986618735630112453329007830136925209757782418626094035,3033349472028859597446867261227004595536211401561787774063028407509989,111910842800697374626748404797899249586711994648071224364487425314466795777072132578780159]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11801404123611402676950561855162781149468088968659924370589404527255101068337888317322167364219332266011963692970203480263734064796090641919474942211987143428357259646686233271249789200683830648212346298539330766106565652278314522742505505982715448323772617511767427264342779100607498337515312357672596346352105337913765344106895561800423848325829716105709207332957561183249805232819878036591646041117632086785935278666146991105760966662871529405395028453276874724231922854368101953437503699493539407376320580266981128428227506853132059670759481165817947596725092355021088294330675188251852302660855429924827162893303068022330491121823693821576285821364220290309023485912395877366954021891601586801631726233225045262456218860487828362156579576324865054078924290386553777183468474806661676773444957121378536387945206626385985531563938336766006084771834231231111197067265987542579153389824948270201971154075543708294299120895869204061473747385335950995302107985743222969898100499262155642957982477946282953096582797381541929015817682235220284008564107392018681981604878217913123731756026672474862691794477984909042321572809907525641133017546646114421199550543903731615967536658671562246846743919597281682463843766366820872494934839979683703219750641878288150790202091765868542634357243528017177893296013146275684410448133475531150646369607482682951490580646402603796433234464016657705068627486765136431274149338023180809874702437616056192513387297046431609938333977603682663432088764228125719135894428215572371174793452331327212172891842662918672298416200674509690284324393021463536111919072706485567723630354316394388572259992657031395434752038467282768161303033349758818371710596152102053264815520791758515439268728300551758947598671779326183655390931125942660555800313101625952997149088927548627752366728760650823652347008004895732670952615367013535950931413031004516846831597527158704120045442688792114992265863802873473113350209796319689206222075514411881521193912346045126517845685234588913700198344999426899765773132609118405219429421496181154149724586577776218657306393563228381541091414819031436267728002006757097888760706692990343699347732413299120927734154129167609204231315219413900741331401299542840330943932935228107410181864335529348144049092411400758014291715478173821625546098726858794628855809568087082863528734147030318615608987419795563492983582154609003857935989270489140396733598821863401414892741021000113147409612551597030587436415387802815745168875981799524829514507388468637984316159911406508778197150032422032378239843803038452456547119957415797543545473862912216328057157484496947637251190185391118112668425019035356523673455935780164907825603154774673017665898087339431239956927245188872635711956491690708732946591649421330093437)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [261158970233148043407828034,85080409377237906365162722457415197765,464033369695325,3405119387944756503,32470161110855148250393,3367343204000643734258934490395,355459720627228825827649880969380485086847219637060685151902803323,103776251315868329384338292603204359471398482748797,6106108829813286129246451903668719293266917748903699424663,3367308140872104142332653872537,33945288105427861022134,3525793482629348993020049106359,1938453072505084509250413354152988680791480,3783299521305050677263940036025,37430338235093593636375606803780795624948807382045207446210485900230998071879694968383528289027900729978614097407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 244639914502054757202619372417878351019631204361498537961906886376228716998151230847958375134358309686697505585332056807242710118905811385793493263298575080566885102172777007402248752520552913189915934211254178629310702320275413919635653890214140357024546870928831973758848683327761552292832148968412012172921763306155484124145043344530826561907442981602320461835460379201135157503407281227942389554328782232522967353176021951688858519416003149515816780633536750388840406528517007702401706297823361602552695372909582050982773556941208635801510213546295351716825399701468411603551938760701796457997016581914179466782826535139614686783649864871869690554604458925750045418833373405771917108197237464785991203943333317588393739779237904638821896102803103930119866234108903677694662572061683706681312223720597165348050888961325475202358237465812548392967993328117423710938642856981764433787546349261874355766200550215836289785743696053959131041591942027858731400801200072373637945853766147971418143880746460988040971754455292118334015125544587423213275074386702856381179798193660253428316644588963395162471989946689809051944171177533835598214168351465789507521738850750841506409849872814002631884505364558234695834796088615722358238004677553518576708912272404072941177201403601295202491829036308540809860787086759999953445127164907544409853300223906524854281958846776905827489740921405697634349426185359776273363945181859456611978455361024311204150625165614266095641787805993439310361390132574271865704542866744429020554219245665875239628220256728235352073196748742304112311801730112151237574322701829683716099797611393903804517820331415058028275574408991237312477754359013394495037197371213594145045075896097428097801949148398408964576940085044514781627636374351394828763490042645689087531266223646490073934901680651344802349936859926328024540189756734842410325496752519162997199447600400492210712396379421407717714050648169585724799142860014118852823618544347145607522931367361718650208395587989292006091230770257778029751542695910406795334709633369749791399173832428862515358671888911291019039151903318968335555303519833243344614220648989360460151091950244515122982284313418685887509865899162373947179809852044302359879634829261161153588369112279159238759701062852512739694733669489429410107792468822105928767386285222825137631365013247995897285886871861617766368659339626560240157343124388731796644266307769535152335223395552172845237787412384493602005268159598683342313943003005187627400903324043287680354061367787225297007533490728338345943440118982634154292494954214453384239354615236713516621499617695671501751833900890361373060588792471157897190226571729518455502169524493406878183480278049657820710868340603568051587725686343448509939936414636733503902164107721212667370511492735445750327251278907521)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2912005017204536481616814174106305458603817392542129993552329739249164,461828554846755164491032077,23192024779324015594056168806965617531289595330313084171482414683605083679,85075865770822368599975559560033871392,305894982708768070848751137,3060342538067312797524101572130,253902021222753659859346983,253902021312825652406756904,3763492480380868238557358761514,17931789507548154728430298143434284,464033369761342,261150115777978264850507328,2911926032383183297129669382257306921151642245274753459050341692778242,227301668694507496554768152,2911991853168077911968476934352844999799777530655204924913422950377287,2911978689131619342320139694599384540995737668768279856274516161505145,3356868826008085659630987143568383320161359295488824123092035961104269,16949922188047217948074878024024687517584205713,557755503581364761254014273431476648710150713579506423279463553872499350885840431775007835352291529107450,4438568088181054639964922491688905918191815829524576872447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 757562838193734414676867467635082202779445707562531683359687975161426105111399177817000555469216757004140393063694650832292850995064183208309835317161543458727416648655119967261087407333417254460148565615842310188050979063552162096747749435267247942909413156196205639482414431769190889284555088930048068866332596303902555877259331077803530067129023005194655159545746522307718285548679532001169699896665846180376241418073846014985909019769680138112881238481433406991194825657348020174787999354078899527055210293637251177820484162347872487637066173871721911801808207413456963203085185731635697047087823905150315508060865095862479016735038100126886535361708686571227385510394201149113817511855634405861887753996193493370332241457989041126560361167438240368658395991540997350315976245328992126479429703712351452053079942945815669718284089113764200598672196175357034979234875579928343750062755860448055480898920483209774130960764335301818290333756193805930294946661342246577410243744817981884398394030185197876064900825073374348385158484003042167164873528243048910898455882794028253337363684149491558771609997079699086125293633075880679950376373426032639051485762441436021913860631105424318074390525586164688909885845980654637547510320288703966352646355738818144828706965389500458213477695379009800692567878408646091357491438276903916159743323499294927231230186860151356005450885414503011150977555253490492373295191104395520995447306536336330725730048294481029460438190980566807341709465700249209537504823321589661250415139249847612985420491810572890321828154067806327137852204874796395243015643694535081633348637805510668275468228919031445042100192945575611534209913189699225690323058203696493703013394368016559142036868929749482038019697954715523997645703153906927606630739021591849452078923375328555920817818103723914466573199300302872165870186316522750741210200719912845332805636802909003805331651602683073875869835229287489214662956845884511180575809905512288611878751872869715920864368175848553658054394310473815512522444243529679142969972389535617138553522510859777143975014083864981051996195522929938444177763719677722417330992775095685575107231643403511542221764098140750360816230113816503364632493727687489683991847598127994910957060882686785863609603466628665466713492015839907733109081641366869216585467454736984049390062673714026790023193755868988123679773602164372829744154808270882574010282461880603777918172866556104071224832255532666319997827169868622494492606218786498716471798971399484076909311393829661895222933752600660232297268745545076602184498637659935213085645590304750205023078074372827894301790299047217971979221636862893927569473440972716058928165702495460281926115774434746325727771586806287298074313781927975227847833443512303093044169082010131313170814285870484652584078333)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [43391079178125229908292898573929658208381254964210198034688107,412252559934666803587459186,3773395991840173693419876526326,305890112173789270858410256,253902021276796855387793681,2178967920740494672309856381202,3367337155829698736959615805883,25962742186043669686324902279260604,2228553227175755047148752349630,20528215254728656816774550814501315,261159413819881673613486533,213350911158652800849216742856032135630,115706931663,49820376134611626652459485568946848429350735622419329231006160,4630248007016655313,43391079190097851321307655279854244357993045461231597426747861,43391079079347082515748506589657097522731541893483931755522519,3377240671420984715371491240410,1845458155434537792112499374106221342165081507236815561911099163100459998227114476,1845465394097181301134604772144777680327093836775986818521740959851653737795430907,939927518188312754177778440899317782220409310699923967]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 133561283444631852808330195698863926006819334571986892067778785604919888826344361024600779794910180804707044464068664426606675441800944586226719034204712916340443306705839601349706510669407459116865044325368821781719784750469724972174134075927333699064970338059670984197573358631461998375278219201933636123852185878830809374106898003249099357500566849034148358883842099775398255276199536732500468859774727375958622597950740761404230081404845936697706017449159116081811522449077366053544117496451224536340211926857875061092615965864006908247832442555809253323759721718276610669224674430261263410009570913960017258287502131014072862026630052423045964738321958968758323819466278732383540989349939637447851752847807383398447593208219300515043991651861969000923543212925846381836692056835083686091042424358523089649080902423458997028265185490357345759971948888685104150508200614882287595033060810915244163958313221624636443775297332455483133558870878109255058384183328184860574753357085509702054395943463307434220802894438885810333182870472382033296524613188256841610604859382860435950995789538095731427856468502154838206409488127857543412635496392875609696001878518407302721477697170543801797781952647242190769064112097226666900798221816873021703106825145604421104124528673596001548006101911157115368436165623869661664439080987255490992759620339693130130729872571170227839304905101565405501278622500946458982255299579899319891500213348323801981198595937870033153864383882335407206087979617917508940856841200184053733661193224122982024905144937418144425529142286267208748363630870164687778793421070807377828586891286716023228325515240555043844469767862966019007101342344446557580616432329168320599523108045189029370393254689963414957605198007835686028663646974830491651172824382119516345837746102576735634799293245549392445383860983139514477758514159123052206216821296368854392507433066859281922371046448109669317025793309432228591811159013465030822024310632310128624018449309803196381570408118148375195719854035145510242453177577654499698844487730881433868306629371382646189110805382129566296183031808779876186021671526028435582968413450040670790762500283514049977971261838316044269029487418533556595105910684271747571871066012994938934114365159392802694646807571477973449927962794450517578984720416211534060412002490331262774384681595800171413887134739728406060680878032654005829947304085587689522689064033514712968388964384566811386067629155923424684408794629603352319799259571302442260755197149462496226244910721200755489747232132303812283142717408683650580602386707764539381448529430247709115869249465091695106356254334321154436046850250314994816379765393635384678818089638426214709652384332355736178033776961076376629684484605208479226210676047366669039556664835994199333162901219198142847579619449039400524472531678981295011252195138698719159551200)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [165506411458017094789034281427580103247,30992789678532008598214867193670224,29517763210385475906226,301050276302176912354683572,80427705743796209186721612236208450229,3179184782133857213492353772214,4630230441943575246,15745023091536398202709564798879574753651927766,2525669720921750189614031710935,3733767407458171298338079648472,1377625204962054981138424988636404317825761,8609116764865172951459555762766826943852718825,3981527350535793390,146892432085930503468685570847589280505,896403263792242295716260869748078694392760895087332674754296801633581507245023953584671894285,268414002115584923433708302,94768245519,696962762638974782829834699979537490389777,5709649634588562268607797672161985380414728982,4630261228268694295,646577463736341633137293258155243061821632707196791576,102823144217,168167706273830821572112055185643940639,80757600544266084901756893431337685036722810923815,745374613549556815955937731243241080635645791698955058,85080734143377154207030551772196121397,305894244658814945802496823,2535592586410618537690994748216,3733767402735228284338795326266,4238846938763663436497638009659,3377240671421092814961251068734,276875892503018377040210752,2069121502376488532259658396730630276262721,22717170368644487167638683527588675,3723878398533908695342758243140,308313424697861878548540229,309522645521213707139394375,2535607095586705494855033203545,93181479509729049178355099539344261344883146501036,309521317409670403855231917,2069142770024421090913625362110526580730798,275160580959274943605189786606227827632,3367456857047807555323187473335,85080734133502650473727616095751121850,27666474501114692461457323891502018,3369037809536084931,9817686608908242480069699531582408,20528274693987530789730627412208588,295011108088938316237155278,309518217924320462598319056,170161711527160271948743985524848077779,3909592909584804820,3733781910583041524623104551893,85080409446555291025315261403993484246,24989127030200700483504968248896472,152007544974743516958309778583180425947716474678239,32470161148255189773281,37783490024808610933731,4053593749522492388,4053593714894318565,4486128434318420967,3763492480381300687475947514857,30830500685096632955806379701873643,295011108088938300935810033,25475914766627096899847910121712626,208709485307637860243042913880676150263,16771385549389606205713556529441638531110546426,696981374021683408729886701797839614028799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 32667922286103544059377504631452205113903417152995571872176919237201670900253274267458881295291297550561943575132525665169072633418674638528798398768946461827262127794780183726255792306562453118578010662145944387037858604478566524080364264661962026815571542107964449561868565256049349450682423752301739915142458933966571264811459064986137621553219011781402488888171263563083096153942852542425021384245670209528702389081106566968559365468306008186668832385687188245248401437802701610568542678027369042095329435239094942629297245580547033730137147580944599639296415293216541474610442435834896699934147306019288435130727806949640983012058799129662232062158227210897854717068892388615613395803452439776919929573089843233779845120898777039298856826663710619907751871353175353114955858017651520415369303784543749415229544640324537077309589525476190193363178397702383150319565289206285805129803730269624832992736437503909452516761986062858837114471802355447770794654086458207595971730988474755079350437830007472592866498579963732048799412666219145840775289045632749110813726598265580481675638105260461223948537924220663429100824722940011786787683114099746028577603621126829146117205781744886592516341887348598703348635931526137471022641977220937620268530520223681988725104444789798014916746290513627299359460133738141024923190434950232235451405684152402795946922937850951537209965695741921838725642167934396475025187196254722071149486828489123301884440908712956732211407120271139123597620303609862231684924383903723199688738121303832645715090561776333019903906816690614292125953463747860996642828207104391540775369337079233910114280140072664695866871786537024028907116877221769320698123320942962754371183465860792231636933043585890749808362234675778375926216475592686453745615228110587307031754915900112910225000513463081956323316840611338382836574959795095347505809740237185503153401319895059061515784787583322703982323783181189282005212053798607052380673584325598019635857280295569000204812005873114132989387462476378192488260009892134045218277405414009713644587141712065081453643835704234674066384055549983082786304411354449913002164332698426643046138199434039995918492731451403574920073291028518928283894088694723798607729010912964671473557531795477199068579391312174161345285034224530502777240509849430764950338578273637829955682927628901663666781673650109713969548067821170092079864602521211108862463692748487771788254906854758746993722016124758841184553173992617789717983442036165668519612837418161199518810478404707598928442852622394294189125646320107111766013774874202745633226863971132135117025916073396860703132600108290971603688967855103028978136999192237446481065435037087821146065684168613749447805223234559089186822065837649410533575795384428079564326680046266947720058839003963929455129941094607766073548824476123708547219939482391405563799047663395196571994803044464559104558553031395944830108496440226831814097688530657390097311465620119722935870178907735469747324066320)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [9318321265368873911149021615724841558600435135439221468170,30992789678531565876357098164431883,2387020436816935488611519835149,257530865419563517665389594,291385068013400438760287259,680645826567217257420647813165535294663713,2535609509748473419240485956643,3367337155829698741366789123108,37635573774458804382758,162184477164676966329528653120705014824,281708053610262798514531383,251480184870609704674929723,37635663831053085715516,227318677565578017557153854616320650306,302259497341747723753040963,305893801954709855540522156,301058541002001273374518526,3179184777706134175467579649279,35274444571820121533696,37340191303813672119556,82955775237,58490900147502390790198005455852809479,23041728506161468258095874416717064,696975387951878086046353748768245974445396,51227354412163313617621936980522529837865708623957286080392597,8609127665863885164719243966796142371498765725,102822358430,128159419940173977735015841,15165884363526664913933218418854405305583414693,3367308141019678125708655865254,114096778663,2436534410725430145578361466280,28558890615315806407443396011273641,105503632810,864220971412907,3729330174547209645,50825227534324406041766213584077002484013872057730614220467641,472846642589114,225993748123297664182642430146966597053,4269801720039976383,4558164054496521664,4486062439458418113,416360263961308282165188908591545968247452879497728583144604872153,2773168248785530329362929954266,22717170354137377332263135310556635,186110175648617515027247293419416595935,33588581533914097254983533853289956,1524614557614944906539621125509312399683046,272036794086558495714749930,3050406367162404153155515985387,1393964741804221002479084519859043618008558,696978715322035523773821349377396588555762,115706867187,3050424506805154581182138691060,12489468230074614684549103394635017948674797045,3387157494051966750919270116854,3152895787706756600,13738620298054461313885115237059477290586091005,3060334074257869426083951685119]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14996948809748273773862922482402907453486251729564677268582054677420601700789061917782883433180783651197856715924043124363014919873982247005577814688215217758285434476217984403341181459308112890190459993424373409399048472904151707386572490652550062522132910844022771295713299439708149205009573261289320134356692734507850459622220251207543875449383795697275716628324352413131489630405264284037366095502989940428684277982781433316700154852797315080617277435870563858096044069543072129584710440858592200890395575209686602899596139612321084761305312337956727321580860203532331062129628203920322981116856327388024329959598228869381344089309193275438346096492433385652707791056651688582301814834475016201888061610808137002578184912451323149568314085980551701511090993141250092591068718336980069245026239378790819346895496058351445372085502766993962188897753392600472995799851556673622979013085836417224464383567435899378445534860420860510540700825070059138771571848329584083801842416685427139576485167352635200091707576164905774946978776412200439097220379057791823941702855446421379398829025854203086215889784724748206840888176535159926086562348667472647274920552710952104861228938434467708754457785350179290893739355287679619776532602772544789515341130022453749438999242608065517279323296427634064503255595608515107725239127267785270875280105652571537832766278267619653342597961509187441003647604097502740373740104282471647465520597989242086191837916722678912802745663259472301060305429603041223158436191614650427708091461185377588524449948519223900171145105307090740504309136716236836792094824166499451749822437018915983498066582409036039870609894251353143020207762575875880026557028651299407945710360336901425576408367506640419568915441321492606807464623881175726617563823043767523954061977379746353180478412556840933568426805487544198279840481538209333444852104173341502453644844640993255850032074700763251041015559662649471195894520384834768118006557363783519201759357153231482118443423345622651219685616732749239761799168632207999261245335857868045098289505535127734611333644392125433960341523957576294304425837906686661999944739328882441884433628233320250415683921732544471560672886310998107397745427808763858117922348318205192210356403311808984456689863898499692681502673743496928683706775913119293244429713860160711925088486173743391598193108234860439506288467181443213528622439259250528378251811642656439520284838787578468770687740048792224396334239834237388633303445861825835117696377044212606551575575434883888695118540003843180762586661898564220081300928399008522172684203864625264070943985580424639189927683103073161236587113380159684999273596233577869030702961803754045144673837175203241519743217783626730577983394860617206718871797182187543167561117868077624334097383987819210979445555350321035624365067470908806797064813784791325262249761103161236034578026918297604244195641055883750302921464960008498660241385311286788943580480562546352406596124156148859760223069539759279390073369045654509662903901319528504361526)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [302259497341747719458074245,58441194949686898077434,512428528086783,46773717415497865997893809079955547247503487938313,472846644162314,163513948826715592325604758328233832206,2535609513438380744113234325266,35274372424054317788947,35274372443847674572564,92450549724256845901901606130449207024954731278104,28558900526089675608296530587430681,4594223630059450139,4269832506096922396,4288379048182891878979671699229,3451289536271081566087060105187300033967183686709017904698376417881886,27747218134252147846944,3387150244924393752633693908770,265991427100954327112658724,308311653612226236653711141,19797890041791246993900453969014568,3723878398533908723930865872681,2228558057861086761056303722282,646562482853746592377357208139009556780842321325502251,45200355781395265015955451695699702470675424052608324206145338,117291216067204326626548261488711967976404065791823,3723995678507222218809292894037,2079954478262363281442927652694,3723877190198438995841274097495,261155133526670056931209057,3733781919438559667073520119650,49217995226991307795000313740183059760984459546107538622197664,85080409416835059856608916077070036897,4107742508908588964,2535609513438380717723344646053,41525139137112591295168047445915892181135445117912264190254010771138228149,25475914766627096899854507191480247,1334048453120084128394880946381124938411979,14328872921895981697117167048229310753878749379975614211423789909312672750428127932415]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5023540620247004366408735429378057118406632134635566225764689962128755064906308780748448335848703918150695958318273944491170963288694793150189868830442529829672617589893668378560544236200618141535412322040601293967123401415454596399513696794583229490919920862457334431625732208893949001204983364004187771252236763354328515251248367489088599460173500518454253736945645799445415928088172797004649461731539364413273583727672021781482548451105301262408034743594636065963631759175081218423197354126965284994002991845113167789511962303267280483067008342798060364409347541375188317559395236570189297431347233169596375132172220152722793117942120909614379478471712652296497642479967839798473825885656454660773498913096836394310546591000091211748950394806605648860979145627344406299178472500964826989698862722778633217950427072464920550936556545840539886424664464807391180459312434950566623938564415686895327391221005740750810782211224131420595244782522431081748839443769853380406479447888933136843785882139519305631855640768942629127762305417984446847782127965248662956526987193147203415888523395421482062451699678192142907925613020537736426282052001364519473961238689639730028865514375487469027704311034242840811104063460270310666363347756294898688028300063183294289271330554809965681414203891082661546010754610943837109381826035022089997053866243791683350405534455854054470288393524751545879977580768475911888716110752112731345826661510635411483168575243672165481634563460368567707407901093740011899442131371491715646906646256899849956181288139045320615483214512917898980202790561952994711497980684367149689254924052753338723281776971750536985090018737682554047752714367780347026878852867114953020672088478456580153964648374019578957178589058664453755500060373484513678197223844512474414903112548091185198533890330294135268364429373228399685315465105326119219109231278514364693090631791512043120950588003326908995678749438763180509813319512575656091967372011369017633838759518648024499939884160030760121418290428485812681320831557615063952242352699802671606283925358408827824214151343213687276680343781369915887931155435006369337158756049255554712060300650099889743563758394964108815481554971134754791318723778927214524590571929462263105907016966099865669244296673155872204389304685925730435595433690074358963160717287622083330226990141786343926797290951198846565224449973027743072375931119375746626603270042659789331369165176720415205536735938603042137550503249332130184059235994194914321576210625369418033984767784400212872073112664272785805182120396282354293853547050307275136012272714510104856554732894136520258378827855695535412133164027671898027717423811861011745562558650825225290011519698142395161156088375276067149192584592555424713980221840707452660373452867317050552344604240905726387409164617413122046652351423991033019184708291145453902307742879981240934465848609789)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696981374102783347463882910898697907351758,2228558065830872860816693539222,5397411969249352907061276239535308956682989987,1012763410524046875134710785729531489563045,403193816899512787610145208436962928284998665049396763923807908266,10928590310697895974352871582162081571809538514,33752356200464171932646035619328472,3050428136091370625695794999769,85080409278156758284847949072724275675,85080409446555289696609179166680166876,2525689064472805861821340201438,696982703249649497592664569718592261599713,1388512247267268692208607853587410241466854,2864621454982066663,2080043768817873000285330178621359480353258,1938453072505084509250413354159590314488299,691536856150918697261377672192623689871857,33426668920187484402337490752516594,36444523515170999294950638446205209260185186558928415472678690782215844350,30992789678531565876409879286985215]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 253724791998661548509586008696489227540197634379145850201250173063225719723188212963814248646452502259081130129222930135025699313539083370784596780637505206938836377872790379201456539617680321711891563523628965768054967133555741819344082386647946891892144648377758915206315926595289118637158708581277345916360977713294336473628606528800644632475851535637144754090019804823018153575897217535575372975932330309512993442929001787814069098522713233582257123763126189179317927633713211909257785164722288031360406181264604991339302601951602423373299337059974246374959198246522054926081897667696255200511084492739932497800089506711904639480284312668205587090527869485936228444230996473954411231758715134940954333662767162511545663107726624670590050136885028297204161719585807058596856637212095000015034134293254775699923095742574668723248066079601716000395832851524884638319611287397012156174954466423008756668920766155211244115765415141738105658519032428880680688845723697540906783502895000461155241368206070287102425493208449951730564456940882693955728320197930854986375110193327013382143853451018795781276051897121634840212211026642218183353281411788492086856357558887847270875111626231481290965691781425539198329340086925660948984980117667406865311147114629758277795829920986630028212308195565434355811247402803619553532567902845460287402358801903324124249744423550921569744964927848163648063010118256435855205747044498116891767795617623683252705895180344197757518060226110588648714513800566230558974118261323042014271641038608232652456674600916916219359216025698130597675327901802357286014544845042898982505461665805657543031092670289761650529022249995764517248019633943479200039475211090567286724557084614504135993940176968963719317434981374524778070836686952459341749473530711781511899882827097053813507689344820349920286029710065323574939996731857747273178075504038253416457079967509705044773815047421059063657106966694751044549255242267172122104638002373075156290352307647943075655863747336806187917191580171547045309656532680120971616440987854133699063107793611124467136975759372572789822649584096782848931230704590677667925194732959215810707145294988200875180727838919958130518312643720721421295990205970614100754975802386707857952367236691732930155161752521613404638415445912094214641771784358312767862699336963421431615814203879490646945432247700745661463974917898120206752290422937791474044209849642724787087872880426990525497443573714518716742772949593461419360053841243232942017625821500417305882922372367577553197381026300598619410990469112496368872836885071504063196037522419693085908320825818357634952137396005288971716020335000063477094417015854140353253845291930070531968476812617526131371106749605864333691664356903454967734656589015581868936039683521242811765714523286146296162965221018109)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [237277583079410889398664550437978124905,2535609509748563508813944894063,105019397459156566454308576113694749296,1388501613280131897312077593726989168685683,403193816899402040862074821937433125863114755987299315979431359348,3109892780929924521622406607759,403193816899270339103528384951862119008099360859266041274253620120,30830530399284500837738250574934937,2471590608820078565466156448997762074323534802561502295594908544714170851330748201631317238335667882331067339654528676863]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 29268938933494466282688222688216566419302119056504330519787838332297763521366094053512659440373098827706962851671257850375266445801296388586621045066150231064401917698975235641260940841655520243022605548208702122776799434645614310390085726122139573355208809372365216440846232995966486706923110151411585182752268992519506311754347169801816427941382739936530373011816945211701563684822919155679011808137644265552024893255569799954736549214551533163971195507945601255017441589783166655381340086497915983167898099646143422483700122259062527394471943872277484618688004977071501992400601507708279792495070920638906663539016700348692867976786840650450878621597570626061890256259314257033904891256352714612541312747937343765973441509122347580080016335281528336192649441880113319913304179469211678707574015439772756004631210564875045940590487254835547389903516641071359543865785006247364859783345568672879394769594417159027508274166968610659694925774279119298443736528227203073019176518287950761724843186895487757328337870081981649503800081303158662779788942928456720340868226859529954398471193916625536325106361330297371100392893044794510969731098773818653259160411473369355527838822073286860688501523777600762244306874428157512010794296923413644514779842793603382385372633055357326951892417373663595044710327672071266834389533654965518098884096337319047829069293365337046624514058251472838493984452896700107878633129641231696325624770882957478934786955199931125977130118960284860927384505075996618859518167968132197543166702119591452837897973117654492744953015830813464318095689347215257082645812734816757426415576465539225756128650918988754413528455337844224152085490956590638919702612015817223550834486937788324343945154487557742421590315120290125034478779432222077400027750133937328948454594619415891544070021070422086365241627667248370275467852930707269267881622112052268263146526248365396237672737548742960729834527058166222298854169096656686118437139061831667526533150117909217481593366816140629022040194919220621459970246157685057714021946450650111008063118015181620387332854978398925223252102911636200329570969051240572340165467994937441217270792100300996495414202830762406188669278260585492716248278197486637903309488831465576358010587946033690604596559194106418790693473162623434336811850066502050473542896023299655044432864772883009004905539906150794112326852070258476594090375182748987717307064656566870576369291165251489288780113041390421111108851531237920278182134307838476478437155962758038732299551209603353376465404190865506579339938918279570681744812162065279831885242603134957877294400766816807151718819567812824998435768116461443389485934678796982909187406590965971634057684694691074067859637061379569866773488070171943996858480178114627081336312548169517)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [49217995226961711182348203975159614342105683937172841698866195,85080409327713050205361769213288133654,2535609513438380735317409576017,631625222361430574600788342190643834664020,3837508939080611063,265995560126508718927525113,20690563683795981453724519863498038,10036386238300503480278954457618937983026509119,658844488645086475197946986103024988763456,20690563677750319049715484291544389,3437809557915137973592349022500629077910819040384783721678447028123061,20771713134086034446171294494176697,19473341764272217500552294321599930,278086736225526344729146811,1393966071762393449945506189550689575056828,2535609513881156660471224088000,1889955791503582275823580334011517738339274858855693855656104432667647613373691391]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5242143831332430042561003370372278247677649373313432703824593311077252894461108982925310917537746184445083895381252250168128864979373253885305912730508872984311395704183589634634766740131567719649100010489930569695503395049712901402325277343582005932333762818785023012241028288001353922098590475764068540364320731537517025776574734259310393006506042658164697767986998601723063033181077842107038886694979687633127608853415118553298479995739464455098531243866285588394174410176660197904669094502620653388735544638592885904693552376310299740105163813041744185721151866948869599134389996673517466185965241898184527573602922944804165620947514513717557849441030249578052106885526488137659873311332598614996696784643078540141777207956834391353301769194175619865146584730155012143316145997390499608395194308402810922773688963082828217231938158963242428713574457959296165176669083032062705165961712823327875021938979139690542686028689431882873946405537815688293433895308444051211895367007385029877271134029321690171774366621932082344872400695469356882828935524992324099472005942000942301861468425193369087682281070057623574162474812488511022410883322630089771497108941865323681814355878971353332918889932128177801669628878069816711668771384252458127631154498913820288344655918042165743830205421467602855294006544888276722400086037831200922786862500701935831810444028311487258747349235119182019917738031446188031496641186731961315822717341377907459780249632093490147045689861187524234286681585980732834539364583238954102490630917789989435746607643018387485049096089689972392726527043897187720051792992477869166623357200202412295599982528384537773727428703964275799528325349660278471294261202631508714830683543004778101686191496569207261367262376483107217309707755920779831514798186464624861090282622687988354912854534089120765255827974262029219553497306979068804809724174673770396281266352116929236784095376120185810909278759650289500892908266090155421600161369383570141916041501372627610206519988271755883612023325470045568578980573979516537914964959981745076007661975797192613607152280248945778918988975602320674052844120053282686523316662806533826086691703970107119458679537916364107667234079422934444731874799874971528923556488860309955956077520540690808326721540964233963295406671724261832964850211785143317713787108665825680372337955496343889499638049901795544339837458477374927507854702860851227176310197315432860402433477097496500339126450580092271114430173872975961089748884652219342413570219601602388057326351797457066590007259217833785486826865157098029003350671270639013253476834261993127421768447865589809415687486557575823045825993901815353757129953670002444126857309414616454720944525000565078083698846332563072271734522684762897824906092601618542696794492742062764398151486580590799004374091541982463149810814450246304557797381656991645636)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3437809557915138114274671360596669532919381717566491931539510883956327,631625224633337783838457141342288332076649,2416730996873926539914798478976,3723878398533872664346716026497,309520579431803472500274826,3437809557915138201076176604953655650872631302251973034944656476386995,37635916076618324096695,37635916048028336600794,3437809557915138192096710545192588121429191690043130162178606932342640,3437809557915138207062487311461034003834924377057868283455356172416882,143573987109859426783292477270082631541,28162535934643720896248122960620167819617374709220473478753869211955017628,6253339164199549846890240426525329149799934236361690331054,1165259756954558396971995494122420970338226,2505885650621626493338565359547,230707494120481868244133545244064663497761866608105523554340267123618200598496,8544987157869528653132024619104343177448302392476957668762839080159599341661169897868240849025008,15482517847616843007738274338257481156842332713108346838974818941005125935394250471423]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 23713811623675751592116841290343922556717694406902124475693169193540485592493581043598366873610734263831603745980978556197643586515102692917960018702834439730679675847577772534958954408672827939688091443315925066774783600455921748600540419378585223136822692551518398489282869827463185126230017024624540167526800037152176848893725421206885813301113409632484834211637484147517333823100148262888753690754035079431470003787420549625178463059772393835787451139141182912227351414087100789908249535659977304552234385562035864663259240047835168191312791084674451223473840572099372387757050480928476433029161931876484578612497271565530935907357055462732402987822179111882884631364457401817988988160644896459353750588072084992008983588949593534226356373570936933881815388214104869002585966705899109650236456829728679699620627221760471753547535714675042640089281771085008842685481278481752002424478550016514397874757695533342789767978446798767917646747151582138184636157564727243200347184464644548262787491247747953477568625922875670861539696489582002712119513338405919289939567578943976027079223577459193193585222395249327381945485500387463801158727841231248923332447715204544410833392537611429076193150103376383081102324955597658183764517597893207532924748964160251574278076351724119870564432547495503066656145824917367013645753638044095809030210207132584057724417947760963975108776646784432404282544426773428222424859225613592637698158532474656585222505838844265555101945269125539265158482791126763557925853481560465691242026946830233695762033192571563066197849833922201650045186437109304859978748024287935666464792248520727067618208909600556631398912043890374548588644706339499224448582414407523772012597397300470364705258775465142787635883213338213381981011538780739980782459310393975499876148430089019373369903663677565421417280392772532511119943279428127872433422753992293368894210637681364025821917467719580134532543505122894307335018517674971577656757852368913911167727872071797455916744330996106295577284201588120471542751383923384029347207366873906932353063288762559051626567212118950802808299159279666775965416955274830866649241251890232391990545408289726719179113151145726970149602288755994673156323570495222642162119581567622030827151137993343353730808970214699196296166785330443549841898848731347286786561045278890232779240114513499629254992023986863913539804564410344995414977014193762080332768891931621597792539115862957297491953926076783013373307616632510122255072352503042653065439184224085595580888323043017902637589148762092128198096608631911886284432771342013474632358163191418964544316778095673120216853471827449249055483855788954120684919021561115530117584806617768470490997883589262431723617166884324564363160892940852789808353458806402925413061741473847650782064086898825627672)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [419654487050187740917034792785721322987154482466366586837973514295,3260969004756777016,37635663806857926162490,37635807867068273145915,2228553225847157128276899805244,2594172349196974141,15543241085455704875131083361939500964716489414594759809555862811640729638995870791763,261158970827684766871894102,25475914766627096899847910121715799,2228553225847193157073919129689,1043089252123059276489750567275256347770451542326873618863776356370925329056564362561077033173,261154690570570116933531863,33751167666805282563036248387107033,252570844993723508733944868938359683292,1388501613280131897320932553352704697350371,3367452008653097039534465267940,421294367250794282669137838688920636194596345311697214410597611781,2535592584787088904004961876230,1889930460990196594812344897000980430211276135173067703265212666127253102588770572,83086567334034467470276515978724129039,20771713135295107641551540827732243,33751167666805282563036248387107093,49017127980445708872144521994472148749010698487538508444023064,1897368296564417099001564952660490611145797073981328710992316108304413780246706502,14719695173834183784169249530232242006584408444,3733781910583041524623104555391,127330230972053134337437841888594169772858745399119625963835495322713244596558479176939920,1897368296564417099014219589759030159565690025458515366487178456880444477731682770,275160580959274943604685319674408876500,137392573279148135108542838493700581355850187946465,230704402043743864112241618392812715431868412989307941200458004384497854233065,5575845142792478583695871993945777246860622319,169494825839859850747184156176257071605,15543241085455704875124486879305975067162132688556157882262965918764745281165288978943]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20965837014835196257031105999756462736515808766291798212935519045902722757926664134754840153313318297953262262702151556493800120876994502146051984232036197459602231340463726126667740684061896703814415524707154136582215607513253166633978838681570832123756824704200165653784990511029079735175277671708865807765643369861114630920400217167862274913219342187147279691730875334489048751818258245819236377368625441462173286661514067132679052389626693853202483608866044869511403377992890536344054045343300820381482073193179961125133147207637581063843024649757699268569095194365087727311525683140530043309825586598085246530711445132524805866269885112154309417716846449904402106818950228081411078209736162308040073763266504523516697157068911439481556954109938333056349243936055454685916689958692885754796915531895225803587810989578763753282115070304252030734931090483428805268491413519278833910536518960421504414598908047284656637191311909061015241700263031316614052830588965300833460398869745478857973462232793567081263447621687938301624100244041380758767805960307263019013854648313310975046748274285058260990427652040047712067064410144450195729455231822357810680881566547437056404896584434029238625902785118111722886258683280410459469110336667746692064866530581874188884997330912203663689384430358934086070083700931228808605559457439747073873613228133886344168263685435974145046463458755761196176392480239304416265242773313742201764268890183230179592485030995581217107060988372926285359553067935998105339211805736175977738188602596850051939754520869234699600742219869306015857294364380928708829521100592509951597055153328709089063372470030952420980916925697716815264459818995048681697932599559798221926167848239611155614439350731306511738567263098910752135372912421772636733681272484539765891381212113341881321534326423495989002951089087868695158541287180190673983263852261616265687004011604067414491606813732618770306765918558383309308182448046019070247861139341107632018395886169593854528287858271604291050009823917568261848604950249297729416122918145235834740767432125695594276742554573681900994550656333370495157586122302730804007628178561676559336683558636031993213983288188245408694430374953169353918235334981673272273508379089586276110297572624636421059729071060752974231666036484890407112697481378629524107564490994147492475234239700045057539738995981179472341421143418928492503993168089953837946103646849141446643977636939802750008749978994150202889293620027852343240382478729380860279767642743512371262013243349593024044437379442545064830026136405030160630905966846007101944359504893442193431501461316000185897610172582430081591430301905348464552875519150686117840997375404016641366339039208358858931977735448962476040692645710498258506503977227676793108101827969231418770319758151905786164109359087441967773052182370125306258259080134622633408)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [231612340889211071657205602205943614487248381142555278404043916327112384363189,146889511369394916912506330647872027322,20771713103860527412232169717480127,20771713129248412454085742837119681,167492545016856603025044700272310369058,2525686645587860659281306336037,15482310336431690113768690971771433457446624275654520253174947195274029898323374553908,15543241085455704942577025762887835002710828247876832176610537239089929059208700279679,1393966071437825365387176421834016080837514,631625224389681442113490226633792969161615,2466273990020489103136080018326,50021979260422045760392655871869888487434435897041883771845536,3377386961038708142478320352164,315254382373661697796648122433181407156000478352237573139770165987995220152920576116111745130369237025146331724168117,308311358410295443220347845,27585225991437814779633172836826054,27585225991437814761618774327344071,170161873994446093104884662605880507340,127330231009123791775557547274107890271407803085495760648848756592693489739340812665666541,631625224633337783838457141342288332241902,696981374102783336584288512231770889927664,83163482424346555941516810402898934715864693438012381245258751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2635343711797602898361245487502659346109997613215211776523762795012489461798791041769144090362914871978912255607563534835566350370135691778696035364218182148783172052701181921611640990234390874732817643669057663642687711463462507917009407793266066843526908826407395675425003948181500978443449209469735926548682336734631866441763548213136706800702684139427640087567893187359942424797166293238472828292461972360843449769133370499434491738960340842657809586157380401105120795168567386160216232193321799658107783996464740894077202636830962387100627452245022691043393479505376185519343715712104867788781294718280331313279633298295781629143767827996789897535158993095137311771549575579177168265021326942486385232940029414794570891019426928292660742244833968338370269597980432576712821558445872644933124260285537638290371512702650306928000276930922448873051365569209690534317377700487959152456442971145263114315627551673393945747922270957482531395382005009893062290176072242793795225143079642122618677414159044586638889994388716156775451747234168884206239234781629186886161726729056399836669307091450533205289828261451345474236731728271265341856198759745767176798972238406757986322181998807439407709274153409764607971173160808013891699850057487143788898281919792021797728593481948861609675867162318003148113533043695095155210775513070494940448856601918804495313664456807885644891044580422352560752908229838926335359172254835577195129851313038895137266838357274205992264547039119097836730541116067750090776469912120114299740628213334991277526229696200935399124793631244322131212669965659864024821262165644570368469374178016488593831498339780298351970421972179988786382424414131041068313832687538831245702158952606218196295650804808916309612835020336097911157434912098967222606892219082406540059645918597947548235465919307393831623270513750823499715250041324731295374118458198110360841387613883363548120814037147978964658053922483205093632239622821187636102938453490645776195469381310136950698180601597542563491614379756487839847027241632605443307374314958996751303712479056145710343197453385022849265793258388334009893857347721239745122441520231445982603853293143375995849007817430313278786405631735488603459279742438031789190424978341996665317559945035617171316641950318380483833166116765698682649765052569808033073343911227106516461123599011723937382978805431701480111342440957577673310347811894513131236030137924917539181055505649999337348032736051523219229602302051143434194673488281005245665417541340289481771771430086527705837338942886695101962374695601795118412063549688468880643194261371842142323049679743962817714176568134038404777548116714057802701763275474778596173200082744347255526756456469097958315255389601587410774829682613160141974213718391901430949605227659504371726429655663216558004168520)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1897368296564417107248172090169326503206830550076398052923579726908669754440334442,35569538438201992592491,797419128750067044649264125341098722667460758079407315690003462294929374340817148997982160418430633032868,15543241091790183007558659706419726035475727291954794728724239341688784583160614010127,5709671415985387214280922161650049456648633616,3333000207026240786,170161873934985070762307389257678896428,4100212171066924124447533022517,20771713134085296324112199046675782,1897368296564417099017636294730310685665343458366505848130171268127427701131099475,230704401976187672703344437435098347159171140942642733167516591013940605402457,4594197233455873370,8544987156376041055948631550813607155869288300862560238337714685060962374595720538010847371771242,20771713134087657903736380098133356,1897368296564417108893676647490532545361799732633748557906315592542249617788943770,309522645683371894986718620,3763492480381300654498920676765,697451969865733871187981132043970644580900702448270755,3451292827280318844058086386468239317234156431661282869130491104738726,3451292827280318844058086386669711071847067108773494790202425623952811,58441194852920746950060,6253255348171199155426061618891072164127484717834789600692,1524614555018073516660421154983380152696252,169494825839856218655982038594332966333,69726928093797240426964972740133793980379579955977339884396680133691805978683188126295998087108673012,6253255348172804961527521224231398339366636022376210349559,70000534785044465241590683715301810442054359489158098960334106856523308653110031847247231147712691711]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 131046633045550924122550416427956415164738218374923947671545068617571622169487361215548880792176154090255537833207883101227856366556927335966307159583154359640239214660158929460463847348618533472344855588269668761879482796942481228710354054929928014476085404655567837920269798929503933525847587801554847597733232705806968110967773453057007713375675413440170752209868341303782562659884061598242200615692381445313435955213096721539583554946841846371946285582842498449160027979991002911930942092535195205956469103269173570884886938229512278236118235104161015021808851580813225920687743308931698782239178231241955381220558883082971861315711216502118312681130251347968966035927824543113175200733655130779731807588771423735945444165818216976733444135687484663321019121967677585295807398853541637842808587284376940543747813214289366878315339702367681871484364764387040989860811663890940670600317637495941922378690947978567135401667439403039306978760009779642385305494240759772244482030012335617053046554839710395475434989088766191419502231428669117416879607773854690062111998196609927201219682532313657010093015193641553206501322161899071556992482178895617870168268454323306912166946379583285127180972120933860015626948607684041579786623087905944295148984546716570218749557496535600697703698325674146997269359543747704821385807181134963602999633246445297944745332154666670683657332107421800462194874296979040081244595209746208667476838484376134490753867358495520015037677103518396531379688941908842624546567443750568955931627687674743599277925710646502927337143465078422467655544152148054092594378372616201351743796465639032349105924506988475018845453322875542194996230204784087820102033635022107774049300735166085028070804046871142857320935249415360731002272981243992355849823255714990355643109321907244022240935426902324486590642471824211913249008658371276990055106318515895957922100216188834804224291639126899086024781779031564875730895533916590161446021871546736799716064108378056398631512601642557467701508186987473075702153766897202851909483903941808626274539835964918914169686120298111529572936533936955233412289748843449232799576805843497236099454632090414876277643197433704876762368370361147461288303415716090752908607020363413197863340941427417737649405786982825503326049760872506571674468879659481619145647142900609393379270749842029248143261576649065511602677358671147111845088018322106253609246780936008665115527204426638388092597460500851957099877818339455266741851020919481510201743169881080336561483108926909821393109989121016890255659446054538649274029912996006840664759093773090362829012363779154767934500508210312344669484957812418225346478397742654899895266203129604079455118349387614648679111409078186340427905598514960182108322037558920636565453454659359927099674855546160743191713127815189977539037097576401365824706360022744262173542907134568)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [231612340889211071657205386694738337095121338495003922958860466890301321428640,11419370059213399892184681947863272733923819182,295011108016880720856891079,295010370147117771401084732,2535609512847940792173610352447,2535609511667114938090986913601,1897368296564417099015828195191375474462651803385603103066140010952407431241973584,250569863037253999955964889059222503249,1897368296564417099015828195314098864681225708781724836038924342059031565714243484,3773381483992360453135567306666,1897368296564417099015828367034414636198627452681582833383432493212707696174088143,1897368296564417099015828195239269980849883479369696172603850651452647819513872368,8544987153393072994173535217105946205180792618904753201717412879803537068754247660047424752631807]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 25752414353460041610751736364380903966023808363102492181559986056793804687286734754739559990845993256519249528889577272215774820958087267223071364487796986341370406339708643807631516264718684416020384489970418865806457303516766393192939045642729590709408600921785233435210387348097986609172926381094646378545193424770088646375565997481484971318214371942114880744758075425796870900039380783590843954291367099454579450339445077437198592793579301740247120031054950509478859552936254081615762123067702694360034346810237818473990283745638083650138172052547500662874038459341033432376131182965424246916028544616261269171889018947153739697758335084731554297599248292269219668989263633654576724227573491491026565793909335730968293487607944111108029663141572355580770507339601726324289832944919220278537148919020724917536736193468752502390430969349052410610510506766687724744831548528132535644097302509850193891946626614332432409306228639069873001804781497731326310762310838714711228939185686665382482765707858615632899071818037873050750642138409382086238431368813893948799634808222089920789499481796423387529265622398716500727579837745153545338747270811771533115064436854251816926844646933331899764967799665519501022928506391706529123083656476702554014083019233904800406262336514268869750548136213574441998845418817700841685372943612576980900320177364640068498405428398787376594180219071964438523768722554572133597019064910622928074049126823000276628064432347613117970602854163477634548398180141942246680537542895633991509825480330459420947484038509465055228922598494206927312536041699366295395185913861859462660243503700407859963832847169778462023746524292138109759901182829290711522350167113376659654848371616724662767587951319478566838472049105006672666290433796148331808523812095141024818614748584114072418016860575593947677208625994722592040091027518593493833716430803888787848032384510530604396288784076222531441205905411860258754857588417450980810582798503901937669627953102352183249171527598112231367042421831607347399468203055255020582253592063706846885289160714787405007049324894461523464854925707094997251632096325036016838683044464445708743947094523641985638619462333912993984605532559917029531561779398667472396955665591770998640771350690340455343775133221431982144843105014303074640733118271955634242159031048681986670908387981547491000606726724227009291900554283441398369501869936067035514655451934749008015332601387561923029283909953755646325048317492136147901335316939053731802866893109999037383193445713976407995157471979129638025994687912530163897937602439004079450379081979516274800001994426451387252401435232677262131960801762241332648021425159916991577565703281332072507013332277980329911652662042481535519774605729677490939776403441698552695939793007638815579941509117)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1361274370817997264504687130654354963316816,170161873717110042143558576968635269355,170161873717110042143486514976281903349,3405132584229159158,3333061792829817153,28272990831202523395654954430509942022580385022617144302775446506412884366,37635699906023689306512,231612340633076763957272852045213710498828932254489307363100622641745336123868,138857820750152151668982881653980938026911038063070,5123008644773319038633715940986537226929339349854317614956195656516076,103905758023610421874976054791983494733216983499638758439828592964884995249697290160394242105792872959]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 15727374411465493766952024876753256828439012049844080983295905300470226955560654544040682107819394716681122861433415085196670333928911324199349922573123688584158822977235652311437938606085563908374112427039838234833702986697571960888464427764095620342678777562431775617258513498122398911491391784704073363168743074032720428540215413440415132174505052427698966590799639282386438447134515591412604668076253414048710965236929485809014371115098920898588961223359870395411976279239220162037442947381007419513611267353464677181583711919106546930006762740339752676848987051103300696023598070039810318227053753349373376946451261987728541493036883710602049251655609882116698326137062625740010824298366493683569851670614801850037252760918948432233985815656525434056659117651230408556645578789384564767538556882829863401952009525796753597998807051563678005841383608857389895726304769239734750478182796381827096096311155842152862545230394332765648792359140676108917243365502718497387855069333666796332996247687619061143260114111026898164128518894371520256278357406263253890844751178400515626272164080645099724202717873143635450235412030308682336193607993186242739675379314426982142444365690060139809513804161743455573412068506592482599663801539333118966694812599905060993217808188434090575598339828919150046439132814545230798173411662075190935368326153196163468602126347117740643260354058021803574994417593067264206813331711107883069115707950828878167609669372205269117156193175943644076328663350881043868101340783418427025896121172231992943870426539099181407075062460784889636735901130470375942752115223024746161654230515993364411514820940656150970271453184884597340719389351889813070646924644197290395308262715788955683800166478794393877881900322968843763603162722696952790580375436384037314738059305490618665123430720126976539393444450910292199868274327554446451719945321142769811189205997954597913533197050987414343618631264801647278881534291340624233199808170108154994276392580514444127065934529984710241967853120574839458733654705560788426547741121740632683619801692430874652515383126492074540449554288773976788626964339339907625748942165606293742626793409679696474252679284493472759702408353453274362929754777605077497043082403727276841083604571575156641012407550404648270000626120915907977260774584626786151291311618277620721164855371163685811139620856820816398484626385943841866681547111682152375055145964695268998128518654721234845189363149720202197116075184722962515757154222446009307069207143948790820959698348481417038300773506071270881473929280597340695820770912948302678014868767122693994109018663994186354405301578228198336892311087601314206146649911469011883406337411242435034190975446328787198105943704370105524217630950731435172692929211962908965230804592)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [4090336455013078189851198177820,28272990799936128412741035864118430656090290582387166443906791694018200238,22717160465124173262914251029004978,28883300214535773545686455465165491,3367337157157936372267916509910,231612340902691044990486515342731089163359510905954896686992446356613449040686,231612340633076765765249707528804858932375479533235022546610810279276094866289,3451292827280245308233080933817240961564801625238588279678999974429583,309521760077484973330580369,3451292827280318882990665670778970085751980296956015255544657586701226,1043089252426756938088678449160411004583152042053281930251154210090121985600163573270838264763,11630833819524617713290414511079221093184826448035413458471493026917473823234558933751836920374265971764632609714828471155778254035928063]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1850734360363868185807116726815556966090632885542195905749902434834071724192648011485584959917754170685404887397121580840591472505575714211504724020302602472916152284969291985683750987841256561130223459873490385580386274871770031766651861334727927146669906920752244890498267500721299466324463266913736134961147438500806383873274491326690391025701609297827910487139363779430023013885039835456386646036405105872164359899354740513367118199654103141818460795152558136522324231470621504912776621241067053876421367743028601219316451244246482287011621575754433432500590168343318120436086230187680351260988972584776895268641826876016975879944915287351843831683024342713893435029565817556371107451878177758960502407039058322744965688418628641497032359046561505723593293913807347821662185364824741217043176344511200716783669475989568499122302908050073421193789751057672203657140492156318891056870266973543495842502764750484286610219717579403888221972671542583245250364057159776248162168089746787439043413570510666387732604181935951156406865058865449153584011225165638084070898391559775954913359682456837664592887207663374818786732520797319299484959443814749519269313038243795239652358532626077398301743477901734304137367378175000624228212474107310213980939050755929233634184765897654176621382651447370384921450389698706126110214165583611705327659566792474351425951154185480471392489154466491745133506028525843306791999150857385607545103763540932896351552643527683386811033458730273767139568713998890708338520226137164838283458194862551340947136955291899046887550647949853914841921463413671834167202385523696520694626822974043656080325916645007118423486173709101544744652015587685952172520498435442799152346649257651772548172326212830136989989460206257964609400436719069107936623589685454745606946833322467909494345037207923311616951483873516543254028175454326879827970706473347531532237556713902348639872305524566536412665371252991402935925252183799653310392165102686338052815868189502109862374243234273481816386474574379894497983125117868035644970547057226780208220976758760985632260758405692321058554855748345776013019839060277782230767427444272458150661323206928778949713339831718747895295374755515119093720033548039737072662623088094160362405725163190035952635589032064999052284751324309997663392246022969958494958526541869179653937414050134996957963818338420889633131414615821826623243390794046612059928926056565880867422689312567668820058690254430675524980069506444291012320126784280987139488672437635556061789043128518544895233720038662639995177486467625305281787217008288391936658712955411579113333657269706769437834736954921458025628071009222225487513476457738888264896118392187108615410267446055389578817166727690133906599502391527677982134367080580005654842321632098094692093843478003977892)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3451292822257828175358215835450287286835045989546765085366334370792579,1667605126526050290636493359496922975157494881847290399799124763670706060628771979,2525669720331399946787579741327,370281917947681121810268707268108713102069604143883968420367484049,696981374021653712680776631060793294472338,3621195402294609048,327668424524954,261151591571659518334747803,3050424501049752422387882280097,299847991454552811915330722,265987294813891301225677987,85080734133488141592878647091749602469,419648862546281640837904311774560609491503461571807785072258892968,3405101791461590185,332092512814250,28162158450959949909993269564272064971123318437263096717941243594242704560,272040188702045547884987569,10385792154261403776670171677902003,419648862546281640837904311774560609491503461571807785072258892981,3723878398533872701730648802487,208709485307637860243042913879870850262,33208084960996975363301,1889944935995297201709731318728342457245099649710945705796828900018374277358601476,35569466310229545764101,20771713130459698934467073844200712,93179338507477693733739493084697039094679954539907,28162158444377326945432685096482229766053961206684752650567905327943435750,1889930461652831752592687688615076578146624266087673617855157314267481510079022582,573440552435827792560775869106262268117245426357741729390460925783058287012639763237575070638906634847741,763336834493973860797978933043324847977635157163787775]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 913944991393948499378024731077067038740945599712080086802823215708857958681846869826579076897703433420457829446918925745375596165359870898460924633047343791343536266277248268817586927846909766808495385776949027811526205668800792201205992162610852487078486921943976070083675839706818786700128593788758901888876905528532607575092640635232454323874372675973122982322405599713150587576744959845665334617349481947923967016534579547624048744930675193005150997116345332244695829168495025266324993319955465182293483443048185849335206366064274587168702534657337962895374094074379591912113356973434218331588716352644495577488556705501012845134616423374014028852064790673200528679906638914534273728529402553362016353881844350080333893352182093192210081382382706681258182600091141294816048540509842553129698540469135476185545508535142578489267727473736937898260380774255651085001060318187393333555367080223250172890763977003794623809726845900693290421299160155173893801067256047037876557492723642319229971219526242747371305846566524970671662384172668343759991159475606767666791501393602734395189224333292742206523888339612596939624114786317716966303051384705019066141920827589181914998646939610676655602691754967288518911691795570892810419906213908187177484458053567655233894368818321285516380283271728617904234103031777262879268164584201886708508777953649535109747118109158918726618550966519145933015996743628489051622271056574780063172312558980210862387892547487712465386180169458778644133996292447102008928568897387678477423419793859055287534753684005920769513329446417975981073628281987834612068448180740201267394183763200467884555942987368101636685895374374712058329732164933833379450301469475889217564302745794609817482002691614496186501926141885523924179314370186181448606645598933477084700845924006840878346723493949683550910947356724976774563390866496795659572010358690407365247011974605527986501501903234568828905051913497295126237997605605571979405201026351335498137713384731204858780889736279518454305390909537649714316237963668392747200038650482284375943279342296978338612284822643130492808309602708780169255892042934374076440096546691897859340035373787239089358752760967886662956673543862393413006256989279757439636491857557410973255698506269889122387346202564132114680462884135240957205820672269953980153606952263417708699905619485296689927656132407088341999941813283922904989276769047298863737902534542454052540172565624904824020240694106706356797952712139391797014698421707522577333986469868930198558322862835921231992824070492937623584058826155902670596234747937618923755267989372093724899414051502937921574287577909248406968940026672320058247208231872081113838476306665161974830736950570604912617403490194844517882202111977675363856999415745981541619282744783272349843721932416940019778793456578371920206960259175879064093924935601149)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3437763481979654147188261975169460666280562636971952402116536145725123,3119749143249679667988829718212,1388480343036021127503721462058792428127946,253323357365080137438922435228275709991504923971312588591993618523396770285285,30506893262560675186602127021328102,9679220397536312097135554548405518147987621607,464029343237864,464016995141353,36011575443127452583660,295006827147071980487460590,3909313615108523761,3909335605877950196,3909313611885725431,295010368921859365391845114,3909388382436476669,3909388382434510592,3909388385120896771,481642735683332,3909335605878343431,4017487970317321993,4017421996933465868,2720464469087766287,543190959212305,3909313615106950931,3909335605876377366,3549128999011895064,3693384937729836825,327677014591259,48599925358129130683956335864918850969718678439710,538792912635680,464029343172385,309521022117658833593452322,538793987557155,4197618765567117094,3332927621004281639,3333035391398332201,3909388381899212586,3909388382436083500,3909388378676414254,295010370038993982719674159,295010370147111172987045680,261158675986180504375543601,309521317409705596817262386,253900693057180352771147571,3404994012745975606,3404994012746499897,551988125058875,309521021829217316309452606,309521021829358071515531071,393660598142784,2792522055609632578,2792522055609698117,3404848873453012807,3404848875600496458,3404994012746762060,26861179837974454257487,26861179837989486643027,26861179837989486839638,340889142708055,3296967015183107929,2720464469087962971,2720363298985625438,297428516934245598341318495,2900529274313131874,2900384138241263461,2900529274313000808,2900659049165965161,4017487970315487084,2792522048093439855,3441091004450424688,4017551756753848177,2720464454055380852,3296967015181272950,2792359320372529017,3441027207811516282,4629977527156754301,4629977527157016447,4629977526083012482,4629977526082488197,4629977527156230024,4629977523935004554,4017487967631132556,543192569825165,543192570939278,551988661929872,543220756858769,222465965343991384744150930,261155133346521670568658835,261155133526670053709989780,27747218096864454395797,295005056800169633320159126,37783111678449780803479,309521317409705588227327896,20771604159083880686265386021046171,309517479982482315373725596,309521907705524752689809309,309521907705524744099874718,309517775202462693835425695,309517775202445088764479392,309517775130387494726551457,37783219778036588038050,309521907741557939702286243,20771663611648759644268030440982437,309521907741557948292220838,20771366387544971171058219896588200,3404994008987879339,4269898481625089964,4630186451814729645,3404994011135362991,3404994011135887281,228505427822304283288061878,3404835679313479609,3404848875601020859,265987294922175630145374140,265991427100947726281361341,212794558642941571084339134,265991427100947728428844991,251482546378114711788472256,262354761052225871796815813,30108635455098540705735,267204780931709796950394826,30108635455098540312524,552017923557325,552013628590030,552013628655567,552017923622864,552017921394641,285334240503034159461451730,4269929250501969875,4269929247278516181,4269929250499741655,4305958048057804761,4233759698275682266,4630221644776753115,4269863279804303325,4269685155697149919,4269924866682537952,4269788517574789089,4269775323435255778,3188794838594635749,2540322667446683622,2540322671741650920,2468265085219915754,3765255598414252013,3765220414042163183,1584734938414475596268090968050,2900529273775867892,2900529274312738807,3765255604856702970,2139341748600321390945778550782,3693270590666196991]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 207508143090812217391628356037855631643679385690588302121781416734137652636822661938267159996547800230004153239422627036862652101451094413719179261014795309896770113441337167820892432908022403161408832801828775687504168922142025938760570510855143058363755676320818723559301787402564114340972823544102090079872712616920553766438210286252255490366749353085756709888747046377130128241814013949197549421844905596837557854953069943448749838264732991122420963554403905917907363280010311242153043722836420692671896879951735592308844805623110717353748761651325375078157862213517845840610606528187115694263966641863623468388223205394400536485536549157120857750353262594652148708687368453352016931093062601827263003721309834079049794610739213993240964654240189107159784189429025664132863584841131556922985902471566121792098945999625670178396911422758818824412276294541988068625839215691355160360404737608826908470400161220311677753824007752711601857741149668336679687045934608484290237671602261838131459392017771790998290446272563621035009295832670885492603786655988928197220030561849280196821124636678212651121763028726476478336066434946880445810458307756943525931555799436900619406365917757388976004318951521910332713976457108802277734254499660495044312574737774741266647595235613076030872003244983814317497439073969205939214323194989144498436008828289801224285302237778217469640475444526521374390223966109513281544555573660032531072407768417166048162590940889351178657813671260653403599289259223668538506640107718641811857767026631116129934838030267100265055625307969822866966768103330542416953709407914460571722351808815346056866461383101591716186731846145401261595813590268661828758863897619548374914303926015454911716460162647124851597139035775741037374467739101866466042111252855024516661112165177608162788952949123197908039318887262824428065939098333330746911475082670571176229822262514997020859021623024607609261256089862473368682903842097416452538931164661662053862739123372168369080583093426372908961009871208680219648867486470779528255025634524494166950020321367900119320598870917597527252979920471478186269748589043746397232695610641162656151860561661494344963898839248968458852464389022175552984630952271117992369116524702991827681060210553615779744241156033860241039349179487022185080772186060351979509648613123664589295792086256615055736798845561291181824342986470942868852666080664603627479703294750605963647210482388652085041087734125001271425775457481719481486666344666033495110184642603683817679151002097340867800181966014289061446592176461435244473496418125785115965974798570321667538037847957270973512035920430201529859264173117978146800318545098578316423500975579945815146049763791780358702249231706240007636646925706067516363792917601056705533026230086353265438681836631950814231384106833596818456784058154348513282054915598628175907070346398393785329896195357260961832761434832366979090789947339938564354118983541708561727052347438779619035736057221211648100857328808379082660779283293463033917073793555706144145410972323232894576262365554040022300313719252422303403985883398907048790647989999626318605031480506469777671410032929892277329315193195904584841474662786046423639157903444515932131804244714174705277207316132254855946991139166833417794809538558912886992072028191551236704104221099333806734515901124)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3693261764239575040,2900384138241001475,24794892297952102762501,24794892297939217598471,24795396701117885106185,223678138114639618760296460,223678138114762767283832847,223678138114762767284750354,281713661005989281802799125,280502669871779273676965910,309520136601859309996361751,251482546053851139497543704,251482546378114710714730521,20284846138062690803795623184713754,280502669871783671723477019,2540322671742044188,3693261792426215453,3693261768534935583,3981522957050464288,3981536151189997601,2540126954376939556,30107626648766975100966,2900659046481545255,26861179736819384502314,27303361114260523239470,280502669871783687829604399,280502669691635288582146096,280501489100014571170842673,268413411711666180753934386,297427631382417280946882611,297428516934219210062252084,297428516826132819005360181,481642737190966,3981663689977645112,3981663682459224122,3981663689977251900,3981663679237998654,3981663689975416896,3945494130235164738,3945494157615646788,3945494157615581254,481642735618119,3945494137751357513,3945494157616564299,4017692487531317325,4017692479480088655,4017692479478253649,4017692487533152339,4017692476793899093,268409573888082166668019798,302259497161586142177216599,285332469507516692287604824,227304030166014491901708377,4143764709392566362,4215875087505737819,4143764709393025116,3134881389465749598,230931693140413786476234849,230931693140550127529609316,230931693140550127528691815,3711348761387059304,288967807336567059718850665,4215751927169665130,3711403721937438828,269622632606906276981491823,269622632606972250363512946,269622632606972247679158389,309520136673969689182357622,309520136673916904034289783,3711348761386600568,2576369085911156857,3152834207538497659,3729294959841921148,1709724839472539217797954163137189877008510,2416686261009979831313793173632,2416695927988831702742238644353,32173914188796843182212,32173914026069122271367,267204780931709796948560010,228505427822304281140054159,228496573277049315358853268,30506893262559937046592414670407830,262354761052225875018041499,262351219097215336421574816,538793986377889,3981454772028721315,3981632903649839269,4629973128036501672,3981454775249946793,3981454775251781804,538793985329325,262354760872077488655485106,538792911587508,538783247911093,4414013671847119030,4413934498418935991,327677015378105,327677014460603,327661982075069,464033908148414,3981632903651674304,3981393199377565890,3981632892912421060,3981659301863246021,4630186457182521542,3981641709677201607,4630186459330005192,3981632903652067530,3981632896133646540,4017696910007617741,4017696894975232206,4630186444297619663,3909584125302163664,3981659315284625617,3909309213839214804,32025871844267962452181,3909584115639273686,4197832093639919831,3909335605341079770,3909388385120831709,3909388385120438496,3909388381897640163,464035518761188,233961733657485314798940380381366470886,3981659314748147943,4629964329795471594,4629973125888493805,4629973128035977454,3909335605339506928,3909335602118281458,3909388385118865653,3765255604858538232,3765464512067815674,4017688098882210043,3765460118317058301,32173914188804359440640,4197792511221319937,4197726519855433987,4197862859297278213,4197832090420267270,4630212839019923719,4269924875272472840,4305962474826909961,4305953663701502218,4450068853925103883,543207871760652,543207871957261,4450033669553015054,4630243625345501455,194651372802360576362465556,194651372802360576362203417,310712679785004508343486750,28188912916191249418532,4630177654647834917,3909531339078781222,3332995813542218023,249909873458461736281574923807824300329,3333017807532869930,3333035391397415212,3333066177723910446,3405128181887945007,3909531336394426672,4630190850398177585,265991427100934532141828402,265991426992848141084936499,285334240503047353600985396,285334240394947768404560181,3333017803774773558,2900529273776130359,2900379739120748858,2900529272702126397,2900384137167259968,194651372802360575288461637,4017564950893381958,3441104198589958471,3296966987800660297,2468265085220178250,2468130931916425549,3333066177722992975,3693384924576106833,3693384937729444178,393660597946707,402469310056788,402469307435349,3405128185646041430,402469307631959,309520136673969680592423256,287759176700890805498825049,309519841453954130643536218,3765460118316271964,302267467199971058545215837,37783183744840985626974,3188911412866337119,2972668238117620064,3080825021809445217,3044796200899725666,3044796222643259747,4215745300034668901,2337513710559445538330243385703,4215751927169206632,3333066159469381994,3333035373143804267,252695900208841591641131374,3044734620731459952,3188920182920202610,3765464516362783092,3765464516363569526,3765446946993752439,4269872090124405112,4305953672291436921,4305962468384459130,4017666091199187324,4017666091201022334,4017630921591048575,4017666099254086017,4017666099254413699,4017666088514832773,4017666099252251015,4017630919443564936,4017630924275403145,4017630922664790410,3585298547746294155,3188933395314264461,3188933395313346959,3188924613448321424,3441152570391611794,3441152570390694292,3729418120178452886,4161763684406020504,4161781306925730201,35274102256442300451226,3441126189897173403,3441134978205567389,3441134959951038879,4233768524702370208,4305949251964783010,4305958076243528099,4305958061211142564,4305826106662472101,3729365358919305638,4305896488559987111,4305896475406649769,2139414284150363155545570822571,2079920626715704056644019046829,2079920626715704008259601811886,2436561007091750084027724614066,33945288105411482241460,309521021829217316309977527,2139411874859382312565744093625,2535586537648440792181857601980,2188929472002606168336065120702,227302258882196275537267137,279293744088092273029695939,2476175084216973736292715481541,222468621639056402794039752,253896560878381844193495499,253896560878381844193561038,295012731402221048802200017,309521022027578026697705939,297429992673582371053259222,19960169120815644304629995424500186,143569605772624238988365413941470874078,166828499292906827820227497280958908895,261150115507762287208286688,2139339328387931393361793927653,24352170440183073262055,17931472532025100451799034669976045,2060181287704068120257170524655,261158970233207414619785714,1328608592659095868902732495505557891369461,2139414284445511014554293717497,2139414284445529079530338077178,227305210361248067991783933,261156904197921736685668863]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 387653225421361129208154826180672397570745365088509116526810120055469539743719314246109053535816280208943984263803732870385131146889726301161960115434435347692652891590750345509752451584991221476894662469476488366512612218497867156446552193987667640901087483871869206605654407022232001858540097562351672003819243530824579522375008709673906071841939237044684875843057133856524271891181278774469198891102762477755105892971817722290367800751834614191827822065419654217461278900112377247131757693787033009819570380848707161871633007756414146288196832873926011600505038120809537301233722071095580701443870211077102768990541752113195364501029155411914836878472695151147969223624363392157818268795837897702385357423329525422004726956277253281479046100073407296417915464061886704678159743964069767829677241593339999770412461215345749479571717767888472013644806987672172076771961989025825498485482936379414855069312106042127597646774182575360238039823024549729770932466991536699557200127187768950294559379901192464109385983365494534240819601688670831708818957758126649334657452428567178858312108814047448372355828991530453786396866058073789263236352180505286343168832047585873740387487897419569776340199378614743488788045247927555868272388174024182767753013177771850125597893759620550878491915794133614740927123226736499723446989113367711238358327420916053517573602381498198198797973894864801588751031399231308850724154126665549900067488202965041701297854013118133653948809772808303025909005844356823669643420768547724923797756467363713464990232501278291474784836489294694619839829427361694281437123910813714175922015116221281431784476512016608682191172297290137568236153196063731775438850243602293927402534530615840292621524208694378844292803186149746253019432017602609382907147608436131884496611422418934533236456858292551316035440903554947277002054787935555781398090975388734133033680417425310969316062950803721670735966353557972021377900196149630794341747274809047589001175191782365302406217856751872493743672338441671014509053393294708838475380997504959840516202729328492801470112109430667117959862804789700905417622167896261209630697740757736473204870045001093218548589864041165098118904223097384483510799868428427833071151877084363012745607366763447555807178028164379334870023039047490415029682055094162426862191207158002641529146694586574477181144086687089684945649364291083944515431790138830146394232417916110321062901849414047551128476179441104346601898498940100386198057090090625662121709758866913305597806970014790459735179619395360375737414532762916797568680538234875086023077930097809304067485141998540393612659360151203721215473989541477251241118343603247872515569661420497536355276107893909214777703327116863955762625966242188650809591621791263310177424909007061593621619307402824113187668182962429607508258710335783667753440885270076065306212893629529319520893580833201037052685185984812511012820364357694162341920650199171772961822482770810011354076246726442788948250236011506641884653502496998891764825362002349116652164332411110693915819334464010834239635485983321156693226280839434716161352754206680705503656979066720418253287329991107764625553819822486939401777863130467557276685182673772070672724479132773327860070529517004845791603886260385780152791363133310316564486013432265006396917701028251581563850803409863686383906310775804240263709893690013718142414997979313015725853564745579537504488570865163998277786756412083969785029246014396797561572589182235405114339999327567259803155631898712866484661561894881339836206242140144529825051181429634063859401636960549131010481232811649120310536480435635542308143238047079974681957679734833711543586888750433847682698881644967809137634193202893282376335358974765604026006861125166392991394013994366287012497211900091882218067143541028680893578277369021882123399567506934034086197639803311869)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [261156904197888751336835584,1203318877138182205433531314993798633638402,2535596211121753634608466643461,49215224139784579326104443956132112842426280938117835834968583,295009779653006064391703049,355454296696384007586999477124357570930174549300820904829348399628,6277724370165843471061116714369653680199899152738939456039,32470161141624292919849,295010370038774063212284460,19797810808792143845019493331159599,261158969818808070590876208,1393942805972002060325963785051956774324792,28041321078955369515580,287757109908769475543452223,2535603468218824695829374126656,4610297368436143417928471366444942990471732287317788412487,295010368723722972020099658,170161468177813165923924059079623658062,1393954106114065040293544507804626042178130,295010370146974803480037972,20771544684762912596447036462615129,3723985993964836054261940636251,2139382852079269301783479732831,8519587092394474111366897683093212052056918627,309517774391616823043770982,2079954477524385385892320922217,3451284598551642012118139818834838145009441433176142220984461616925291,20771663609228546569633141534509677,34536322565486465272431,34536232504485276043889,297429992673586770173774452,286533720436622982919670390,261147459050506075830667896,3050356800613450082207563696762,1524572014448781902403053922931165847308923,4522067079435602556,34684058707055683259008,2179035627816958242905461049988,309520136169463166354868869,227316080436573298571631918611824429703,265991427100947724402313864,19960030464274294592935722260122254,2535567196014765604528758213266,2178953410826303723212551113366,4449939106989623959,309521021757291681923484312,2535603467923100116571523140251,35124870803259837336223,163513948826649093879038051512514005666,309521907543375366842174115,309517479982480116350470820,3765442532842064549,4269801719767419558,35273453658931121900200,309516888839801699788671659,421292557091270020221506534967657534077572252585643807692565170862,355451483990800298616953498594471103760656753341687517114372901553,281707020430324315832634036,261155133094205713235593911,43390417041273429834424232975804801991870983447362675321260730,32322586938345965374141,355454296402111937204450761190220266395400855488258849275709410165,77099207286081737588928190102886369853009363028854,332092513110903,210802194778583365252719905904921508570123400419756431420378977809386306980760,10385831768338971542009828029909915,696981374021534866810227271243581487500196,85080734133488141592428278340436249516,285332469507463889959439292,3723878399419406515654096604112,25732689792307539703701160388784363839126391652802298757370480687743159257,2297877871589615669211180846042,1637948778871414236089164008971277584732596287560576961710986033139186273572277225,3367337155829680722555200916459,696981374021505145368362236227499430136814,2912011598217620298207001633238697956101849345331406350332649078705135,337350933860267032153248837586340248205846658819718129821445180401,28558900489821163078004112812985330,4090301387899555467252321831924,3723878398533656513551613578229,85080409416855611595542364773040049142,2254113484646101083546334440602290145610746,28558900489821163078004112812985339,309517479045548845933939709,3723878398829110705291095985150,3783299521305050677263940307967]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 58180829885568634839254005481438476309157228877581539531058461013268245399256433184467151522340025188651483343502675287289827909820563914059466453549240062434622908419133585065958566506646334058178821964564133379661466367162198527145473693115688048151946418128119732990139508921631542965115444569966456069111705583570507597436230418659784298432266700861282928976544944410588736758210258130782341130550418535781776652120698913265859580352855177468603132053362485219059304507785483994754817040370298126636355603870654530442777816499218531723873079091285312958684293403439617284252269099594972974299318822662354540590897190883515340666975021300275631849935379185437629157528314398813100876460153647020366404009323719830424494798775047696564878768590934292841485708485265446458306670934982664033231637668741236146386614127404844770834874100244235694266007112000113791062216486908662966934074924943727888931668448276956380796896920629155782948336413283023144583577899549016270477571550006655621133755446734572322574426703291525824576809290088104990128307872781280413337124909623877279061987550948184263263295344652449975863558630372402028778597323646527472837115693780484408824703878314775945935402710629581665252707450233880262597390214308985719763862758777638457034920260308041011201911494102383483637485755552495160546244025116445469589110898412083262888061641351122112118962378027720367592189385539488807186525537262794369275701809238925343492032673452296877398106963609065846803676014484440726996193144040707581049428640194392942986188495848627430500442905360212225762879827077732550921384283581530726259925061807790310413319168648873175575108854434550026671172816970043269591928740444694407336990411187700237664263877567683295031589781881373692090151272259854854644221251666251868469734861220693245777441930187047162177272037033233609447801951342682958354737962040528824554830477908932939505005529255265021226636058478003314496756860072369994567826460598482585354082269016918364763288742236716940932369086252159324562671399501709042333063790184000318851005886477961716965022866375974766327432325725064824549434180000356950099960374239776526909999090967883661082044787883584257579770544621566368304284242146213720027749005001842937303971947668992196197249270945712430168770626522587122893848914710424030687100641798184436468657564666522364780059130772752057491055576758583318722974434414111763527867243550927907829074851738530398861956765589590820015432990451242835449084223771409910861826879919272026690025829318883386539225864342999970734566730686645646894450446218413229027668813776800004545655716134642739109954227436691273314326126520124208988461592557173421654067721187515997942090422985764512586156271140399999152080602224854432283896365611610579959501683996725233639024370971426120876988591024132196470313752713570425451711475142728088663036663134384598817998583112655735921578997612736150597868512464466427832275403873722037314977854146885605409842530813249132404649905443853141880543863046162134685368670904611895575724710486873164037073160321)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [137750454706969265175051622372359639618893795216387,309521022117588448206277636,12488896484581893238355989401732150437700094983,20771663611646397596335467165928456,215211524946524076824808458,696981373615767788967665741560503438691470,1941288267277360361779336334758,115805894388230813381301613396085247792549021727331050406540324671171353562592,1328609252161371889694249463030917960191458,178940502614072778361294308,227304325025605710206946790,119424728487681537102500643340555149297205057075000126633868594453684991479295]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1123398211248614631036679949382626719462764369470624335240623244009272981384047064393736209022674994988740982051170130018696347428038052910742407845185447755333346936798701767467905015382012591570235615836255845303901317917533501371769112254848035649105095287192078336690909038678117983567775965687483879067171805319251277711301178096015344124753967436789077799048225179986539317367356845712982216148906457510762747625335941920557075274940198116167896613723487368000272356608290321442266806647549643074099069427907723872562852397652098235123981383526455666805576632774275227121330632872375632802636615084860196264297216464332911159852728912729123268777276671943938149555702306996621662223958571763938750605835413841541314302726823151645442530576619919811041181596585724654705828694811292986637789952217611485205837117860350574949999683649917733105455607148784340106949324494850312361932547785558656480078965606894302582652839930847823770410518994109134408942035927317986468893708165795395579662777341769949065758647267032030452339578203452538764468570234804083185693157047766981561455714678376401992699450182904632908519881268419996549782793848150865557946798165464920376240685747594003575365590825061337657864327211654976255632004516868934402950370575004653520713944241936328187687435221942690989277891133491852114094809515005983381657571297898755677041499621861143077086745878451500307644468109306158887327402719464784268154084395533224341632747391019486679149188022519292630407512494635040818221973308641012093101914789965771810602583593333706890179265505040211226064456096051528665884773803977775372431678548830090087817420445800520995760105743571972538768567684728830758929779031439135002984525062807295928192390642386610308373221097933620168825836790070436718646582748237083323761107499842515983158600969400615952236389429299484796141414942745936736743734381069456996404043711156687147835870758812048149772639386381112311366216891746739781593278658469618121285629395885137346928904071569291263679129769484658794584961560817987402566201058724291140012521333609288262887383310256101082419830414377884349306550531352349800090135290224933807599869975018315099350094546878527383345124983288065629856641400750841097733174100893226746375740736228629406686649210215689126696718434309976349609088713211796733482669507501131122905598424834409094283060021982896814542720080041246265391001186366682186428134046502966801338542311537742909972685043871135088860964858297609888593613780445044365295496871794514137964117168330224051958688484907988528873227229018752065275341404355331865361149357193212208356360957310148241582846617331681638216849408468754610729514866747220016359911552713832367403908572737841865830088906426564440693783363230941217914395679222448871406336207055093143382880688270792202803562)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [14136461699210571943065050345744323520385388558294968177960945524576538116,340153398596330346379336707735789740715559367042530946735704195479358522445344,14688641868267586655085772090309472592084223132759054947184962501326851698,15461637459108129799278464746884499442758747337642138241363165214392373026,215211524946524076824612644,62868275123024976572206888,139326493825345258190142259691803059356531062762768833165062722700363134586692,3763492480381300654490599149381,4305947072536498051,1215493095128696132423991691318433357960720440083623554397361697315849794509787030,14085490831273952992521196487452232225803304937762274756061430134746761491689043840973,2350482379146658344296638928461004393934917864077313972293479370328887067067716875558103582832899767715297072668918337535]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1155506266026900096682724382064911682998695900815836465872141635095221003684933906111452140464748475639964611467631188366718814658441468342809234030217748632709798253081116012989111060248254334537073676712082081614926539284786766004263770154368431953798197118707811951805327327263850051427743679488026909137966276494012047733557255386724461832683820773960730335966138948358469843458046869406090784872103481416623631513353527513970848183011259848152548751858807458011921705604928597904571008139387246626621611139488635327739736041626206961708311197284473843952876294982039389776687633644744838927989338112250170638726345918202214102722154111872938702083203158005178056588936953055595940871764873213878644137747120031511934440392243928205991970407805692194895208450754774820265358172652064571124989747135373880917297157859765266911664502696779232629004275381690838896670458176333458860511119155415952560160561448995614680874770632144161520147298043127886717916859500043870712414799195801821227055775116803295355620223291452507706119701567312983683326509979753274919443902712448757568633916527869819343850535863139184709319381019021691335547348004977347382350715852764172547769645858797263104453663408650543608962871383885079185193265294883018578570289117244159707261056962620409923520868487882653957014970161390264615422029161728784224695413359895237902584391966146164761580682952779726715828312819027698844435767722352984425117174717452080032422051440426717577519088152013078945592302945122956508476846974388981229413162043790694084236859161041091215037903434429039458874845180054538252800649092399504251510562263856686292012298193449295172445188113291572190069864764197377476190987411405004166156914272371638109353865758817273572780510250661351508523234447968657133069754840454112389571375117149286574397593761405384841938453339553417220463457453518777843512238437375460998147526004311915839051295862316564730709757899126008487565177621574105807315278280019742374899265743096368358755435717994571114294140669510639274996971869006046239526582270475817819950564350746863623299446485724306555516866512695786482180569761975762159122783783667777610936643448852952367052058102501627102481168497354739849123073737199550979817511034243001855417049818672899124849812776879381937573323521517382609090272644806049091828998864617017309241633985553234998069481669675220877277316580238466656816260040942207736498763431191862113699676338037737078009535495246420069979432590003751452156860012021316951731316459203749403753123423094700958505761066596274452615168953074978938506565033755147619620590245816853623451224695335867476744997600692731759370241107108349353287750497023815171183228965299660425499465393481688225542407730331343941085643189519963536720018314862084588456458381143874734512904191344574119314098)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [22529295329206870525350839569524737789123930175958350346880889326729089042,23192240448983223952952221629822459091277114174914181300288537720723223733490164355093,295000774993570393043652844,20771663611646398244932978344481005,205710569274477752926418393172905150462737429761160320322026000726,17007803891961084468070957690717403049608627923726202402875756857430299049,19797493790952847463940204717822379,37164807302743822461997007360633857235017124614724414885089717,231601186157171679627863200510374495974262508812263585993704436252807669404135,127823304131103822519729315471750893398236710569192687550658920529001755559582102404485616,422934045750228214960234991493857019695318457711888425317846503935]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 9346313674323834568839822384509129841170231665882948839263479539196237031849980254162401814022042995451509730202849554735937837265646537502540578338463971637019655437357664974481095492958715002604155327710673673287420044193589956056158343010900206499985929188930290841487701244369135208519435278192111468836072955021490335195761089247812530003429504462140188234255343705525837992722925769214351943766498451205038406538814767425931297648022112653260704431735669460615418232283794304187588019529254046768518224658865974351509092822146830669117395207698197954571904454545452211865838380366266304531946901946139736859473743555169370673686614137246793463768178865660505687517590907137388135221687266369003469414623711109421218267647656810395886341259770791151087463190489847156986289306135385382024303276129631729664167176080712570515398879649774843773040200185420035239785272225021626445124498708708345594336789202489639318798083107298068331387235455713739742908875801661064933194647951865130219425571341992338780481572482529244358232479322446702855236633757033212487386395162071898114179755676202315211125948656365527318079509375585888463147942138775158235316564954493725101545011996979686186793346942201458384936069047895983267905349086339543085866146259894641820597981847379462037018172114029736357214765570098524611653412053340238400325443682890452214385648499444141451203860643077487019807598614462109693973348548487819280855240047727578660433939840698415346334801384262729424018748787995456518946474801992648155132531749165655519510423391118998046862405126479453733296782786619785096401655499247220366948635630248016550476842220472819191659380432886538906734068188887637761068712121459462519277110436436558557192891095562341351847783030250443449999692915714538159306509942719431615235859985122662098762399249197249695802325201082964250477148012959647205240531026483310877130597715431763323060561678404889078730729054769913149632795723834357525594348850014220912161991629565100842158183406783885567699524282473515554730455803887586337641486184840209094939365394360725126291165144044549059895909984889567627784201952762130542269086163378652390810643403426568128139766463922008987632774449106230850465453367409664430161679699193228933109573253185171187922588925847813722850407675585818630825737857878952763035016049329697025383298256239174328185427209307848631190159108225987820027113386119887909149168984728789596190151355265821990307301470640232643050010254456774221714620435358424195285890996790293865231692832729557751106269661904695396553755058127832372841977696094844906066325591545197016300307059047771399660995829551956812087073604521372918898933992149676854126716761697711727983948303264516017230165639828823215178196778813375936465407976413595620992607538109661139977370252560023540457402149666635573)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080896402660028639841881043818795610,20771663611648758941677901268865627,1366659066207492733503746379583384257024626,114633659017,115168236170,297427631382437072156185262,2079918205322091903617055216392,22499609326997657047245353236337339895446556962837403449873289,143571390723706983691033610798794298255,13417535360690767982757145348375441362286735314447703490874859471911419478615567815596,37766967671704654015897766552046749012520581686131526481105845,60427974887276210734415916623936659175227952936274955384584871660478634191561740753370986067255546879]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 30595073374733303909721091914616245233839501474114185116485809527519986891337803122248306329207627565002621023184257664366603312180873978307962667106862385658304969637676605457858821755022439244248692136970280600621906225822625462309054233136431816750115240874304236519119082400893029707779166649071054568066620180483730314894042151306053104011591529947540688231702421240419385846168394040949371743044538913905310614623587945327659535499957289561854358315868901019449692630244543273001288519114282711640666317038619766657542227283561479874038497292631933047877072349722976449692867521579539945383549557125340913448725593096905894766756093907011469081241841929016636618640248107469526394371420548552408208990722947509488964393577373526088630810289010851781898729172956766980871811915729548709837083833181460178489093216525477126224674917335705627733181824106338951644953360476139794132018143196535313531225253509657970982841205000792561230224154726376314582633849975886194192539888075064965699130779788227396657811297689733897169921958635496922917496307250224368858427980477402487277219104479202501089283377636112806934973639583766355328954727756925480735823946397075492481240991954311171755991628694889394956792639758402188316638024399806302160282633755067402970290023614893660315446379118092969676131821203943493711767916015076305048976000147271583506390457470759450535757826081719955344238524869773501681416145094036308407978499796683615050966118550085807069564122136842454092450708679745766591435710039853001160669126037954577608634076958279803691277025498063749918067082953387413634383911146153881117089793109484588450587810966416422544937851216786087847314129618678661494687306163148927185901203418705406108080564593187192112017118587123793837927060796318587017163169337299573476024807113259024234034119170312797970474681311961877282417238142616160424255642715933637007566871128167916969600695633851417417441654440853804628438277594764235392070309904922607640529902319489558518532265547828156829648347241216200675928826942595480205102866245738923297423331814849127466052805792198397541169405774099794158830518328104284832231838916569080069364736908962171728033698904218996381896350101084923495809127140900202973990373046393740538899114822599213602030397377150400610368305630695041124218979913777776986940966389610602598237142237313420731637647656716706864219457552873156698580581981693848001641452896751550308676415781072713586943094010452614935791781517429424970132976473958711678452505057648458603065221005532512183170558649728004384441820822412384376625126568220137540054945699961358361540408105745530921741765737945590587398545285195822922291290829761361112077532217429046424842358066968217930501064638241373289267668739613105539488286046763333964149999903293111478577405912810183629821098668073)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [20365975771641299059039754670265379,170160980676984584779034500592588051495,2535598632218290407782499505193,297427631166138928536867882,2535562346734827625166914180216,696982703249649489134168797501668012840061,6277850114117960733676976444286584720769455871323066619011,2416724941175538743136236754105,204065064717156546884263423987689181687096155423847504737479349438,9813471342456739109941762838562727475481957573,263307447483625409880937426483996655141222204817227948464613709004,1465880602580131108274844882127,101555229588330609163982032,696981374021416007640461382470852866135251,1685195795247960275885187625881985495176835202878209608909644901209325,506845536587908311204714276051277686445763427730451286662949983476,184316800366948446045431087787169254488525740722312254948228125982,199128551045192928757798516440017130172147947826946765147433522557,207357681039670199166949433636062136597008976841527524631092057470,28558900489821163023960917284541826,103900684614372487206147059203075246160894111660759752911902949032238535156995911412855126127247021463,1509923228002974015782429987828600035620818801044715725271848362366369,295009779274655323624330658,309516889110017677432477091,261155132914114527249061284,222460947289092198444586405,103900684492143366100768157014420189565563753779528307102632063823618944392204257522602109651198072242,851154407559919838258760413447217141560447815753918136968652487928368755709248487981289628830094756074960,188992544328964239632466266245347992845226814498382231314605569109927771243068573096531440,68358861621317325760046182136278660688499300380755844869459258770969702377054279682940274413117429247]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 55822216602698767190359459144329552409512716919708376236716579973818803438765235814406705583666484391980249557273708296697444590327263435251556745942893736524684704999400075999135789234915181613891894468781981846703845872936727146681941619044883649756075738883843960362353317261225651745376710405579669639052801978653626826745063872137862004421808642851341215864948094993772358383513010627569327556002702614351797455244639784195670969274687281433792898212606042663963760522267826449104191773672642317085031326115357415940975448346244517368976414626478400786969188167704977881682367369684390541533392806085541712657332304874809978444722904607825126570160493005933623967674867263544422950735289221097110298526487625338806515470558414890117719637909546408637065914954980282790441630220166467215458101403183896432100337511100760630426254915599083082670922451172700434829416403974233350803631090775438018960241310947792343984834694452332705879655103413472686885008595122190605631852446515033494562131690482498176774428082644632410621315451084321306009430302579298357951069193853021789486247312913066293030903213988695560399570668177727265889462892117779847336851890348398966625169397567881441231513411331392500206640380563151694529224306699054765878122519477113807267664801699696420986373579660438810993040032795402040453701355380501210147021293096881579249851160479003621713584925271710093371189429782217932287319994257980323992452429066054316632886940510947253334568051485575396956973401744736642471104583062604089514281749749323183094612732166100702848871230137777774733587605977020863378451270613496753774414324855214777820927039093781373990525394006416339268931788584170059888448410038576758378865864368230100587074956117634859129203479497978995028247297607052055633436576235952722618892745510624171981139555361551582668924134921599978153826074586589255145830002627919751001420726990857582931979912286940640666765171927067046373108276407827622244428741427348844415615213401471646752176064214797052214028652362654750075784360032682263797611143692302938609628589279580543640847473808258279300973869728615208104775236722276394268763233114764475235277217675055457886329051495066921911891546350727900141088226555210879311713440591194756426733470760111379489661616603934202844239213215283373961255294708863704065173845874222800496677693683680623340409247693271510570983970561085675146236220627510680138051783095901045182794563738553303130258685020112076839180730400466832876414741325634168160876090600304746622915278649340145199283237385428127161654513807196479633616367128981179013067959125343570151984935756104404026448433570976878398951022124330990242207250904703967035202356806035316687991605291100308750954503737812071918641267485893106242314423382030483528184348088217199986338079778307673878108684987764957204793716013417387921705256915246616185591836248459222113)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [696982703574168036743981461126198185711154,212295199244103834928933166024480261180340809637718569524404868662,3783299521305122719464814532156,28558900489821163060016102583031401,696981373615767788967665741560503438693994,233955243335930953367348563517127808622,22499609326997657047245350577719069236908085283601682251830935,14136461699210571820525271279753741394948499393979553253032270688548214430,85080733846266708632088552369308718761,80427056746302973590760540080161871537,3387273556539072474077889091252,309519841453954113463637685,309521317247553995839919799,1393963412008169172878099115097922611336891,3060294170850303987673142154940,1938403226779879984111465297202994679830207,227305210901653616742782657,421298182894696425110024233708547084149601986038191893290145994435,421299389471537190296171267768203848780109177366686216437788759748,20771663597138697861373962836727498,34536322565486463112908,3773510849090826670666253620943,2535598632220308038011507201747,3387157494051966757516339893972,265987294922151439010518742,36454765969963087648472,2476148492572930182280358287065,2535567196015630330859840886490,24989077542822864854470064651556572,866419994679006,79291638120817755065834043360287882895715547535079,10142403245063541571758180453603049,9813504042794500927569129015747376431374980857,28558900489821162807697973338232570,195413286874412533047081419573232760295906121024969165252257499179773694760710,5709671412660775642841675329738924394325792519,253901430926938898808395529,23964885522705764887638857157028342421580631971644101593014815511972239118,208698694233674632574857093867522316047,1257898213499503969488221263633,2535569614457565370476894115602,197483046487964518570076457068965455282314110240863850232906438419,3783443383182509027734415431446,421298585315837330817483503357283955338972272769938619777862424347,3367337155829680722554127013660,34388009956585592346398,19960169128078940508553665413699360,696981374021416008849682349984063517513506,28558900489821163078034899139024675,1822441188097977417226865104676,19797771170528532677318195191371558,15254194472805265256936676498265895,2139382853850444941256790136620,17525824338735171113240961443452727,696981374021416008845697781199944704382779,19797771156017880778713777266513724,85080409327713050205361769213288437565,295005647204031174551426878,20771366353693719840076122569889610,309521021180690184077530956,2139382853850444818098602661711,309521022045592426819376980,3763491271455481050865130690389,78926753485793679753387105771556256681808869775209,5174322840856977451371709639765039052998989676,288967807336604443114198893,16876708012936655694028344369108848,15254035992299359008612283017779057,19481311094466365249394,287123064924724095604334960205500667764,658865095573719212306296994030896693794678,20771534832029731627527569276622712,170161468306633891232992272972762732409,309521021829408666232444794,2783042754880701183365567272827,20771534851374907582130056791611266,11419310148911515955226479741719239709822769032,170160413363811540364402269794306054025,17525824338742845138919611322619787,25475964284228668315065503156459404,646566867849470996719045650124027994053331060001429390,309521022099644417903712144,20771604159091850724716283287852945,170160981271278016495393566037111691158,2060182498991701489093278455703,3367319021942404517527900805016,34536322565478410049433,9679204061322215352506456779446945222878877610,20771524945436446331783037396211627,454574999820965605759801260,213351479155282400882130539420792575924,309521022117447692461954998,85080896155065975563353873184518592440,3783299521305050712448312399801,680645159194544260190525862652537146759103,170160981429739171913475427244425795522,658853796243170527782358170260432634271683,696978713618273499355357021874203723978692,696982703006042657753380574843540115314635,14317775380219136732754224898269296107404810199,2535603468218554270909085997016,2535603468216824822681478059993,79292039664917705094519818824079170661832438110187,3733781910583005487027845093358,5709671393385995880870516908853320494477006831,298632719702742254653102064,309521021829217316310243313,9087618921352024595151562152761332,23854161016806259103669192494384147717548840109547356260408450263443494906,79292039670354912130148381206027500828932765964287]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2170908384143471393930304686655931013009899166417552189184520409951933174892154039886529917870835912828577810394884537467824424067186853745083905805690593661779383622047187447554970243424389275212342615731000710015758939221811133812112947980936233734441811195115763189944257045744988777686998884862947036312235859030839478567902608807391427524241975217180334340078290831805914124696651952368201358744197605587158071922630104410509436676465666971539835248909655647501283188238717097276342030955989214802516563765781187133513574116414528776009781041818985384501409221855868924272304580258842229882195896201085604972239624977218229404506916395713953573134045594194520901948290740624224556402331613498093046370454342052727242121947282850994691950947759417217141842188712999576587631760858139790180998056099217153036715634149974773807101188191890978769488626256406667897573117987761896344200073698364872389072375498546446046436745860560052681579476404586583826332680764173682628923992864741692554312956028027201377872281942899495533403854040717895087698559455873222969948770183582674084607527502831237628510440083801771677560642291219851928286127354438235402026859408296791665598494713106966495559199736994438090814925129881881820389248061192761080615992951255539653637440111534804012188869764307341471772584020607174664438014072434952228719003206084982457051475861807144085119633817343712733179685848320436116702748521404105382795203093833763839214668420310496389220873754016485013328847425993759594603148785770716589110754067355979911212668627458996240995548397815147094247959898630658872832727081917181620876501892904529579150258791461846534896871874958453749461663533922604403731538939237547419387667559446040899937355270149608689480461636017880201322350289049616139927787904955960956928887555839301814854957072916062426337747867298350002103591856456900933672801558997720720914979810960809176171461533967228256648418453869489856283602200859425592524010252660693290530253333503402036349214259343041403412928774208434201050621780357043731169513980609632854753632015440392557672747426263289569806743778805989257602527600603068508348002529663035902195960833590598926371929686388513018788011494701944290697503371333683269835175772224565995988888667759401834530083182996464018249766591793297519808182865823966320405116755269024979978410587512439365945891205529806887121311540514342192915553887232711238629391233873471675875901653174263344872861750943239856003241792222212654478645383788703095684378169016340422859013547742258535645643676518359860623652797328765330337265807279707640032283922153973412075429469582424349894862569335228538266688055142456807077497618306050618385855280729157425415329320586597172801314871961917355566464252487428906392528863908196836873274131564104197378608728743585530988561672984048637118431347904087990834016555733450821517082297252506416371469558024275614142750310672074049724005397572020377947166304001651437095251230587017478792458811215006742884286556552475550080053689782370970248398778193261828851723360488377159833629317259286082603131123177139316120708943923156662260362157701138043960581362484553700969047674361415086600724367361298699035855348910442451344065070766170)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [357115469022278294633307348585334848240090451517976456921982228545,85080409565402373894641550811883788417,35049202243182610560976807781357784,199128551045192928757798516440017130182051468141247823944159254795,1698660956830857198639019454297167188683506702262687996333586630760729,84416119937478124540912013225721747740,1509923228606041670004171471152490532770052395270750350561659750635883,27586226269960476249261733025831338,1509923228605575782379551251932076954643332052706327083530113211881967,390826574018301111085465679980822403458549690624191682437874634269925673949695]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 90637785345370840678343199599439381189089173825241902347165248529371059616790371445989033703900676946762754023197014441270062858681847054416333681560587757308220427946209296034513106493093322629649716492058757347940247589548939541151011885815421263586014108793359231075955064259189673640773267422272602482724314903778730890579999872781437533421474771967194887602662730474606980780625116116405126403740636217793129956081191534747798478510133770007009804141213357168711333710033620423616608660919370471962430850052766397093315750916917631911567314466853068899963525247716455420305424440426859635452144988216259820465862935108286971943136847133957662693712874253829394229813577161558115117240828444277436069182037091933976573760532761534414085424398255231067706607982954400587866980728043009442082333351466822946444597645311196661589106777199037863619718600755413202416738418244744547238980903543411282911605331183845423746019379650263632498263836080600274861175905709095786613574090119564876324076067980780389043773240613692048429548180513925680518857546296770089572193699106867053049208113858093934659536968424239953579054535446629763310856880603084091510383388239298176502156998052414934287581591120388909589334356707154795977473051203786745331776274033194987548551688847143036942517252140920425268318735295893954221676811033682783853055357450304843207549077710183096476719851729445365006433048882309629649872671436603197826556310104812222125690220916443473898594546145409271784116172280115845559339697318613301166983457095083998688251851771749083383503373238092549367615549216807876584657458806770461129907875410266447418478026067957231644512565025590582550845812569179225471817851989359054349813807904811754356199301488945516786756356202786188016724112914029778158834169766549495421609686628400808144416397495373726412591004121844099077744074275890641985604989843111952381846990110076981422939814349552984096443342013996640952039057243360445845774910123679350070678051478596513532412388842109295537147601920855188864282403767383300570504451037107978272270088429108855209612020684517860288189410630712134622717812949566258716161955047799667164760031332702696289108056282038898201026926370442824662165083365939219969044271804853011179202669426837801299918451191299099487467187978915173412320209571718084422292357405937667058102456566596132617443479952800573439069104328333903787163361320044272167384488062937090096927320587279339427328329897918571217578026671007357675120052940039701681907484108828609906927722653633991431734656291187176014078298292279872814034599531264752123442322947108505437128381852924158915933452114609236946417156504994119210103224634295717699911491113121272852598216537652371525489051769047311855439983278919290427053919558726342578264768203227586681120718882240992796897739763571783983081)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [184316800366891574997503814930456244366603642631930024059185060364,3387157494051966750932156602894,5122595577327896038739659284926900074523259422694312553553083501042349,25914941290028255351021124295978790893878761982788323540130602,2972677039846906667,31879288692395890236205,37783165745836175874862,2965939711843217250475735683255658501100816646817610858950535315643183,28927161102461859158832,27156814112127991044913,31879504871771583699762,261147016094469927641078581,34241048387993196059446,2965819590010532802434658370505331814513952907099419607620510867184439,36012007788691680156472,37783183533699854129977,37782895303323702418234,295006827147074182463675195,295010368921936332549577533,261158970233192013135502142,3723874771755891354516119673663,454574852319145377717312320,2416686253778207556911960054594,265981981647278481251654472,302267466641313578116733769,297431761831604795537120074,411049685295701477432810315,261150114426746624975330124,261158970269229623964293965,253896560373899528607062862,413471373767621662277950287,309521315283707463119887184,222465965307826231103478609,3723985993964926137249604328274,28558900489820425064035816133417811,3387146615047755792576671963988,2535603467923406563660082731861,2436527156283483226676721900374,3763488853161210035821708499799,199035323357208223333673750119870731898514507420516007842053424889222752820061,3723985993964836065257055869790,3525783811222792113375952395103,4278467070700948196155867683680,51428049965301943303722951224943513336852496928545689456696161,3367459261469784698387616652130,28559781940611000341638938524408675,17930848520775196220440383373335396,26043812374326155910078478030625637,28558890586300848794992708804434790,27748544975167638985794910595898215,10385831803404314159293547470019432,17525824365341722594201208133278572,19960198763676741543545741379394413,20771386279225018552927245278468976,236621487644023482079281198804541823857,26043852017422370636793523790076786,85080409565396324542186070927821396851,146889511369403379688679748809947765620,5665020908972615375894433034490618513646574453,85080734133484514815455886989712055158,236627572248052661368698637317915695991,249922448552422044208484159472370604920,696981373615817339213923635121848692038521,9679046146374939158731400520604048405415123834,12385470281424298648617239169664782700248831303699786489264772009073755472311504788347,184316800366948448603192768479135391602345687076839507045307046780,207356073831891755553757090829761017414052941792806830444871342973,401540878193847369628776966425403452862270708982385173239777647520,855424878402466,1214211236355329507125888161575528121031602,59621714433636843150259,111947930548,873017064446901,881813157469111,32765308862096431930297,335705429302945826111093868403782897700863922954084558754189597627,2912019821923929049117725151315805637461024029763266095147812517239743,303472260372298475667938241,3050387024349236269296121994178,222456519457936985014426564,222464193483615634893593542,286547592640418585009413064,696941492394576843570999783915799811251145,24407338781228270947039623387669421759703058592271815380933040647331830731,2535582907033158461037272193997,1267796893830773849479407360975,1181543464516921507665406432931204608482257,20771366446786321243175550312143827,680645160574104676238666171266141550730196,680641836936118580722468741052016205257685,19229903342308632714966078421949398,10385792160306032874743317551569880,357104622165917705214862741243361419705193827212593430557478181850,549954797872882535423000510619183611534299,1203382021391119100291639982768276772772833,2535598632218290407786259176418,207356073831798958968573362352803882706965147469415723260902300661,1685180983497061199383801258758053771374778485528976611659440386923516,5709682289068445465108438902153028575513566207]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 18393255092085217666697296007045894229397629536057129702063203206884442155887995445501764623603151172338142639900831325267273273471055198654647659844254724928045330832821128064769514903227572122218561273649675339992063668829585837109485474036558829151726695007146279880277667349115156072418082641201988508560575219871791364241228943270550467699028297770969534282331689077679527725814703262687094708641916862814182355431989423795030007884901924698499570584056563471804976074997798960226389087195704070991415185232996706841544483959841936937978257784987193141029997327964482735456509060047448326778139668684030606847773912991165819955443074643070448722550151756430759331317326836161335268151947582396969972203002329889435469504078801968734174789770504571603850675153543182308992742026593844941517576564402022272310439619126407927692404495952608152353231156415452383937895471527925592731041819474199474126344482936081183783702896383939226560777108388495619397151842584812647500364143466602373020538045738475327679102050576377590687800658054028123105297564016087851758581306650373843639944193015582336575814188644214756101806473933828000398947303403419881660213962818703052562379398736823129226750114081376736805704533254047712535331645508409810811149489329391079597100856486179068367319202637150866219453065533626175096218005346976604660434050744506776425163425481039455667331515362179082838013274425815272394573688567165140542398138347701823535473627213728816813617251692093990279964661439312034304860533297319034314750403088339556404993419657227411328477676072307986611687814309557292801972646003150914079304361702671450387515178000423047184839188719830641321774655950889649051976479686591538605842756093032284717571588008611697204229187491426172454547212450994055002961019947157619453530416023147007086234265573228044862195747797528934444961816738698825169409817294976785224431323658257792191401577269658903857242295921228146552769501777317974373445777447449826008412383338468197934911729181602432005703014394440517812448103892643694895844594041239869916882120967576474141558020521899973636099872588595345408213226410908427408319336088206247443551180164302300670255580724440935682312711287527019219424211890955240363227743187087524782840720673139967237520686211233046138743709926225191768928946143216912226400729412647555577402283780170631654128482071110459624963592331559446055732485503818167100509220256059471347038922687247157687155527397521825091233331108852083572040472056213912585963981304945113368194230095761606453446798944130552003510522925472024006513813117658989581020159675746444722285208576505970766015875015107874952230254749543904292619131561425010949653061782266795452572293929390375270919356424824406711178415422266231131543924486814596713511311756824170942767866231716882285594331453511975688680082636322546925947004566697334515369690023681784225594325213208862320979998834401393778003692983359036418245551155929018961714927594126869988703413543374674691167053038146841768931769728129610226116418607069304724278471882588266963043708822910524221257413424296279210441776857821250854854887005941574040345969453307612)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [84413848218498642003787157114675289103,295005056259649692946291729,27666464563740175296339029747850258,2436544082131896858645331500059,22499609326997657047245350577719079140428399584660478977563756,1339513579948089040129841248959328083926130,297428516934245581159390323,155538499742175933069696183466681719928,295005647204031172940553339,4288379048182891887777912216765,2139407028233919880201621888245,11419310147574498602906571063192827898444438844,162183340676215143111669282402397379913,184316800366948446045431087787169254488525740722330271545760865675,28271238217437646260972357851582789108469078086030772766311928694019907027,10142403245058523408777011075538390,84416120086069619604328332739973504490,33832327020620519832999479015529965,1897333907645476300242275524862913493296404069552496370695194545276821515606089215]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2969532657893460621579490690243834624942708158997692431211400633240012528345746111404685876156468458770249907107082317860905211104059041284414821750099898578918873143231845734057608622290592486430284047784701952767783201024369014467356795893550889360408140889216852199765525564701562075710603016418778253758184868752983732882254138440224037322414121674760481811564914169929771809212182868145102911659941874813552805832927932663276714168363857700021095851731297454206098444500215153505425842789502593606640923870406930130835763164596206990467551709360264177814157916770897675821737102174700037510839929583989329121343606205235962006240583455371969122942144081122709654431754511789193980294154103072359212953872551450099688797722536964958012145799321911591208011996358204183044045825264386559340960074902600320561581328654594846656081712450350921915165825566024935387356648396017152457088796029290951558317472778079366453092556451955587233352582775649500057833553049756405292255266375053855233311899817207356897981382774096559365464418787330177316788700823016941966364967929206853558797929143034912814981672047376159665847252326226632180165787673756384655797974480617714161930016943916574450107321775177402023035572421793169249891757061962133336503432971077223010589233315843546636935076984508746435250916527374607113248757090552377565967265600424242016580388987404240803266675928884262739204599019688280669699741339232293859804907279182497732886696733978698689225927838355913132869102219916282825569534935856150511497349543309402794511671065389104320957577680490162845221607600707446868509528946058323707504295415944416775631118234028502920422862263495604623994721211840882316851066404732307735844088482035198031073584513621558019958282611474813771892057522491086025797034079167817699352769376167230226985744173904767114767583112548971094814744643698688795367416382633028892735537601879904619382218295966483098810265426520090421132535322785089443679702858735092615946983254402651534651758022682658443040673104730830990298380281717290535292543961033429024702005845085960813159154335492971090410071760531215373325953465967375782132471505940511332713234966230274781623730617351050192798724362973374873188213504870287376580151093798236456233359818829292803288002533978491006080743648332884431765598554743621562536623757623180413712499130761865824834449428231522908946570835562769569440671924782462697741088756667105359348324041901091587912484194717764044718445619984503012209552894747887237402268240764612427073112335006269435028284946487564303154823264267019158289651829179051703710551503757983506204677108393079320934787033119022587191529408463920297742658255682141829885299221737075898250174667788646431873767866809224622588602583307918227428899881430834965260468740859494300643637642521245261167360022238493221628347753978982490798039637405488414486106821550460228436234289579773145773217586233124)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [421298181325385069378379825830321722182994025483487877702221225578,22499609383868704974518207290729201062526489984907965553368770,4129922732009881355041239883459,84416120086069619604310258960319700676,1624356272192570948028753010375,696975387951878086046796524675807601909450,696982703330491886769607320324698272685772,525619979149006,20771663611648759716404789316116175,34536322565475725696721,10304702164987346168193954175966930,3763491271455138766296455208661,28640030157249989430477396732698329,23123214749892438353622262155468514,295010369642523277441130236,25713755242485518927353918544667795857837322482900002954207119,205710569274570541838584710297077316082353345065673455082305675162,22499609326997657047245353236337339890609673038708376741535704,15542270168774970071089115693345638648355266930944181453059892462354498880174708678655]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 86252180656100191020737369895510929424586710967027606091787612537022767810580604129982167455593835131979370009620795317929647201844609381310434481643486250678465135299060199477869662691375077906030661038273456165140233909462431542854480315025407000098261979881397976427209705917620895353227805714874345038786598942848537139059961384968549831908086054501219968937026855633989963112452585069827373454041766913043300575683917160346931114303040583211726045253532413371555021381693202276209094913105197797327059785089561626998027589860723833983266738858796269426020721649910308148460224634950539844666028486074008836650338961398122916657849525844492298326445280292876796514764337275081774782962636361953629645384907669116101175737773970675745193322948969572117896305803643809937651399848936369663157377993129288297929455697147608008864754022661183789210987911101242488369996541624294105987781868059342076584488202953790489627937627456573703595490953963024460466760243275252646688013100142658947795537433810778585610539406094241137836860536768188671663612932290738914171137677168829244122897598738842355655710203756143993994236061985625154139392759990382441491578220234513953283087256238454339440043827743959728196043044549876580447517788660916893676022661705422915426881235849380672358651744069995225318533204241879056274580777252543593469224241603382214180515913834830435642913856906963723425695719787860081426962854520603325834821320655290015977844060237347148510214290805938051010688979074001717199570074096086810106574845786776480455166103869461340434538849295353523584024585016855944359707912720533764970710156966560745415626489090523153453689380547673125602102771764038721438302490065318968872732127451227300718880690158658466562725219713690039742136295687631846154218444889831712311646009043972813701893655843225329235730588955611468226471870172902062693797464481386492610844880074763430376824810510271267629084814990768612350393121904104732233822240590323963203808405028586990530584261498855666874271162031924039899354731714404767596958935464020182607368731759021695277072267128705862640471974010877129515309409196230355569968077941290524214635365454959776049026984949744729795547099335789720426867145303837833876685615095667208426144444005066277839379861731837352325838836669160412693502704372040077535979622863549702536967933929207334000321799214310263982381562166417515682868398880383470398355818548781708119050625666410100539871649914781973159683493862849212259856189136033533563104429924395051911293229180987409674873498023232338448905208932821166250637127710845769822009633272597465451760086040956275252675333821035305615082149824848687402143210336845353110153869151128384980255744897793227503574388509627705841041909046566018071776733225698502204499555283220093182738102679906657547707467303476310970940306046371103822807357724104731108036885071897429909285606592494663501)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2746534341674518682525067209194217482074582375317589385239,696981372074324498775601407787229225443353,421298182894702415805726465478613825496161274439346794176077815834,207356073831891754823006272164309558312210525434665320616905072667,28272087475505926150722801450001209897717921543830675847157083850253197342,28558900518836120690606541751967775,10142403245063246333712832389963808,2198811229291168968606778941473,295005056475738919154769955,10304702164988674459927425531797541,36012007784290412421160,295010368435477202705604662,45677323475105487156698777694794961845349824159833,680645160006068428930598648413901045031003,101557443125555262396719196,2297877871588480788506247716958,261158969836807070031831137,162180744805114668380779995450946642027,2436534405707068896059181260909,3179184777706134166669339156590,295012731402225464567685232,12667324224241945682103595378206967505166459001,19797771156017879625717491373465732,2416724952244666249195367850125,2198845085706867772596064837794,18600150104160302142755070527573319864303673540,253896265442083553451729093,295010368489570968790261958,1214212566070271444894649358318239615049980,302797146231555677601217176976941253920278474174800331581734445378,2198847497065253061516075753795,27156273680172707111329,1267796895159029499184875364773,23964494577147000450632488909022938534912146701682657891651841596552831401,25475914766627096899830317935682020,2480514221928904146835439121069388447698608268552555448713483353776620,5709682307679584487682053929564520142815027694,1363677114937283756515656451268462662844879983836034499668867498644138887167271423]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 4311204150955247143608675159199476140843937327905608635465556292260226281159393511682606542186554368640709171639688091779090793378247300692576915246440461028016811732539596062162650743110691285293398240535807703198542388455256197699472984948684053595346800778037182854365788292714109985766613043047785498783931808434453696397517141226310554577021321349127685411823211713412109769286711298720959492252711089478243481771330786108427368099899982237628948296123973287967600491159233639980122837242834763046404145508016665886835012419693455748445328559934238176517601024338321727493342292986694410138553000023087061879477418100258589042608510882960979968261681464037673882737557194023149590449736180012574500518876911826004336176033797967182529638636278728518134651725872393247711891108283872024196399256906854979488657179658526898189907710618167921844153198806574719183395634442291268944642802712880454284705565523913144770151077299474687600516094704407306248684286555416297625937089082199262392268077207529970646647212814614188375523627770708750185209197518611067730105559544045092371657684980006425528364612982073420798322098917477478366846298909564178729907900992106684035039015330895495212796606184511254279859480335734883184282166341797145647310690443972480686949082017021389865972295802513970047723815427154581341842651901972366394984502790700024419790542148869193264121265104537961867390558671690092020041440846771695566873243735011014864896332473320684604395259167356126711987572380755901377769499861452154696918827670626262973791306281666627174086244593726839487643563469315340494325562023709471700316049623224409439155453187614473509505255052596761569184733875356399522682414989598152470510378137651688192770961996151339083477285726418088517854818842737522925220384698003020087065734130896551060598042544111363818436060438420356032872937683140311951046920273677439761543039516437596833006838504274673834486015638819808039459079710954534992517599681997758849861267730348338940024435396393266274038227619221769853580491575145148705366340749288281713852931724642497093483144977405140101614750613402521334114789617441161329257192412854546766265167242903075908695971040605558691381945369629010094817206586869425610225697563682579961909992162273639744897750128980468695687222348181079793316061487482356671037059109260193451523073196463717628494414166454054464190104429377091027226723723961909301995228215701623777724438329747139399774663786408882230395435368357148210156570063156747027986310815981505293183390966446513171384746910275283779653781706090806592380536662926983656972498361742242328189830289450780263288225159698601296328951892528523007943455183430977349984536370029054422658476721391914638343708089917147190625419279781112628827245667840311211615939596430563085352025033852664662284293820976801878276485704454995060331913531302135679286387300461223606425815021789557672162287232010632515448012137672650164191048773844277239248897031542604195699867041974620394574937704)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [4129922732009502999883097236013,22728766788543378645570,5174273840196140638146848444553437971133129424,36962542264594198078485178746614546166431155965752199648568080,3289297810192769550270146322620468559671800103725000190896784114377518,148226447592084869775325148184008680255,294996200885657632695411520,17039175239502735727575826860630873,3289297810192769550265031066889810399458087206810493200327988350477162,1725635715248686139787446764085699038861220044692011358685667581682573,1214212563636124828734014157372626532590500,36561960238075804327073702581220056841986564381603934126498726,1725635715248686163733785805567972152285007673130195276281251950420905,696982703574168036743981461126198185714602,1630548029748448231756132094615279365558893832054978788997168903077977368673313712,1725635715248686232576358930402823211351378033397990634154298454762472,1725642299074990551372860772971777746119717033609986555841647342969850,948678267110742513763685249124985672315501244603462027920027085151718343210099711]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 3614388578081029801724871523928024942346015607221377612571940442211132482431380676778049276688774596285490683898374880022948930104438913181652957187987328660191723312906794384722421245601639206434864736387508295906619567688856090154854302674127848035871897683365119889145524970455233681988767487000645712594332565203961224275941916097548387273010338464766265894614922605671228381555814730066164696108114187718878192762629317852504952122590861486107762982137966813656508691424190404334539180805676827156550770075022523090324109530272468074522289451842188344939502819548630867951305860570004271642080372570200895293610548124565933489805450388109734453547085224827648337681441551577779863974148004851479343664624736538864120290169433378488657906555236863315955009467554742355654582954004834885041923720814219751255930378181751909381760796146038903790110976542283820316354557652781532291799155240446114832603384289331051131299616097528979777805968694829894676345275024129867118962219075982769518198963444896130729528596548646530045351855530886949988817966238973690865081655221420405356333007055841160968658190089368245227265428915996927863227563864026803398600241233088301679984705290330487242641010145873359771676544993125718779198076742400700052024239898186581942643240742930753592059996376336808516457138867164760938379784950005635299079605914128507492910872263001782382524696418187276340475420187295447851745398786236017633834315402679920902659735415827162244613953156114799811694868417212535259745122226540770868026840006939390681736938819576186541131041246708743505396125000612508964718187741952228991599343605518848847422714335385654278696193294407383418126420520797731270496336873839742303573615829798685037302236666948631345171586406916023619186432528194274218184887642860661138823244441484899427295180591068188555435818833143179388093075910597903514752584753711393926942363043195568612196404040727994100225247336252635285947995363434897780266584346871403051739169960108727256471478036687935596351196072025596953935120572745803212284650229489671274950523044822086022180152543001447005750394752244612087065286914193851996586494839538418435530683435716476870228377791191878602232385103654577111698434668457778236615417133532869216750312375180043925692602454973735345067355837093560164229841964899580138312039112260561250326618130912597100356544746613317781638193640329658504556652479005974100457833633029191457758820129509107664720326859800553693513300586509015132373037759371220656666400842343171730955172763635094353135014218906481955934659920333497924110882441826964749023969445162474507163332014153197733039365997293533204020958987839016145573823982623519188992208919542632484342191120774489252269983585496969978340715186559389371933193151829733787431806570908630450921724812935152933672852882228097610184423605159026134201337196543041832313432048934199657786504282413698116208587931091935867977706383837105)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [230931693194456982004687893,2476175084216883637907594044503,2198842661361938574202359801180,170160494612280095907264490448736150877,2967246637421741020050622767806308420487108747964436637125,23854592354558360573210520772489515662437156993869119831044355698570225097,1685180983497281944599142200380266290691974538802854341403237312554494,696981374102634783782968881887894346556927]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 976799054094811306126318185102175775223094459829794266279124986727607342326930813392690112266565392073844840702321567768217158417229738268761282468037570609824739762535845394410421371143796452024697697682516099496998755912824463182033818178149065134029147782100676078232969376298112424548702887644457685757213160100567541149021867545117961423415592531787972455695213254411561352190855102679478156247411241466511707676849914079433088278258594293497629341162044997286472932831670282379525186638883632644569046395302527016209772894861880990869977425525480291976321765071647959452297435630300470029266240561512454222608784624470955367295498931363753740338401857848872480654014819952297310075957159715952951857846325269329167754359053915012996845070883114839838856966199899500471938065169044888280917119834366290748453944535512270510560508823549618836433891881555775455529165156531479984858012059732098552726111787756151814157741157551828711823358404479080559506640410250302728176157943426578704355936629722439169058295591167763863572304248246271175993666614153269052204933885822719228406365975813635992210188558907892963471658326764733653715229330999667795154079202002295606919914246994934049578058727044120010777618893958336283495562570085829554442804883194698372758364582564151373049881035050882765581379115515555957516664352016220530471633370184174297390875165900093301159247971415113653868746347632534695129115741495624096325313434805363209628707772478764694772374284146130421692569784211845979664997819522023280274797081298585459899823601786872407703096375176413735297344211592354456690747233363447971362228249137560401598772365921796271807838002720744214667757242317033037574043800441107399039631844662803802404509674765667543882201845472388959231611380519122867468153878512808635774120678362702132029934208622809560224755645580708151355983273032934983457748351515420349782840147571179075987368049962771292618661160766118979649216389867108774832194976134063214919900514747793815449956918977390333081190252344199837606280549305795180823204672329841001697287435498997695926396988573628973172687177015402599846413901579910434937896493479598071271425235373019548936055109064879956438972766912066790552480433731875680329946961996857889815398145045072528828061860584868155547636618642386795276106278325107872078843488947021300567051753315976657431399017211636101078520224942763832237841640806874101072087889254911188756785654095208581276442961932395619912456828545006147003857002666249458137435978371393099104672716779476739239710398663846646647993877277759042412389534401546507207834412616926791987888584591693118102515315518710254602466571691852897695291602787793221867366755226961207208698015883507228614989524543341166628466612601762466950561469319101080314669432557336318329430012940955918)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [93508907183219291789198108674306291325853522443085938247919032239392441921090993937024085332205168188,4288302885413498270775617021541,20771604043019327310904456863999706,766336932425644071433388163539757647185888242936997610,2746534353001290187202450855530146424726789730951754082249,1897358339054548347995732168022838942821432243040285007546978742278162528195766257,2156256384372692548474198232056319850113010,1897348388282496216807437563101529279524397943934005282838786875563854828405188607]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 56729501915150525957207871370821467014899507577776522053305026348697166021042937936467660110835224237299494440286180145025852490526170961603225995278794705187677992542837923976458288160555885854922158151690519095835639861815979383843579884539842294757687708403252341916357808761396350679176620266416178890396200458331453179316869717462426452642344072533500314394950579734165553655124882717119858830577312647224638278288204045776324872441413105594217603397585845221535533204720653191016028864212679701080194147096665847390690649671142406440735656561729031278463608159733869102807861536547048212097887374240704099571969203156897023930190341084269152209073476078947281621942213757987641922671548477929292675499257228166011781452911787301213101095555910255198168267085917150696109789598407212337888158386150105613645940199855238444988657853741963660217124381012253737118955279866362744267938992792849974591578499812296265397754561657395840689308722103115927960548805950707637964073442696069708147290893409368338098228655467242238783638997182146695422340505857444019831347875050307749469249003137346240003282805219761952811052630854206748985843003440971470728190894465610646596057022370755413105415585710166378521030425043371119323937848416307124168266124614344576577667398212737721025255344453622503969479685657849308019713106722421277510547925543090943811645613355016912735108185238468929557782674347321363986378341535860891011532765159284951025145772949059392941090985399209869031592686781215148873375587293414279468082512183413522032870180196616268586823428636628608565165468041808294116687531193645677731558316149727877338588743432725766878052211492968924145698344167212997515518885087574634757051441250790156304773870296999150619414975992647304489964255365318626218628236460657898864815369087780996062661446705761306784974474399410871857178861231432069162416314136837575262617637100210748205282293737286127637947465209845721220279528404940927449336812641750200655313916543313636720302717114306875575450197306961314249975799166493712573348691367145914015446811989746083959143736547802949212753722287107574115346375212826593183225071007523819226670238690112688213105272155830232528131953868507218515684666972709759722455092010212188192255525831517932057841735221171161498264252709881442649376862399154534108520964479476001749876719927746065271603822653019716076776726404285289563552545623011911114162886101583936449992210540007239846133456247760078422473290937804163996505296168994631710678227481355419619183005092405696348230444932723107534754983973439146103300766199096520540887099690732291892051195222225084819261056546918103949515549395404440582229679490657468535454380869057373092431472168524310867692083631692925990724192362152436950634881402605895309870169024367176116594867195724986741079650496536811548167901380)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [261155133310233358740515046,22499609392848171034279274820172640674735332875697209699920211,28272033535864327278462960461154884267520866210919149877425791316699572576,184316800366954439298404187850197108506474991120937076712800708979,220741039399706283174165820694509278659036696875056928968821042168832324987386,81484292099126018373476685441532045112219957946879]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 36422537545627280479004753805172232110997154120402015508365348760965427590076829914263964264407629823176538214937878582616126541145143686999415411726694738339331634351597181472968911591003641643902587866300600223764199560789032059982773443284334521800387377505502414712453966442629483619264910423462049996734514194579741880899012351196761621389805851774030112375048142837288725357385366677680856625559785591133939479098354776737110752057105762980572398837578196738262184314070284149756079831397860637771040881382281666924304039003541271712942868842479203870072437160558905238510562930028377871290919682695791236028243910136000659768779076297186048377187270341688755709502934497279228366282860585993111155461860290699155263764980728986020229258516630341421320143140532067395735822307643241771307926344243483627099251696436584677238454878236443037816259120954469253633781797950807644911007728627771378431038994000265038897362274941469043350246966904842471059668254495365816244328626717017421707629823915135536769079808041429458318086167604794630237479894120764495713930142007804549113503634890091063485739630544649540980663435785712829195729937151813389849939826749862434464021101877500440025356590404001871140842945230037543747495743561995479891062555401657505320430584002322364418951527201928267798792728960477307745209315039740040061875446471657993052026747259732227509727780437281948006927839398789437003316556390703539344587061807742850765180357405661547283286317851174225248566399602587767363337171392040119669817306115218088291078288485172746924104040351919103360384544566647320306857156363559197295916341846142836881691576216892319110958446912715071374605132801341501739743223947886166042845077027214566662526107394420419363749086441781916758328800953287859673258441338423650426459420133862895839591681119900581590774603299055715054995042666191140478520652765815203116817305135205576338926048554431060400294881643726016613931627853342822199737537781264747288491734125991341195787150447529347217478496652073475221657049351711334975152306704438798886690089821592338540128924301355788303670784383249422740180730368682502010677382640324746769892139998175823450679822873988137562856040119370333879314931022584611684374382550408856747452392199981415174126173148390346211876247291968954465074622184348240141469303809401720441262007467602645969902018510835446548706594498252528902867442950424430103360499329605067582157416077855627619614666625367038161286445006506068471407163846709724974909529370496809057664650908819462878132439737179041443166323200469797054343724193327364057749902522594960726122538566494326376140231577916372700401059176071285660971134756109093178705737628139765679053777532393384276582952190394879708498825858943975384765876570693150863406698167757980789064376828651203870262935059067641033)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1677069027765109367660732376777032851974826,5296681770657066896126380150089541468577949736184276675308,4288379048182891887777912744800,401525611595758142990786998751284252416850077704596415618193222655]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 36203241654250694964558762742024282981166054829486140529103146435293971993559408999192870788756677444374041039444732633987832269611737438008246307825624543555256218058619129001666144178600027328203337854383873790451279907919341933915988801331220182050773452969843384286034287401231602445578696499570261666990726026729898005530586630790495773059195890325877370392622960623536168348633133478910458615211853001914761623690546791990266825788195197276322997647503333084381023257328414348265960623078145517989953142788722668552220287907032331065258984061839784988827254712823626997762688598839453944595594656116523546536143718296670446220266687669798909630168466466371742874406993558632385200472741692981711032140110817746066597359251935976761003195114076272933390226688936167118452737890822823463948243285333626819538732138362984156390305734519123180329658989459646296122324910782971818234095752096199216712247740329170821469889151966832975194147602246304944026724606579901117294568769995053513766169063718302567588137565604309577958328511899045104957005717632373294323709759467837402164615980762353433487755690516124876421070729366745525081820644380090695417057959805056231193916556817748634775952897465382546976752357529280877285916031446723486421011486511181761523085024130119170646300801504143015793191138059077654865660085664061815939798138718611345202263127386472321038749364738187300560940561336386397978429245491783748927205337557083165479665046942943289972797481976836784854280478421505272744296436411141165794348641592949754234774071988626688551156166021579943623228375981289421998266073198844288054778823648785602707365836039932418585407166651525681119702914674889005100108393083185020149146169316717529364479967975228195801243904135674537694019546662711874499483709863225077636505315349815541724900343426506231988054066440634874168528126207979008498674035890810570925729020625480304469470942418773814079775118666913903669627120131759013834746752329817266555426088180169778052054235680879183529099591171268193465731447395604091896693796076064179277153413813587813228336939837331551743785467498390469073097042976927960917027239716015223189448394652219823147057653939498770175725696591088275407910578060458717949944476466504686043601255455712646716761155853952578505068291588049125965845744087821315160916509217152285802265051166936704924556606753196414975882936445832594228640569824618687710561339546950147672240299277531836024203685534481841676604829729823738953583023800835725222665383711822038505421613993861419501654056177511916714067737007534959579467811179390522850497425895513957780827401281458583643476238133096729793592077130378080271390856360666850508887461960151975335327598047952637514036019308367229682948973596809299549066000711224056640903365920814225879298513749138924515278577089820376868)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [22499609383868704974518207290729201062526490002928961132620815,295005055755220153918581781,85080733846266708632088552369308888086,294996496465969952686631960,2416724943979443842336330509437,696954784917943419850766515666373256735880,170161468306621801532326334147916164286,933860499295690266544779672582828895682876294319833426990070454030058364976164179,2178967915869959563756218248665,22499609326997657047245350577719029613155126446612871752642035,1712162323933340200496349395989732801573187561579339668281506983767547,696981373615767788967665741560503439224317,1393960089749644486015144421210476147142143]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 62537965312297007139791652359038118661747704674007170330125715626105581430458474488733320918731245441305937233241604865222110802243175680315022701173012927681070802223846444214088610100830935349731806622186581906654453288820032361678498591243016942536541982248912033619566587575800764602156354794321302236371067419920837571396930778302370624835176855247583990116303450550220703693741224661474286917611676725894751899307183889982457840408497155888835627112818446332116737830442248808547568904709881736174834900338791867991326497415832409985426763203667490270991888341804539344786428216014477757393692109904553396727937567368250075383733595917100450853165241147455734437551664384878259273783272550944719350847532048751944097327147426986846985508115447225130916749204396897132982650842481431897088475582227680554224166298717275065870217597487679102835900536718201618619231861306180504717692352076418528660765861503523302470717032977205925932706189003362529140124815986362023573490792111939890801807588550431186947449429299326477211743041098389087394266946732760193291024537107348946955195346112274272279146964569744478505500474990302646541029038051633387633626803084160361086190062416118818341621628082994447989916014517988212538444728725519658396087226166590404838486490383679440813604375979306910422453004076195354838296376158005461342834663883564929448009313875093729614068025338427261814769605347709452846778016324690105548618412943356602849353729177991828019009179144918530914736139314038805809431061927392736217176944763597918744515145953647838921869780133291330271297306583040352798489590528986726955780952243812021509783570813287536813026257654615712513933454774579886233295491801319050683827299253457981519568054899461116310293814278604014121903768019777889027685533562098078313766311750958599155009201077165601334042216931582964633714250731497882498413931787985608025274928300179899543812286345078253591649586336515518748121427575781870766305806989560150667796309930767103702239523027982442644704980764189122556918048024271966221093121596601697211151817474859018406876790795167209752415076793887505714320034017836200571663965031962620747070490588643350575851029615650012743315256562302036661843471290445336175243143148417283851389954868676340541997592155397888019224809564287249177881810634556089182907702378496387448257209413826034663839832510612306494890196505067307013018614522526839679849007371468188218377886327925834561126628711353072961121684556126780808849883313224491181020952906608327682148345121007542926843807217239782287239209045258469794936295216573890114692313365475519179625482006160395231599555299287301189802895377758821578423942209068411033965548581111632647528872269469974313058124474105456495818508780797157718723326849305110036759654107785213450228180352909471186815428921432654050156624787307310708815985766040303238133406209629000625231894618)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [199128551045264765582492057742612546036660580969787369175554387593,25111153475888397574025682760039859881891496378252451220221695,696962762638974782829834663941942230937344,3783298307951453974819004870580,24106817198226528651811956452326633255315119507138205698158565,24406300703154931339528372530792950585743124820546830919997135644499832812,25512887986953145142911173283125150532522047126698149429047285,210647082946507221566870334642161037278464926133973917519298621436,658863765777627757748150902655002370043903]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 3373926384840173336388888547542171446528475387317977761797411879489241484067153321428303885805239027196254370481556905901018511446086022142064929389793277318094712840970565548538096405897847360836481656808911235306332278965565893524942773367789859588365143719419811303969877793294400219750707388898340530182430621942183564384482717243565465377128994594392441001423353221231638803087368676064322050693406441533819764242845237453418575235170295942504396357278413528764636815978748154872412791186529219013405786749502627838307295949656755449038767198259457590883082411651561540682940482807914648775171267693308732382167948794705303973627150257349805206154839348305223242204839150934812527220065549182339789404769960960304766093546028097942862019889717523199741262384711106282957659951721242988401261857165103751197232764361277807808169182195160941273834615447642105342980190620608539198240824910573302824966527060133090496512305552782244365045046449888348921860429447326945388585081710349036157236039737714873830955346655191136214820068814958633673633600651146161590650520792655178021253112891984040074515218863909469149679572532256392011111741060607118208611371904603093785638234417228670673450147557736405402593030028350522610916493751442825332932210112253969717025812715555345225083543598067561316503883951883458364037805550772265696427523483357561751536436661002790723652337664186426749830989203798689041655746356549024427340921386121346235092321662852035453955455574012798256909046298652390402994670084289922092813136871984368458502309776922906949529010390762686269890237225372127487430768161998959786511376396443474761669704652566850211499743768242773569733974000973736464642765383775505491160655212854756227973365166804666653596797109092648416964664382680130955057535469988681142356099587474057334922862596517350348997646987349678306644053291660999266562806311505418540137668279182559055421425282825179026981410039549371923527221730859048804690948666073018398198552638319237235655885951723676949342357415281760797075232093431406731302347649457770081453849439611610088007927485669264481594009647783742124964793356597255529997151124417474536529534640085578716796339827759916768971882293866358297908022697551698511642669256805150990502074286186007643301686093212491329209744648951586595666795200520759225220348292126312280204891582168763982337656982106288739038844728962269622691065205797971421656015906595561042561076803549189696214636272987422849634534906836476362064033378773444324288398556291727733712182859450183743309244778022615294707239913210350283736036009889332109483130316959321980891233211690437082475250479532335077435282833242744860865852264115687924445246544705090670428084582987912340603389046819223826388116233391957098489375303904102360654155805871283778995727049233815527707678556167831955185430324)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2746534341674518682525067209194217482074600396313168638041,85080409278191818905044700130189013089,696982703573880802013427365412065288122483,295005056259504555800031348,20320898284244376611150344882475546458456652275992859389809013825280078021,426765720950691656703996198,22499609392848171034279274820172640674735332839657417564680582,213351479155282403686107757792408138155,210649694490590261793410081050100904497672082297440437366730191312,14136394299343904042005499227632910780806025038733447769258226125032059370,12549820239294524567067021190454703558547563464325863884828276614381566535464341792824772111299071]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 37502932350440259136026999406981521485402981417985870852962866078347657540325835194864798157271128635198352207178842964745998305106603029709070684226588495705061380279590140695215521156073829085627523210181870359586409635958578556913878635665654945480098152360151931874943648044107331397265560479298154600456034212733276339981087953351116947497683163192685950852092826865012754501650746134296412797494205759239562434344169800357743943053910435976946163873156230275159464726243009569475790421572290879248834724103104648107170405921630814364417338414432507803342478517617899969841579951587730354677918408840448987827472141664792872190552705052407914106010781860738532894315031383720112958126851499575101294888986082337217424901104010087287483592259520613613629828075657592138402071103830428600974263138176465175644214422346890304082489234580776931211445913419730111058213972673353241384472883182354897630184014779030330884042970832862879694092246286510928950311235241615071981980946191407591280595265561739948490219186498861153970396637811989179953617421450918250220326640665475034276587030804901339376199978149322604057778662862991632408447140759624042067468456649647437131983518301125675933321220269725927308139534876697227216737119573552249528197712618540232058839197049228629756692342005669069960222845171326179435646982579067337028193937674779909796094619586463955041116314982415257210785192537101477859023596376804572459350808550712923972390639428707790776273890988128398938244322621946244970134077308358434099194921427372050646269306554714783869297786434544755273465278907608295761481241682544278812926620075087413743551155256266692932445834649621714248196826358568765396284819048072384394134941141012519547680721300584127464656358484854841071224802581652133235069362199961583744745402351601590566037256704257018413542888258537605423707752950152719876576152936865345150114873895079335419139765271997750948496013017508658924214126441501808324217890944259135827121548115846693360236338103465055464932812751009447706933131561129487494133253465283807152636960442456683647365544025495678947425461436890874319230202561367095021514704328579951437032816226026493172109501094586532798494474376772510912761281111665771106758879537699875825955849731919717368097872730715095834195004606572994795086180396574726138294241142976341435835167953250583732577350717794156354519512732332660529318768718478362892629481974353201889922735575604098121454807475999790235668314219741921858048117416084535229362048770479304275068434383867887893690891580348620904160628404738884255763649015893462580600098402448293951092841544806571625368586656409519171883653608040952640905132383566364731987899681615402844621948143219547044263156098929480338366160373139123559816793684437165796493569834070544971292356165243427971165634774565906699605027500110478409057572673421291140608422519753)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [696982703249649478249851455884525466317441,2159119771468162565584593777328,2746534341674518682525067209194217482074564358720056652529,17606716251562299090001936396481319,36011359208764097852200,210648690154312607232129869341193812546841158603016389100067812286,421286932808151038562627779543231305928077270257069575064468779967,210647082946534167272691619862149988873097205345003244053678453708,210649694490590269101052083067501525773467734979887503345589875667,166171350073457306536847184107223806960,1018581653070242248467405272013046276108413930582366769959711480055052146043492544042727044095]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 85614122987105339368092622960694952070271066457005475201302868809442389355566809296592811264652885849814441395223523969745552736992408555048336381018903456807130187464719107680075364350213062861025583532954164708519648552425629648369794053757546132252828427137141879738670574608593084914548967913820348287798742929067216725016381337972775748147692277383601534330316578870362328904197744837613781881163204899828725656916256769264256308149609495586780545336783032922878983150117360204993054038855299211261266966690819895354573602110598596267207517503644571077065216340805334337579611595257592346886786817359573850323353855473094569042570054852208702134031615752761467517574870489514702689366084540392334894862625416399722438992783968341659865285378794964161602864494312048597748203638921583878349384994306414270157572016058007425067384107873032902405778537807028561820924102329596593396717670609992321967868733212217412245635497784687091586728894426713920366092503943101810995392186933055650134779644494815540061330512863046283815463221965924385674400254250631977863520595651267373538404053724256867364176745829165898558085083773594045197078235967850666015041853455209513946811620025944121407612208599484666127746733623672759561216797389188216016975898428549480169229240336471379553436781916010555312351918606136663215811412782754761544095616783147547766543106332384451035968673325634390826182934376850077940595594090230087909017731397847345307985244503875261944192799380839718152058886882162789059684058841287711685506962308025458746096565900440082050422820704906630685610403330526036968737885258502779895422323754424253322721976566896251961850699535511377794225083114218681800951661803448797475901261787940691694412805837042015924089822844034751995000879964361170712014401511948711516331573566030956175527998519287532167425502368728062968146581802114886167466772921433016928668487938205857840733736768836504461621835638397069123103258123874192945080373931947152961926610488657764203372464926376664169841007881818734121110718980425079428138196958399844221583616807911052834455119568478645731162870610179252880120634758772200881943341335930300715888017180521151861699010177310636242222953873785145391401758522929535152688360029856294012274180228904501130898028969118238731733340894928857032087111596915997800774284745580150633693412823094460086042689865937955399621705969375577818172290652553709249111434812138421371863038741647394798175538679158393123795148012263912618620534664269776859360258141058449442629238239902915880971926033542038556688323970498791955003295481755358188175407467510510193090839653398379686243282469074381428060588877020651870679632490176394129019637327869570433056314538328925811264859874907967903306708844641381851628245606066618922401024045392431312048557694067461654007001611247434344321456)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [3138886137998720572186757634847143049052407527449976829181,12811151142870084650369048341651565095532789056593245315044767303788328206,3065326352037157906985556977543928208238708049585163924839,24106817198237855423316633835972969184257771696470645260350883,355453091198578738941767157406240656985321914778771417074745406956,127329927444877301696920366899968734684279540950876200381308199683337203135603344849827327]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 55914930345246097778925912636876922384391641504738751347097065813830688892330849350889347307825750951433252532664985450556188805268579370000850501384401926540172918090578776218487430349546105734302258254043705269779989753002650593953981736939768894065314956298518308358544664943103847021270836821946444012201684232734997598837381777575508344640882013242157298327411832594344434616409564632744750843495774040870784692637365464003041285421384647543590599588764887655447720301018370669803774594435545087319711054965313073738141729932682834488253789068425314191409840866808188312890817239849332530138294795869933938640653027449993308589714459444671973958518667910303697814897325671078897126722870056705055054818056234623377377788889642792969023963393506689246959491358561895210213944083112997538788969167106388912456224813349616349271334427159774960987069807979482545222903286615211089623656664470958847950010266960341367241987054730267356455321563051958851162402229339222119374104505460915682957038459394929383313669732379963314338850512927321048730641200034402415544259876796073209404154587053183386690680836353702637993620056202797774148151121948873879533356830858919106905046878407871692150372563493000431437553966922061335982149994256814210604438105747299805227991026396561511894765414828520601768179054953183085247083661181237451405840175956904228199426059463904344140047918380662566171451883923859669375339779717502835029943273139669982720752359818224273570368798228480813370688345310450981127793604844275890306590073911397547541123708675377274769983286832259649256425011430322702310785315270732700899543005680961586000608709507104947898747370673858976974950913839994877663104010867349398525503409739257453380534509471452360276987798663865316709129124747174970420285920244687137938625867007095804013345196538022474352688783874431121599580491207661444556294853934349971578102559423412321375236869749299265311383329079331321576247356163017900056887284799347655882743953801331949149294092351193029006974765368400971955479020252268345611515933541017112866455446068722675257242230282052747572041183043677635886279857907952964058429575768699858324792225997116909807248822209116886259868827981028208892627673727492576555238660806956897459225039960285579217347059899846294254004309545018487743129924998202523876187459346513407011583672088497670645861735963794574862452880002643792365304334881754332306326991710137493643849635161624328588255447375380712096228019826419923743558513882293094626387479002354714496352291276721835136593959272948628919975071335613344638482188157970081814268726041209903981927293329666594173563001458576240168997310587792609817703466900956305436006153441949761424952675503872708381880276389462684949960458978175704377571785315353579832797788764972714567476063866043384933014653384)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [335270305380190268862923243309841001229805217959573126,335270305380190268862923243309841001229798620889806471,362212724294646120611648287085731008360242764132578952,335270306762852806054986676700457327237156946626147977,374185345707660877317572873235342798857264163524638432,733363988098103578495310457723696513767906145286420194,335270305380190268862923292829861309872084994501310458,446021074185749417553120390133013541839392559876995068,553774666902882227906441665479519656312585154405529599]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1305930188684451847813713042080204317103373704031116573583202890142001970176206959644582092026876295329726228069033237847234661536475533978330526837276580415080767515374250496747842377178690040466789966716182448753377942002817040295855583476157778760294035946998723060007594574305513447083887120084933893330085648840036919229297155453027158948854685763154212401742030173422891111092128707555635956193434726320053243881308282271657187306178091320962756180290744726858528580056915997823202285338621597738057280996243748186934300383776695399044387758391992812118400581952879890618382285314535060145746113388972206647511270142881924869510916376693024986491069965636738969874372265186825563835650325943918061784139511840038849420440099297093692550419994263273390522913624837218553182094490341025563209534440035476285095767973393923452936450609556997119225246418117816089311823851049357284001285428806779068802059660848919165519118508832918276419808774197585984238317134846174070664093476693421756299494015942632890083827220476459758054930206206331441482666538602156606886991564697706101163308468989967653016163669620492093129521667031517565341882649572136254935248778117284328206409209429854325652756193148050832120302816601533758875773429279494568983017640058775292400251641439587650008905716498071410242354146359128615097052070701325669273685849122723489386594774398386620878145166123790210273474560536373198158081966497799459819630279963796971500402538464460903402932637070525340939082068064403721454395258035137381120869965564608330716785766171660408003300615916402861672180796531099128103109861910162433095874104996687172333887626322807722642636346771981552963967058036055401296578052263026921926787617042232435246946673319898362994093770957566853042768055422793336295993771966642568469893142350341437446691202801077157882753592175005769297475636830541005648511910589353034847124592876678581172437797478924936563369404220058173563491211845240657584065302000572926054327395389950579081166446924311780989391354574924421527235847370263009125346896513891243009753469210458341056271424598305609324142052374605901439131478006394050250985744770476011100356695288054402947554060231029460653179274469352830006379634413360469670761311762018176205005693492894379248389285245171693307066173607659786028453154996182606237885720888075191363634815553157924266666981971689057000935670583954034608861759676728289673769608695934361915160520943611050276358091584643412492956874462889103394164194656490563673362335389585965161982116141532191164642174459496546167698647343966985726780794718663830286969054041707951183422574532914440749213069060846292605596643883983830864185141283866186832900881584743643203768273555644652396967174414273044431017915029366040677316415382220729515892)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [40926550949730257429556059974345825345432522782793]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 74 s52 30720 (Replay.Compact.unpack 74 30720 242853499736537357117113242676732578187454766263365981065401431497420263352275073266745601976893218240565512373820299341375528553729804450551249823148610383856259954730738132825029646587746469424548397926505149525863824711692972752639448645320538548095882705967680898250069119555117414957383303151538242210158981459930038342963240397135473708620983819463543678568967145305497655145096890121110969493635907587883310295068636077977670)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5194832159735326817839701754650624 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30793
  rw [show get s53 30793 = 5194832159735326817839701754650624 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have bit11 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (5194832159735326817839701754650624 : Nat).testBit i → i=13 ∨ i=18 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=101 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5194832159735326817839701754650624 : Nat) < 2^k := lt_of_lt_of_le (show (5194832159735326817839701754650624 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5194832159735326817839701754650624 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=101 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
