import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,464035519238169,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,278079800105610851337310240,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,512419937161254,406864672362535,512422084644904,244104198328361,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,120959970021427,406868431835188,420063108370485,406868430917686,543208410681399,402469310664760,420062570451001,3268289863133344099724308058170,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,178141555494978,239714206650435,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,208928955142222,208928418009167,244117085327440,459651433074769,490438295785554,525622667874387,490437758652500,525622130741333,455251237245014,525626425970775,490437756817496,525622128906329,208932176760922,204533591281755,208931637792860,490441517404253,486042933760094,486042931925087,490440978436192,512434434576481,525629111111778,512434433658979,508035313406052,525628573192293,543220759236710,244120844341351,525630184984680,521231599505513,525629647851626,525629646016619,516831405510764,31947657325,33021399150,31409672303,31408623728,33021464689,31947067506,31946543219,31945494644,33020809333,33020285046,33019236471,26577834104,26576785529,22281818234,3664450022650534889795930886267,66311590012,67385331837,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60940718215,56645750920,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113760596127,266113759547552,279307900129441,560817778692258,547623101763747,547623101239460,547623100190885,560817241297062,560817240772775,560817239724200,543220759761065,543216463745194,279309511921835,274910928015532,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,270508584964274,270504289996979,560818852565172,556420268658869,556420268134582,556420267086007,560818315169976,560818314645689,560818313597114,552017925607611,3723878398533908750322635641021,295011697808224143180173510,398064284766412,398065358508242,468440545136856,30506893365331175986269552153202908,454574999821002989960433886,468433028944100,3723878398533656513547049144549,1065642236347990152514114200396318167979369070098288883,3763492480381300689685440237812,27585315141255268490995351576252661,36011917996005155180793,28883389355891336869634975299932410,345287726633216,111413072129,102286266626,25475914766627096899847914417197315,36750057930947762262279,113023029512,696956778759917285346620280948422588240140,99063206158,468434102685972,111950074133,102285480214,111412810009,696981374102783361978077160749058582122779,101212262747,3733781917667420008022474756444,28884102420234740509192335382581600,32470161148251430588770,42789360164889935380605792299980924921693594717053497473831295,295005647095979992025796992,277153449228916991009379161167478526343,297431763849446150641553800,3723878398533872666546276143497,3723878398533872686337485443466,249909873983393047769216939650610631052,19797820673622551787526058064613773,101210689934,3733781910583005487027845075343,3723878398533818651938318455196,2828570663971066271,112486027680,101211738529,3733781915305948501027127824802,28558900489821163078034899139006883,28558900489821163059899554081837476,3763492480381300689685441286565,110875087270,94768959911,696976719776319439693567222224401157886379,27747505070471363116819264557584813,3763492480381300689674971222446,3763562598521722343127789736368,77833928154670246908905273750503757923339750871474,32470107067667943395764,30506972598331164416485742591906235,3909597323735077308,3723985993964926163634930586046,3909592900726428096,111412285889,3773395996563080669823899800002,696981372966780231897218115857675073884611,362053792142475710117226084769916373821324739530243439179040625133,11061866599844561615570455191139170834007626227,401551928222579258968964086034852624174360500109225611104044978687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 80119180082292455838075214878676106681568329508824094732853951433228249984205502128299829812597922632295198605986014174900193006439297638764022770691398022885326796388208968266220255417787564180193034548311601041109686432036925321763093684202377975593788436509937276135896197113815362394720484180575608977638304685139967454126847303297811724184809327888175257555851304249334523464101473147097848195431021469309418128532201407446276627605077650725170921318557878168153312257088794063401983211390785683141835665613188774707180253631326616626511015715670872985804232952464297309816419172473362749771853912781836341888329291918764675903089425661386385498652496465337084448452018422851501114866872795917691879699852930307592068856288582901295990078482516142602152171637592453571529506315161928496375647494138265569613671554698309304086125655137844353315490249059357002016352023662748156865441777175568486642376114924880591155517604480805094073961062164345483574647109238165160543091500807615526146112926306348684546584992886977416842839392052639065674955910168592811812673885730365202845989310565541577296672655621907435976478110372834693278592916822069917345625313668516522728259557480732214619552564107190074541299381093101078227420236708822388614789410463968131517148176835318448806143913564590032195200557155816930716301968131802072387230802104962027954956813927850259532915818709291658476526869354354655526877950010159222202950235801704522841018549881852473981308266283093506275855211602346031168622582479485645495590740082113261598651186948421278168631997644486130030764411795264550813052870175873035388843289751615262773170890159525964094781353392891195913233316758663698673804454151365948030946697464511975533831692104005838846118304950449000288769680399398711389424028107159048926946186711763298048435106992121339375620135018781329891416906142826299075064653319355824254428168396578683961338547074646248637858715276531051982163815211763293367803179559237696215869341371098016407687641709852119042525911433509949956996897124106671451745018300813043660904383860830787694330454838929090295142596900580444435101225927234513274650948285261497031743714948021600290583985853780979583336291434109789733183465666482240016592602262734799663277667691884494945446968254978573135360049882336169951276987120529710280619332250242947712169623233946043969195903679457918466881776606142836785854924764045905981188574124847581878377958494507220443896725881653738039597195692593301704485411610097032122917764981359190009799912429534580370797026266774609366277164088350484426058960450557650209803590401644988948435550378740677200900656211898865957067437049261466731125918120598228938648620240404584495712342405310840822808148383924533740491144029352924044832820873384825413748579210824190902832742573325182174914030054577471485367762221952891700959493052335072172826384289749829459294269539791171076252505387041344336032653903400358172277201767747051589416267298960985550848001247443869581570079093505823564512938713848860191221608898800023134402579832786424783753434807625565184024966540660918723779476696728876339151254712979890001693314706912923168432963705579648748398153786799142571210649730556510985913276718939605869615151893432397742323056203092272036090462493241989629724642682833732671415098207526517356793747547749872821418810439753564580815378546483063633045531433159694862031316467844416729644176160544403801271163417936045746860059847173243873092355413614420658782455974694896758842624057960163423528417108847561774323314574969654437244862206211693840508092239878733644075290598500501961100351797793894535051487108473876659407108188883815813587887319273871770525334754583704932152226738106021435102231520079168648903152438601837336071194087637887714834119763730760875367805876799702378116808706)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533818623346989601314,4179440331810156906986159477363,2228558062140731386156382589617,309521907741522755330183877,3763492480381354750475570647750,85080571636512317136627024050283909923,2535602259293131206185735328551,2468265072335000381,3855294611787322194,28558900489820572764194748761084755,114097165142,2828570663970149207,3109858921414632362678894269274,2179001770368223919152820294516,4149729770867307780388580496246,637613710826493975890795670847901701105189592299541485,3603145811899356142,295005647204097169408267247,33207976830610420044786,30506893365324092436534248543589369,3783299521305122741461758972923,567352831906815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 112995166070920299431101756467133104118883989042932915688133618982401421036734863660686368693583154117876167118917371024739402492661602135243163990489819717347119798884351389045078808680220025527494143503957841832057773465039694951903394077710083534659574121967327996917773032737523217794053943381634968652884908228034263702235332462737310386395376801198271060938944384778283750330343721172953516836407451279624784810912641652424119742860874813278325287502037390299429550726908756310983471969212691340949187916148888394460056641341327147393945965208244729373523096722686473899122572509354218296396970153393060485771806490501465205937085255692578152407948540469615342532792210220980077740010551469791568534735690931965750650753454972394876606179174613083745922126792004949575934360001638068422198342466073330404155416962430917083212740290851291765648686331745308778952169051278516572462994978458745871772393355752073127340735481574982066824616540901903363634764747929484724294834944189843810884267320063134473719851200150945040497537857597352871171421303216544014932438043099563655434987850726584848268325294919439703686339872822958364450772114208095555274062194289928292947684374093398412955021497558722266793580983764601156815675758083683124714304675020753833766886279006997704864610791679699681332844083316518129680071059968302717116493616857296242183409039735270832841731326961243744226103885809558385442190442602011594489275468876108670618086749018079722164600689690231683476598949860035051904085480395331604303117194689586080963848564498915884882524949646394924458496044239065042972233386752503258165497618256015569119233032298369094999944363946749141975726945420784344858065815571736422888617191389983284007904261467984594661564397904504317384095697178884955913623468948260375165215543232606021693857203192030338465698614331078030875354539699234532360062317091222661752924117969801984416066721345166573769343430155691738428426596567014727293166057107005778348740621429879389207852895572173159463655434692617045168926704157970459163583778340775491321204928670088163050875920031121953741804718688747162966960287315175870084401148682278114315136049975179637427617424387317545800486907549937285663614922767661588635570200643233282019378649963697741122160149432013861713339402698918480423496447114596216934116828797083040024919601553430724817386002746743119042897586949485344737534412329684010558138380898080359078925260926594826945746358135716096274858249119467184616293455924051456791220695288419399153853781510821557422471776376509835840144720777584630518682272172378654685492388141140901520460473320853526942212479387815871622433816501955318235431717216927006195138230908672083334994744245434810575319725714505843234633404713479381921960977721106660831318789353484908222620216198071954179371502441590046486412269675078067621947213518920805399043386787598)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [39195907075,319167042423459685991584772,24795162540335207420933,29517817253581004346374,30108185121534821667847,30108185147923100734472,3711348761659151370,3711348765417247756,336089347386791491111818253,336094070185633119124132878,26861305980577678693391,31584104822205959607312,31584104822205691008017,340930363327552033328272402,340930363831959589640279059,27451601799733551109140,32173968282603196322837,32174472690159777059862,32174472690159508329495,33650104160455031428120,33649960036470056162329,4143711926126646299,3351060798986621981,4215751927441757215,4215778316257694753,129756600833058,402469848454179,411265941476388,398071264023589,402469310534694,411265403556903,27452034198080779260968,33650680691584670012457,33650536567599693698090,33650680691583862576171,3855534333513405485,4143764709665117231,4143782303461774385,48701314078768254817331,4215848693592888373,191337842971702,200133935993911,472847183615032,481643276637241,468448598135866,481643813508155,472846644646972,481642737669181,32174977212080062010430,508035851195455,516831944217664,516832481088577,4215875087778288707,20771713134087215073809799312282694,4486062474086585415,30992789678531565876379095108883528,38223563444901229499467,27747505066844585657975389919941709,27747505070471363116819277444060238,101211411535,111411237968,102284432465,3773395991840137655824617051218,5709469936918560072515004891551619684361606227,609134273762390,101557443197612856434627671,4060585995976298829747195679832,4035508973682332761,37635699906033354151003,32027385062549857801309,2416692306082340262381890442334,4139811735620833014505708590175,3050424501049752422387882792032,2466271564641623431916009690209,301058541002038669656855651,3763492480381030438512956445797,459410703171527897864082535,3763492480381300654490598872168,393640733709419,30506893365320402961618717065876590,547623098324079,3603196387286094961,3981650504696468594,275160580959274943604685319674409391220,295005647258146966304593013,251482546378110312668206198,113023685751,468448596137080,2416716486811801317281138250875,2416686261453242209024809800828,3496097431895766654292889310333,2846466286233031806,94766929023,110337496192,102821303425,3793203032468739777818262508674,696982703330798930958641621352487905662083,1709724840527343379986451813412339565073546,102823269516,3763492480381300689674970961037,101553901350693110162789519,3723878398533872666537954481296,3109856503562993133419739550865,297427631472515647007331475,4233764126655845524,297428516934245611226207381,295010370129103360006689965,3733781915305984529824146789550,309521907705489559727772871,110339331272,110874170569,4110115682525797128192438310090,2535609509748563508814213518540,86178108621,696979375635865440794415236090391373354190,102284235983,2337513710559841927693408277714,301054999245190919690523859,658572012045118344520138930444593268063899332226389212,114634298589,309522350427347328759076062,101209380064,114632463585,4228957926297193634582754235618,309517775202462680950510819,37783526058004213339365,114095854822,85080409416844732296273599627350250730,112486946027,3733781919438559667069225145581,3486308759976618446889656784110,33588908374265346747397268000871673,277818063226805817298431785350772954365,20771415992205140432098727211341060,20771693319789193640304440762832135,261155133526665655663465736,237277583079404843588110059891242177806,113021457679,102284039440,696981373615926288814909220071280999535894,309522350427347328489657623,3783299521305122741461758973208,3783298311640982981925327017241,2047375331797450693488095628601432407676187,2416724951801295813707712206110,111949288735,2254171977249703566162127338427866926683430,168167139277537778100984269539244152191,44196019431904244194636998677097501862951900158850229168838099,50021341649464380949846039921521235636764783597462066150577654,2900663432448316920,1225162753520976832445885039945976163603967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 21753238115665063641141840241938963984206303664765674493521293599150481042421248548971905847760277528369267975177229656755357691562606304887506407212976510590546200915475504610511766852800008189982659430645068759839965589989226829360282003391891305353931075067123004154620586552980335691713409877668215330437427041061021146978265920503730046542283346772825386500692719395260735666360566900622888044983520590983703218966914324270534112790051888273919952375697558233685619506375337727032429910048379178965417501489908970133557267106860856399973141997723469789482687295724932607971140912572709760176391661339517758854808869182228331483643607496022816453085033575017408138199896638341061051094176289155791675354017709981732428990246703741389296495646558000539294628901643523968429238065582645704613488282196354214479390610354901239318479542724804005366193059054393012530480879077290445060845763957559773835460074618949041481899697533635352092212109126548267736305580456636189437402929387495238187855949176210725261199028075631909000170524231883354797739018099424665174813029320741761837410049565648149229430049787752376572051079349572181517845481773967181693567722100787075415711066672934187410199588535957063966548698781485558802267477850634037106108647127960832970943650290217232852324248518738581766371414790481631408263278900462992327633422906988271154118247736213267710685556534823450084951212701946135914683460017393314663806710882974737826520930290074955805212894808010248753118657324207548772007686680027129528494272034377587142067529693197767693375213438234276719745256456780711495494064865444852733080980579755755225310069529030477318943202103770320885692060635599522150524599708781432353240224631559415870630984667081562871397548376770077978981589045147019543520199037273738011671049339956258913027149556447467671244630527438147441589463302089635959915524116258853129331674221461589513662588908177721802513735812010384789304443100161581720869570512175710776646383383193846196499644707123787495889637920467955518792214234162374349588195414174090100018861986088493513005616837163687632458552016042138177019163920785177493266592045432251685630343521072645012743103324232463291986831663703381218842348665409084617894616060697997588165553882529436273524777741381437548546784918900214755619894502403506793971547389441803352868136889423930435703398531924352473148316934118772771843634560845832302676769477004381583542211375763122759665550648198678951807363689269977539949124469319738929059834953747532599011372367372432942414676830782182394239360494305759772636908952384999415010110704515238461247626360321921184302021440578686228878472227285564344437592430057233447517192590986379040537610339931225667548024957262953782827529967116045214926435113577881472724137560699222175876536793221276654398500293019705665796081726190527129383883121110001068471213289666326769784480822097997867389527366536407609021230768309561940297114092992326480591336030853178078789868986432774412026545632916283682378974391130178925705075318503641807004197806287788186144628027989715349339299357272821609889069614183145055311819611149525513180410101973356158762595213219273080307260722402904260814259445942476803085419821754038402921495230769570346424239390339055820825877591866129440827933780199927070730)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233964330687431858985564340726730331664,77831965416837637713824041612901341633612385687193,2466273990020326953752115189403,298635670749404501880968860,20771653708129330552812377542399645,268413411711560619584591520,1916613864160979947011366254238125171447461,233956541588431926896805751359567566506,302259202013680962824378027,4120019202840080161593390798508,308312096280054001072412335,93181613401333134115239829275640202555552254432948,4575870552166602421,2139403405146746744934171711160,3289488712828334049208834997239720963064712435373680070857632458020545,301051014243997462827767490,15745023091536722770809840344929953112690136781,31732021037371931006671,36750112053307322603217,308312834257920928134239955,30506001942105612290022095569295060,3763488853161065929439659824855,301051014243997454774671064,110876399321,82955900634,2822643533821134352216683583195,631625222361371146222838969051248666744540,5296855387919025501997134208341071207331545070039453800164,92084541158,113022506738,91545835251,3377211657200935615718815569671,3909566521305732876,4159589762029295949455062079245,4149686241715012907255869085454,79295429557859628966097119335723319337217660688148,1593980960057448646205529576110103543527830107254211909485,86177126254,3909566521306519407,13738353512688271525866665707454544426954266485,94768895862,309522350517476503427225463,3477185772704634744,28883349741810079809523764511774585,28883349741810079809523764511774586,353934872533978294441132592318209526732670,3397047716182198003410454321023,601682327697342531140574321470814820171656700036257685,4119943040070686553389336106902,86177912727,115169990552,91546621849,3060328025496574568637892532122,631622565933907760608991022519300987164571,144237546115305531459219388994568198052,353934872533978300488418363833534709897128,73448664805001934726918968877170644655259305777080,111948765113,101211346874,144237546432354804448836842632457623496,265995560126506514535552969,40378217500644393083728563028276240409083696084127856615626717,309521021829358088429115358,265995560072399538472228831,22198132858883552557271613810652333403841625568112383730495466484177278969,618780424123567271855960768511508513395927589216088363930603231231]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1883243856152719228978152832613411408871950877334809326367320527174059320161162557604621186643696348551730197851518809789571451091992737083581937563716087135886821855156900303891290869114722803358394484986043751989010979475821796058362565786616084260275796059319912834287119998323554921423024678690490026803530201562233134309752908674611716929180659238972797165439050029637278453356829029105488152472933499265081122399308782904710910455425039766609688586215546368033582589281975276361238323147589680101819156797456525101166154762683544400478178408900196483062652839195485646998671184947429729039866819153963639100809090355445192986336400121841828724411123549522189610512449441964425721772208240784619045227395183337087253871523064827455641307694706194668836363999669799877339238684294049201436388204613950212159828806349940811522687177496066105728201979836098459646508678462328573005212410027459179480025866304750509286028387893609268287722740133439741473315479621281100308200328205266997691951383504088423599484122577523865987758088986441201889591517032310448199586465504382352390074999925387717765574628510764971115923784796046578306147488577931412127257157308797427309430951451195456875597426210454788843333979454803467487016599152785728763762234183116080990772579367862176047808306578680906815845066654187981582518101968891553679419710100242225683289332130593238003859958737398128331315387910461823026813382710202465651555094264101279291796645070781292617867781519042414996661921874316820453988987048026425659863505514584143973120869070061770652238038364316476955395031097116511340558753629029521015737800588125256379667653660372592644966295624630539822895629716787056342887813669128104101994971602007795349874707449647559656151616201264714894399070135758243617002080630435491458037025672290527227468480429956672426176168767014583864849992498037409129369011103869048254016088183582924824965060182860134647964906172641000468500136723983210451361370676879964965964069813617445262963073532840587973978845954021641578677518379072844990493257405196178372326620700616078875589784662046313494667472682672055381468884825907225392639803094651046872073212496602405292454697619506093916090970478332014751456818441140076712401381754835412311159160411252903236411280532125958905828247461430040348051117479520231026301245428564551319886240136666701096148371940341070972421851938073972527297958730716631892155506966766508362270562284070486160593490642007938610297714856097822326221739780178447091427540410177089841161782935974106158796626760262925959067861187052961757219603660806597819018940260175378413602255318719079950828793197719271947648522083610229879336931169668748610179564585198748059928382052993750074828325579762150660118851048005370946897439269998694435440205421472137603193593225061253518565122122759503501556046753260889772524223329306593845535437678997456511903251007484054755794774552444910812683015261200716080)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [194577753913262774195010894963626840125569646423349318,37164880838583079652306748933268352626583803806110924912597099,111946930284,2149306924869202491183758710906,3060299007143878265344639768699,20528264756611389824956225522440321,353934872533978300488418363833534709897349,2812787166335804414872466626720,279293744178296237845059746,2505885650621626557101383456932,27941302521782698304137739616749568600188643789987988554868527841214339255,5296846404433568493204323799737378996062195587129178200262,195420465674736828080649127738016367675008652345806299678486012287524037597400,631607277945756658586032075470479326583001,111947716826,115708041435,116243077340,416362674466523225645285839114549722000129162393977045302975142119,680641835962463888170527536750125757372649,3441099793833466091,543216461879532,268413411801764561581709549,268413411711560621195204846,305890702523649436389349615,305891440393412384771414256,413470488450011326327757043,3783299521305050677269577537780,538817878431989,2139417920077911419181570365688,2139414284149948771611616123129,680629206267975747251247172039073990056202,4732906017482072390696523471884428004298094604477694351644,261159414072083252744460573,309522645665377284733540638,2912019825740554068706831653769828015890016069532215953535901232404773,855655083749088011888642743897898973409213561067715834753700900633228358325540127435095677269,301054999245184305975662934,538809288497495,680641836124752875560683749268301346642264,301056917436268435808065882,1377628528437742168822289988157660675053918,1845466298722999859836414514743790462398474027082301447423063794284070695686510960,102283254130,2822658050524519784743469717875,696981374102783336583550101968687838140788,3367343204000553657863777163638,4053725690921359735,101210298744,3060342537476908858991554861433,696978715159825763332973810843096483240314,80426164181598482944800659010314967420,3377255187533966189574521362814,1225163413347464398971616966073839002458503,2139419128709628192471013136778,3733769825604958437173826886027,3367337156567550485514051787149,2505891693922505007149987010959,2466237717226872897385677887891,642530211840993306454961979872010243283350,143573906237714960561152654918059432344,80426488799222407938495719015264688539,181846662627767949158937452798954306105575512002360650391390096080633764387286,246845972784970636132922751760217930189210937414287024075172911603,43392256251448656265472229640950358917037110408137888391371258,7209738560063772098503250794266335445434526023527497308239490832977256201727499835549453610523135]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4081699980502787857743048667651022937695257890441412443330285823321812960222002873190169215590008108686153340499787869495407366044575252233088911708877834607050446420361239443220429876168041735172898953101269758049722187721541975498079689539132737753498301007909920265111984642702816211636147025927196479917136009587225100196082501094740396261526190162550422064930063465538241527865964993833807696354739101819357753778335340312297028059586908684615128017552247353946466310129418820852840842279644236846602900856968227384440551562967310581270301050328231208215186889115159484050553838209095342508173467018435159255845343821186570249292779998524596044667650532997092429482416393217196153848413058463712364899934046274870603773929293117647933042759948582336069024854687915412287129007236710851765865989864384400444700440342137934912439269655700191068613862016649779370913223448381106711854331128830046121593196671619811183105490837418227530141622382577185514626767967310495382707428331903053666329836927895303771977788932383889577680979953811693034173813628849880585041334078649143485405783438897695647492515406040774463895140089429472816320167618405547841155510826122047002643502725772967068916797414520275549655397485641671476276659777568463818688064782399381259190804878283593159482409656940487952221760779506659827586104193377772675639346356994721177663048700414253002006700280265627169071225213131391966912651667705455536989729254250523475108455127274003785448744574931606935356655011751748231981136071874899581694959807713163510606949300585168633008211356371636214565749540482644130269827515819795282818271392041763792972094400089375052614571229858391329960357335774482738474447356788451502892424694117138859696718318424900687785699406062014837615667580981049538020459095309974485528725668637564529031825542344185547281156117634077431990103168463401941260118029864937933691641210222114276150967288184630852134884517492781816467701537771533421372572539274087361052389182045715725528610794417410749058522775471029495721538537379334962145283999852776032761237684239167032395279466032810122125018078653510047425740316618442578665510107859498409848877317701976949174225267548178508040705185051494240342208916821437080886004552319768946323169613889612602152549651291907161233653392163018690449248722490282517654731101021478297635299545379205995960687417982977022128310497431516145818177878710189142310026501925159144721855956676488075861900293698980370277236530928355947376315630672894029748351473382794492589704737923664167625693619025232466620957075008702731339424822333566200363827863730841150215650349876786358619064001503143119293451303705022533167829773858085586580441208163161591133927167868760996283400636784560384013660018220710620100631841980813829143260226933785666655700915861086398359454512761964772643594777053087977088272793148624822139455039303950046565135859362667759665013010047792317253021266135762480)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22700476582530030831688095839342725331795614067989671737203311,152878096391655033524834200723002759793,309521760167592162865584755,2828601454055201403,2079929089491877701312470162046,2047364698541441415170121905175157940034176,16772011605798784251467474087245308204904225409,205375542995765538274715654144714742408,13738402495404286789200062148796603257789749897,26043881727981985266321210938628752,3060342529211794655077980969617,393664624466578,3367337155829644656380692011667,833110269578391772929954159675546270046879,528174731168527041710248818772874065484449,103776251332241759998686127121452082000767243131559,372358007887384040822151849,5296942208058281919599348197485288689828912557129212500653,5272242668160573834357374906145227497886296181971435788978,411048357058066173695498936,541817028067575086579138669138916268945337995070151358,2047372673909416101696358834950747172674241,3387150240349438969606266395331,5517537739324442155184104236842993138217810608328110643934,516220180421524912612186848,188757839645142328804581019277699980001,1916638458125018507984374061391177277512443,37164880838572481713664089136610102672785938033583374492637954,42789262097150500119826791773051450573668925233111096250211080,2170527499036589814467901999703596968978680904408765010178634190035729,94767061778,2822658046391944656296631868179,696962762638974782824964164994150900833044,16897497270172638492615590534548518803199677719114010307819963552824073190,2812866946585407775224814246887,27585225974511820179247453560249320,115170384873,44214617548532536998367958494418294905372731022324,249905248999749882156299366282108902389,3981650504697388022,3723869932510838033847187839992,43204940494870398008804077117526121468,152011424689106418215751279767987551702697617169407]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2863465501231666849242464767849726120630610959751177045113388957848579704034151172919097631628602479174263865432427907308031417616752111323540812495793524621705470826763100805409993785106810118949932133795003146499937453550548613611758849418700912854185807022594948731221611176344027394587236719212734293427001965845209698255038377952558872303362677607222276913982796927292035916604112651110874736170469769788119738818855112946283735608904283339596706928743947524921087908715680248171576429447786041002299566709956168879845444827814286656246679007929488667480504845874751524446875289339694263197188718793878251987001611966507296904917457806530609942674936292454270271261853533479839623577229084778643071074361202734252977121590823858736853212561098087859055026527439658776224686242460223489499633995396544709500461971175827756917768439371140074192582201449422026261354658370550924503381195689387107985766360529519267337386806813910609967414196375141698321938869368052677739096214127829868244061682088623810005322972954465224063084638093958345047838151669843899055856225535251526121832412039901804975222201608798916099657689701740104470132219661112190057135947110134967985022975145078330425877852592741307088002238963204676380744172837726019067909952048269132302798142573176634354095692325424825471903310350374176063528632830012927884189819849121119317175240513480361122104729940634813108099728617049967278703111956001022848816454991545575571461035710682671025943620120485005497272991511297274474891018348364192253461372808231927907350606238201682386576996761899664005391006166093840822336896505290039159023647977122432698591270277673108960897232519784844995712720866303352378375314990286621199358070568275677729138868104501852388598266265647341019694597921651181922491806629910743646811651358498460718731319360713709086256582348186513476617267971704013551412162736792067765183773556985359528786112589089271907821710273596840143998425246881181450443481541006867355524477584006592916810284990344325796484220115500061256982448965769333071815143048722344279339959166898499084948012446475789164645002528858972649008250313556768068315411615282651542844094532019101343954988678494786001516805099515819862553126943117278331280007585076359715852255541060820838218250496864618324062453407821391382286878500575166136602909668381087943676829485395437477723638179394780009079600042335157476422723487838379061578721668966859436544037660320404489159077522740156976517183657044084915960932257453050587015083105091466077116868319470283727011859990344188428487342672651923945964221961094793800148618366049094262442705594861310138531051417109326163977438800625447093876093191499414271748679043770770673795675272617925321185031466107033508104708828814907410545467742619094580892248957407589787158308244807276241765550438463988158843470545318895788477118677653882496265637897914270550206171886856964520)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [84567301120,3060335275214119078536250465281,116241898498,195422674570613210536868808888359857923061295336973417285954801392654553062428,110873254941,77050321950,511825890785323432706120571497694991096865,43391765781041312338456198232527255566855439065396048174914613,305885389230775280165592119,297872083170281622079989796100977014552342254978005014142578367573,3733781915305984538622387297366,5296942208059664631142525230886770244399592139269375761509,18554916981897254793004451798469615983517801574,18376511022304555741844574881851185563831671913,23855266412467221066725335581225770402451730353213777226279176359222058094,309521760131528172884663417,2466271568035752169513573981307,3377255183991795019451439520892,85078462236196931347891602451451223168,11285532906956231637428958987756595660571417733,30735461150723517392644283816786373289512986176855926976453949,10973191800430587562507917664693492260855815488,673538885160910845210970912489533541127965465553018189,4159745713460026236618599177560,4149842193145743194419406183769,880106478476145503948576496594094844346360031779971426659084265277632224026763542786294029702,39881383658228796870685496806610443656,128624811605354984672544481781511967047814637559178,90989450110206613217050088868615731601390410079634,11106990824445363494671626174796391288413035927,3367337155239348846021986360728,33588541916203553834712629387074972,9655298583894582734454872869576095,30505942512520507894589773817060768,547622561389985,107434872927561086752504722582155112107635311742626446978593791005678021289633016573304249,658861771611115520670695318147372310732223,2466273985887391398776219409858,305894982708713084797328835,85078462236202976420017857306657693124,355472175991082728997459215834813522185017069687851694602523909582,937143983986791160770237427031082774266650478674743148529450308814293784917062858413634461163,1660190814201591506816869077095762684527322159567069909521959965153673745867087353,15209805188160361658351574362143231304255544831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3761944518587676288909195060904728260754017479781939312301719541523507266736811494677838078556517248402920836520334591907867890800092702451695179193707607592739283900571083809185230859959349091685354359711959930656208409941952090965851417940343115313129331980778166413660457109287385885340569141881505169134080933837632945710780243810563206361103534013490118404427991578106251077196167936998624827285619133515120476494875661866836741921293552268886145865917124839500663952662748724455964109377228390834609913381878379460237892002446305696058635287045199422181495568573735939372893543603214237254276801521002883412800827659586976836427309248293518926688196390472067766179579620844368150725160709999464555946255178201266509479681162322629715989013314753037902633517726040972898283633604723485475223014253173840152322803138860254276461151975893658399330895705401349825606741470945353819551364634303741443560215619594261835361890861265395749117414556907578211040334282298575642392069198124349721500834521949595080858561546459253085315677904792071610851564351360852437297097224022179601511804063961172703432476852321539727013067658350610501747615870270841769741433910196077863028407798824061470932249425403338480936350287281817935273381105411594089510211370707056652673295631613963482577888486184508846183095871803957467677758055497669829947631815474268470843296094437173604917775696085071790721949437414147075684528039726936245015162518650487714865738973948691610849729576568546593850624704727528191000486721641495436001680755876616800186120077999742195608176795762860935279124765899452526844559870715643676596480196559024000135183514365985032410885263983212542258224324118480050220650404349968797927654207424701853662703356298858310904711367538299966796026188930969925341139294402048190476442612619279894079342706889772894518549379736904520187632291625171559678844465186804517176513989673765687471736748808182208520523077926044622110292568789210395790950288815223197791241747811966291042497601796455955134802798225194271053505604504364292900899368377568131452919202547878743147100863162893773993240190397172451338863444516214793521883674305623944613260444303062468593629196948945588427159632494933727527265833954344295007451327893917009256607251366506446479890053870421796754038989610583954983741104693818653160978851524508294747954609151725968216048080058943954530010497433726747864990830918888033898340468457828770655601335735378696139198316408793840645614287775798824123262467464743158352217539379580225334803911960882184587083963679832984307602291629889543796489633030257490253758862245751725016940136671206063953681702170240992305217198839540784446093326208207274703238461523430943088791945640159859076130782465990793947888979316574743552971728108824914349856389347239870360420716886090311506615547533832256082117571785049098790589525384102238)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [13114608503522656579793253793370623262490122107650253762563688904758263942704401882669,43204940494870398008804077117526122031,24849198876511748559964139370089557074563813396057569424043364180115988025,409776839759383295147562892951980947859595489009585423777603395137,54445262705409086456897891531204324361722015391310,245199664832196066754181695159491762881184303370013496367290654287,30505942512520507606339600282033744,338262000123869105508492368445735945454308313782689365,18256308063624138000538945099701849,388074043542374220093333085,82219102192493999659364072259911539739536486702699,18554916967939630531829125529330108263934959215,9635081746327066922024047902713458559727836789,64474454488311732681366376610561138427,107434872860857602701639371836812190770645385074068946169883592402677452488826186249936709,6106150742760051676470359891590722543124451744311033339719,61523636466793884953323114829392132682309899784132442413730049474555835427779573112355235678912913330,3289468965166634491901171447592962405625600937380770193495984922042299,2525703575124884535462131933116,13600283149938443165700289700037708256871843376453925695859036654698986687977727860698,36601799413621196595164,5397308512775579376821839516798633331923754975,28162482013108698515685057685670631496924643889659468424120655506194276329,261159709220025824889741290,295009779743183624014012395,102285090796,3377255188124370147898277371885,85080734143383198393100473984323559409,309522645737434879845343218,309521021829358072054554612,4659349222482405841878995555032263821485009273547380891644,116241768445,3377206820907361338047855206399]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 95555102174759882710005513767784771388761044134967554512278229493557023964321659159643599967668917359777285544756738833732335922762887001239512451792605686134324842928921598079221908564984396398332710090335995029475096494686125586734806633155242723995883598146871704257448354185505772639000330453462513036382305176525038592360926394007207791312817005870927566957434787787479312580733077174175210551199463205730861586018185435055817304154347726556371485568958159518223730701013939368891003721767320375464146765248402491083222428554727738149245442982023167122069529421803420047036979979309067036304725312464109827050703464748223999724508928603097063491323517960867448174655364066061908641032860805674817375597347288675760331303723701732810043748533476003083332562195494296546732889298483998518297692951534062622848047070190464598951336578845578846883384780888941860170966761828777387992240462609962622535972060376676050281468440323232748238173994881025704474327568014700231943597409404232835061417989666676110439185703084691382651249282477734873432212116901593496890444305593969048628477696929017720937848608635503525870431751612958827112371031264619901090189761308582535215759638259221079199857468505396798513233678701984925233245069420534003124036773865781028411252742310328135116742175041648270524591932539441489078261484442271673125163981749799269515014444471810155730905686889433453280934951051325915775177855953314022129333674833847897851105984648749477167564978555139328230051147096469469757222582090996332567709016700125266100072216538660706647551355148571582896735044801837209963148043691117105342503106171339461490433427264461451187109111554639801080480257365508539004071047132903833854234196004758199642509953496134459647058933922082354051156103310409557578290484019467157261091545885960904941235382797218686977379776392813862523059100849256146306098995137672603234358104842376135032982469978474630805514340806604143422326320073418742000996870004518465074376823957258648820283996357844748932464247065575069700948412432552058377375412082720177082868505982818441648297718591962748916343329513942762935274858274406775844210653478538576562680029235129246733002423359766759508717268597161623581305640400343530578122864041427243980741379280536799544269685038603174487525743368771669779144594476560171002332625171333573499771568290432382830606346750929826620278418444484779181366121133491661234482814197175152701040322539604881121944208589720007181394203856010517496131770095093991603796859867166010213638586857245260796463648742304635244734587370351548896961842017405064350267858154282261678184216941884410191165899105487715985499767068078274358930700655752152904470612110355442989933232891199162601596147946420577706065941986126462144424976898295415447856392122502477249189597300015142411975433161628102330339423661130658536127062705452968602337)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4269795122701574156,13114608503522656593273227126945943159823629651160069099382261116028550183256207007870,308309292032646041167405184,5665048123586844494890238071919667468988719235,421299992073399591773568616892126715682942788529176943439217959048,754321922112842629037203791959119402780121130507083917,393664624664718,2079920626715974224237244031121,305885979526585640750293138,13660991552816080000621445310265992361082718228378970004103730953674810936130988810434,1393962083753946938481796895512651570553027,2139417920078073660926666219723,17526111601279579430322238547599565,5709649615979126968417919646865414046215708878,7209832271674580346489691377572679599893192491521256753265066244912336962125896267931216838435215,13600283149938443233110030198801056377640330104941680791189355922544935211537126531568,314022167766269426905622172233281150354018121910670001345665022731349041891482234243352029163272864507205839065948671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9532575278055669217051230540561244496304136663625794322221649378055385764718886069017325203443115407359938623365326578384741022319431934641461251142005268091232243443164034985489495944677161423857894595204090139209273687829728557022155867985744544607472764832336026213194579676180182267354522798088528101983076955213524836851466823471421412076864312743651874879109556780668642007523330166694817006011388101801550819461976384873972821473271134161373943385829206629589187290935352146679967613670540144077589925045123647180199568070861511212170207426662455158960718680032126117983041552998641612836633649064954103192051094284618701739294166367383770788439440003691693800160609857551560754368125676207331410170337369717465077973915787654163138922009617092548024769073838977419077873058351955579306064655843197915809298748733071743401937875214060876028368197923841754734314012092347408071930974656581854622116040840121185667027502019161946010527468327486949995047071697144649749678123490949804996912223790420593076116803106238548425324544543506251244623869505888982781862637070747304668813377941904050963429888494404332296351800111789486227059438414521597229064642627603336764682173734769790446411247623729560672252419899062397747080868276926875531894591083538612099897223459779010321244313417152775107979553112964013771336165093354575775328693969011380646065821328069350683786858554270731813637480718026035920309652770198312857373388706542957118122517464943324607882737434165491503459742874942721864767619803854554600438905069966548715206037113890988661104408530690389745348215360957923875478641919163415238571266913277353564851692429859649946378088556135614387079600727578622388588393973092107227514584834439373038416542828774458416349350806018499638283927521584676200300048960687615659232875269514454691196309663522985375171858004401380862998242370252208045050154220796320501035763193658501339776451095529159156753835907376863912271180570011676089697075947681180098005343679196604023422240164435952670415620938653999893998072909640850114098901707083843967337531456927096237479231347341568765097023873669317892527026400148913773283773878571819707787534514323209206817867352161928487679848390884481453022054376769184031490989014355639902890184955790699945725830114485874772384228117165481366448696519364671136670080153024669326806549708188358131150147450101140144926224035795484563916433194568145441534802597813706257928987503273548669626281739822543463196893087057889939232465564485041421470371576673636674426068896846000326162501796313260011025314088757841986920598580030857956477898494220920123104423465798334906357472843939052912269893160553927046108942805350781934971537834681616951202184555437184025396713220738526363080736947673726168420037545010628177471477345899986566500261867824617213044226362)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [85075865770822368599975559560033870453,85078462236198140273711217080625930870,696978714916476474264982386933970236351165,89160878097989621955873722949993244981464033010370,4110115690790947402684741460676,268405146561409287078224682,327668424647468,670544265361885827702475526467159273809818507465335612,85080409288095339661941498308821918525,353813612683443425459357690297862517008601778271273857999614157642,4053730089504809803,10385792148216774822712206363861840,15255065550300759433314986623613685945437201238,2416681425749963759310915150680,2139419128709610178057739707226,111409931099,80425352865410923026498103261363053406,102681597018764892668892988883378876855114051232626,83083808856980755362601536536185283443,82219102154352463607275593171070841758973279478650,309522350427347328490185595,1225160094902656701037130306925262658478977,305885979526554850129716098,203564637182889454096506513596184399856542192232543606862864616456636563071899,2812866964737057993547611251612,646599387956014178607503746195984622635181654176834461,730408836828167566109301967579933023911963176477008802,3763492480381246631094869959587,3763488851832684163550658044836,30505982130228542017157719531496359,3783299521305176830838654837672,13660976718763345724109228973869096144112521741276380036654703181353903402397647283155,673538884848477163268113016315054440083053513666077655,58492928645972421558100986090490569688,82219101876678064191878129142943165693331823305705,6277847113288743086823106819477637461152046695463755326453,11463938866541871360144241987151364832168125439]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 189628613935923870995161564161329299511865858045275629468523639599279972271741058884053122517506288471519986122419182796953376332255914990101558794699871015798632206564472856903424290468221374912487622195102455526340648632596686967326268729319320628775415963686918447485987232985127393056176500989096128613641401146111858182440831315336127346239554716144277614837493258927127616959601845470884298826258178602573993232291459282870291810955568192007366003585569639579308064242864862609660297614902150274140803006958734764923925657511653301682131319904992402230134539775319642021160631260981450957282524290476026641309046164390218071995768422564981697155073291023684949219150990808984888230012155701154895209106118227851242113119457142871200464114341818789019310625791981376112240337364179720203651774110548111837775756935324445811569301045105399405841440690998862830263505537299816933773284179372056622995438074081185746267824849581950747952690729694398839152440575839432809196825455973942582405015586995202140384980865808907678851069265353579830077281113944851233614939780668926678625141260453342104254208846435707107993189605104300018865179752851065909960194163176618905913687353055450729104246988793968035452971731452967906433995989120925187037611131125813379864486618053280566062064214510610171848546294029881220702864752463851586883762218718229442221111661821134280412978255157138136821343700970298323745283775999898000980881256359105096398867926950705904329164782324619597293293982354604732970083840827646629273983006631128101410070394551928443041446085824721562600255396122836266373503087982414104715029468005785322571501441348377078401988041938396277519886250004337239920809590485243866870414219909008534710080220036289627550148724731939255790588081796570310455335264770088029519936161876028523409938759530285155287825760393578153613880071096385012632810780420078523355859321382808324018302578811732297951339658619890676458448512862182228639736406639821693212985078182335817215700004893866145422269231808267543501331018491517755141215618207725847513839927663515667242750657915685567971208695157912732932003095474490452150708496344698962026923184969583791950517907129352727266645687560682157780673845526506234530494627559146419855985801317307238218919525958510890152886207538169729472354246493625267923647108060642775476550589772062524758914124972345431600698598291518645151096627024473974312812895434621576660426412858674050025563496280422064945300810096283006017106045992480036324140706707024464480573597361110147336336273442199257101616994362817678200233579235506595263334516075286289274530638460526296666166087083201227426690390230245727382490097201273059796147902945681407012515831694260996601066184877482461960842915218502364447297165474594000433890025854910753027396238688114092944165437846254546123116456977652222419397477689188433476405758853713130161893)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [13660991540150878528523791839975788191822604581888627868734917601690598623259652662286,13660976718762904012338095252129244045530450947471224469980922474981042807685091992706,301054408372735064688075908,455773889440793453876880518,3050424504443899282153278153867,658851136975565636971691910924628455466135,3525793482629349026009961342104,23043313114142156444537213973570714,116242687131,670522342837325863494088473302210593112620138337019042,4305947080325702821,745374613014534941810648170234915868626274794756678842,113020544190,50021243569747207994394741403999256518382744407028995677627590,23854457614072429684674580723744306605850722400183039690684925298371601720,2911930968896070590093009843906647091590026217996580720605251953141170,670524169714372527787350225800709424918298238392870323,854888341061520011152530276493108466820537,528176061775805916302382170417901932783035,229719520333741153487627708,2505856629907692962595205686717,2178993308330280545306609067454,2440138485646239925013252028861371861309494568558572289320499582477767,7003277990314707720658174286629980752826738135,3496049064678757844438171133400,64474616915991932551652431732943758823,628619994813569410913279474578122854447455074192598505,2783002856490740222604595635691,696978715159706898119611463301403809293811,61149356139072222536005628371969385972,766338759883060079646052919263654120506185241623307775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10454773842395678899891284242596906784371245325107638850584875558567241582800673422812246424345722058643827669651030994582327097528107212358435472113530172799143316253649188655807935137800347005224048909451471173687516804608637330684600890794143088728393179438436167295238026891259716441132914046910030581516765872925909751836440714140247758813227928011538259860137310969397993641128303567155439294992077983193577886283891754391423446692552586524601052563344528432038296039050805892482215100445225332126890201166939123696126388898575714660032177864449619874949218049804701395691120265392766581010127386981661411419525872063130979721080147067303253858005194357826656514817011723030794903845135762993685019049347210236332696027008985215277228728775911301226336689986387221010894177576499002834268608439231346837731472486032359202984758310878615624553833282631526715302711957816371263470580374143372440817958569146366892901556528054302386047296524747930380721477799087969671188868005335656852929107546227838634423399208665343214960243596408964402575025099105411767665481950766981111799078459930615367713368470259074810058219987631566628002370946458494921237921319181955880856319790525251869514691426070401605934273346727220457041683413570500840932623265042646908659234731248271684148195026997939840360489717833192202928719793235349144584462730472465127598366803536516774927261743493317084716401746873311461760739573372676796198370741238686585534630989472915486069769151017225996226326307162056120439940700399632763962445697628427412067357116038378460723591649065566783733139777366178579424307646429686904024503704713246762713075461914825569661503792818878379596440548496685180925259884978161224250223931220415212870376567782092225776815714602774154959618734052747256011403389469712168752395324094499924488103296952069992502286705787271554640065209404234277779229718191095382727630665816235612915914476156660306874194351958431043687875547883344056686928505123062003878374912539345759356035666627031934083185359541989317625665120970478425429883585267825557061974717143854000204969590664343428387416284735451047106483320234513746688665109821750335205809580727173628418484458702600171436154221252173982939307047817728634138069469665417395364342584738294377659608226437778396757038483440127985382800760261459921408222766739427412989862143585629106956960736591790995851729876690963076213487512398839179323725338400705719402062280576024183142565380816110812080674318569532419433766737577921206826055825609317972611190521971780758017568529067739415277016849606307164422365279276123231989844456562804559252780086357165095029941441311448764093976327315482686261218093603689000018482555802052732868066784752232120064570154431855507527240128338448724933437198752153079680300644361181846087673155792071243194616606107217387422708925553749733432910057429)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3356883641777261672922963161965269869012068519398712065230226214757899,165506411576917374084186690055894607375,2505891698054791874441326798352,115168159249,3188933404172625428,3763492480381408725488492258838,1372093613001990414764367662051616830662240,5517624559100597844890418671166643060465605483472284690022,13660880339036502206249502024980799001247911322666693874147273725687906492021521917620,13053796310215961871587170179098449342922159185462900273756082347644498902894894262044,3733733552221550857218802984733,696978715159736631650144885105955707692830,5397411966592114127473592854693651684113655583,500954135007768895220402264462291083077411,224372021893881589261453677409097783875543486604772604838256541362369491249004,696978714916476463379336339181807375886192,696978713618332922894503631139159767918459,93547211785441432194737451414709401635160091404168,295010370147111160102135689,6106135768211643823853152101976779870358346291027909158820,2783043960411833435905317676967,1355848462382493110697730643467762588067756,6735440344950095704120754345989553524583311280,92084460778198031412871522014387569000846778705849,114094942138,123846600370750876427783573399534678035684495350617854790774355828587318357385387887175621,256728843801492268972214508526978837214620362198892646062046226430,2440138485646092802448173550277280283513741601473997266109420108654591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27493591413332030723685881384305824941475550233707690858101173290966858932943394402767329866002491747664664104033584998295764364553247600256049034630576739376803500136714020547178985476209108808920034308959357599892686353661000717521667049120524901443309201190781044141839775816868200754883932097362917414292147903131720245275183548297897886573365734173085862296770747004595977806754420988379070690458976515063031207604119763851330829547534046133512462086976186574325619960999357015383508901354874909904333441440556641137902282813890347115771101866465784657208163198505908721674823068083778687941499967585862903656493491353852451839545865575174194818167718722519769382576711576314481465067734781142781118575720900750182383397367609925799195793815915068194051097730970673149596506421020791222499777610944918029650690995390858759988007732411524265446349451877529952994593105309607161405972466987782145854229255860749992050526650007941295745906803961831662530789907609240866797281421798141749786188672594331611272902693739109163451486779452268504335925040979366277597237808379539493698475428530757977700819875767055036042939714104262781460254337929161600369622296847371388846972396899213782958592886317480908322471323693945340132585870122891097267533901275945591495630422625596164672714083522028681082956717447652592406675086209289014989800832471253596990820706388099192928382916349992064195942222199054020387692631976304292198929397176475918434555875957823564007374550795752073088004523235261425167322811524141572260507934549497168733605264643894242958862643514037712812602565734063416493024763125959390935848524614794011904930282057321818052395682814073666237624337659499950746111570756899604837909646961527503358857624293973261173182045030435102400951673810273845190555737586155959883224466024393990539022073264382306887882142150009865069668784657961524879059179031047467885202951829249453866448695505327102290800686787018928057622929742624340244834220880223779893943710971504473807850547281094582253952200487045177897837522913784149009488738570201006412752139105729906962203789972653260486094089484104753666012813293697680572641770015566470540778451575948177107081403228299050895106819698313709659661155386786557699548608541372686325568515006370999689404524893472717473773372980494506380536864902450232826820479173848240807139663458268724211647195365319032924753029883836647263264243585630530215851102868106048589619405672583736206647043280600251380373067565817848410482902820192536593161249101164295656030293252311381015386387572805162923153888717633075479800461986359549667559049287724550719119786011934657404302162262691641661876688358031683415016850613936214762260307476904786803215092613697152562874612739423604758748558128474008997404178148913698986469910111878976973267706445531968278283995163083408814060812511461405982989523965290352138143144445)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2771054270328372904258800761638516275853920760014001318110,12668217218895977696164887063205692574668302564,246855415556812377859345996966392757104676124563807045338611984628,2822658041669001642297349122293,5272233687963763423402454316694467913367372061165629090040,224372022096171693020268603237761502350319026411350326938715938597353986337036,28558900526089675608296515823446285,5223298595843566909157872245292767410844890266669100181774,153468778915926692635164436993195413394882715592994,15254194488525728526929091183094052,30506011840789780536712618435160357,4070614040667678711781740521768,855655083749043522394095220007943500608528438974786825108226985899372275418483747210935019879,37783417958417406110057,45198099753389030289984308064023094651805883592846432541223293,1556427526564378031899431710581155131674707735866105762217887120516714545180715438,696978715159825771800767841024046118480303,1203380024952541197647945583918601238227380,1148890979368570627246405889747279896259003,42186513199007738012716960768879830610330741637820003434244542,355460524292497198847897335266386223756413864224220491130398353885,19658330649767849610195000781481285019622334354791263547312040068925139426,80426164181598483535150519161618835939,42185973751597887160077751101282834089289264968882945262234084,258374349217103783254798939010337116233095814288397955790747085299,225275653523901194083438818164568029942212518522968500839267880139917921757695]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 145140257236820187897015769565763704086241433635337106472311384293783016156106107487160250976013043748180059178333413276969731953234823408311792133215299633280919785912539172379378906875700362207679470475007680061449290485929241798260360228280415652490261265666917526937046646889513538832720029770521547110483801512320329295177820972050272958238087387341793189409774850763027104084679624552852632591841423827047709639533684488641435792359993098599657898612299566729819867395010990208579689478374366660481997771080852533297831078789382816849447933858490671247269008196518967174892095890505971149600845458763551917331652894356497313686286504846474192727721374429690128147675970630563366198165605625518722429140726845204681072082357086435719861004567220602095641283812076180135162777706858863384447876691710550885970711215353709905898789774781924940289060650248875222336868240122796201930468362782103321177689736957047053636781998356372768097628668226838507589589721501373895495454995938894018040696540730046162831787474103748635704536645148767387110874942036747369278134366320933379072857852741462631412329859821653151714775926743396897516629142292150233421159728655190426116520748809435695623439034801461838187691200019995439123992020406895762625072581895248962498693508280151410707762312169393386425930945886266081837904238389811505365457871399597357861164229102198730129446945471077089283890136535202722785001058461130754337808515180816148800690398678340572551396567796635286668876013427446803561037238915014336319052481104393834120220059069813444319004528266780163755448572592324012985819869744199970248315275569691768837524101878351145376398019489706840450284871343443870010044506719216579665834147784268652175478331134945275081118595568161545696638261306311701263531335330046279236324008808130673943405434737363148802659638967347439527323241530862606622630694533360289252859344304551948970178960093046461528926129478438828189463098050175838754837378324900750345663586352787317169591456672904684671459791361246537195660683835482618984043973637196169770999134921983772005132523336478756184513528867254677458827021050401864736888967388426376111516077737511151911791310257616193108780378140296846735954009831637725949631841555086398910121895777453018263100342261617196647912415019948134126824047047148928010608398020971359360580974239190503008602049061267940574677045130172977123748455224512289146634041389923546542333741621817455098845457217501173983649016319399218034100418993816007801591358627350061826579278850867965835364742547088386916837741001722491639068914790003689843605072772900407971873733693097881782185081112160356992448516768136948773423863469202178060186204189216218904181204336729323577292856380753911668164790218069862850834221272163064160835442676924300765232863245850122223953331161805770449066768199102217327613)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3356868831231688735238457480320697163241145911187006631604207821138462,86177196575,3531207989615741373615670954944160810751404755224669367073,3169437204099638406432641002290,7847227307572777156875972429367208156514688460437712153395,2466248598445738116050577992501,4630248034129554230,2466248599036051936410014198583,20431339713999105425174209945233851235573410199279953342708675198300072761,3855518929074498364,1176158104351267937225403544191090550909797,101209516902,61523636462724291399048676950074767680685030525205632389021121080117093992125784485529571483959307142,1600899829358030649607426301926262469295788165711972721019152984094159203377490836,11106778446367742500895771396593903706864757654,43392476921829632833875131566439075205292442763277118508510105,1845466298723053779729949707768908905605517363024485732716551902100998317932948388,2911926032182365180241520110039820766498564068853465889044988959271862,140245480879952466342168472090707635127,5517346150706395695378388786807257365204095881446802467768,50021243390157886799173428704618992546269777805203960433617857,3367302095947641991225313733570,2466237713389445674113899211716,2466248598445702087253022092230,115707259847,4100212171067032228439365921736,370281917996879651430370842960261507696257740344452899142741142490,2535573240645593200704199011291,3033349470823141163711287326336464398228541556256002554836378437954535,253892933046525746790300120874029394920,9220516915199102320636307003103454759391935595938707188725,3723878398533872664338930379766,3723982367187467326339911822327,22717170371062338806881139238251512,9500928768164247013523156219584161468425841663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 401013420793067500483022930285233953776812491020234865700192181669713419011700802878022753996475732701740206367348687487006046916323885251079193668821349868617527366723295872070118911395360891093603556588707998090494754740803086256499964636332672194637961936750145647046232332638107666359953638994061938570749856932243050400396743009879982551823027595502558904555037784668109590979869284405525945549302992385370241326232688073590014109386019958729301539570416585115331354350271550698310877668226712607469348358934742102043306981127812561695722311589239420257907795044377235471816304946584148073984177635794645606548105713697435900138011745243838105815542218297029462572600621290274787540113605778022858490642719873651340434377166328659520302008900055645281314951491699368699301887206859367552374731411604969029824754867928978924910130977772036161027778013365997206035004736763247607394026603596442043141702581391941302674745391531743108857490055401718021239984889453897229072941656546922329911789672707182519266428891703079355020428832342809875474416939727429683161060980486537780367839965538949199535947573978724310470767784193375046261601747727335021510573084801801891901554967336239700855746862147962763664956479781719619221892923754118541321480818427166392497698779358573414188603417615020873103414301603416438183380727630127411880415986157428574483849067551579162654324035315563887292031972757752110307348614995078564782608227961623225155981113397180747460657466225689372965223946547438634542721823765304069464410723203331806530485391794021809238298076267955218284075337060353612067262751370027710790860365748411774020327903204485981253699840013390417997853569193030111088783973103985767149618489869336015189008417794299163554072826803697402790818565528410053003423011648946784906069663826861100046816416208121495658579395750856955413244835818138950875103413107689378333510585773074230441091409017840440608454988349430896422101543903085878580013907927159184260940554302693584398639618972814079526569610957072642203527252991595419768466044247873144462043306001030710882536930958507957039315146027255147864473455138896669723590939608809379441593731352994292519546778979423147746306040439306652716968102495013232832353757913333821146930857731481108986917225986569230626934829836195155370935871075523530295794149661096192612638258332285072485526257472032763732190152697541997576450014358740327288123878876653457193258993681544115213874267892783142395424435201024421480776621051355991981303630088271153118926160931746778031559756634151010933947884854725784149803642071608985401505075544843668991738911384253052313711552651373891963867371414995709166474742168531164590950087675185897484736463040286936305739591989095472877204789234141363238580149136679783382180146311597807845997600994377026873213276837672535962742242863213660533890463177876419166613945848801)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4017683700299803678,2139420337929748923379275770913,3260977809439730724,78433863750121253229365445259921337381,80427868003075456252084547428352142374,658865094681134689895133317838673648692265,54446333413431761558496597556983573950013584845873,2139420337929586730020476234802,309521760131561166825892951,2505891698054629703074910252124,115708177501,261158970269176840963730526,170161387157154585189711884206973070431,409775834343965333179997508055831266021909879668640411374290611365,2060181287704392399250813889706,195421348653423514241894932511956533169621024669229276598416389058634728123690,3763492480381354750471275687211,305894982168248144163712303,696982703573930343793219520547930279128369,6106135773694772968534819337285818636280415590201476656437,696959437215928667055878524734971201334582,229723652836803212342013239,18012919148380612995316553119018296,2228553230421985696149980949820,111947459901,86177656126,696981374102783336584288512231770889923905,111910842800705513166027056965771831163789117063019332877240766714985733366303562169462155,15165862569506312342908983744811828898358242703,2466248598445701970702373596560,15057351516255766360188273289934572351768768341641224581842228015780656919839175388645,225276647793341527251349787287627460119603075069542756666724259386006228577775,8311241335253953542042877509940124420226958528031574018964916313561461937626339754352937087151615]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 137169497451678751257729691068498396240826079870826413234536084481104205728559587604179567033788594946951150431674190916530315531580072569107793713449530231235574614844043540125773270338201121766374836311842799240167425626505628703508527186803884615728268091447678927747238767809974091758128160088021182236370905446992059237201668434048210417716832230436769912027186142140191567979470217605538416704762310575539112617819097216188386847897705789181286738142609686511352493125004592472588125731474405324728281695766352963786775465523175448931881594622797613080643415646912740726068897203638949901885063682249248013639396626075927613567904359028235752993932847940649610131669170488864242010833021614137186917180394225338248021721125218997135101026680565012777524844076542730965905939352578509007499208645000440561842840864063648183164203282164040165589701324227352352631043027084051783077117817923054053995652914484773044944089699960258654986997037841775051791190022722198560863930182678016980750116266893504805866470096233616055990637856809286517943598379354589580312351280981368531278550037090085986608999433636713013564149425496806589174385673647204251409726213529554589552605637088913692463639593661338471753911124921373026874186919079401530175295823793060697322431234324689881481534875163780795392403317930334536209891338003543648004336104137957276028390750022087660523626737441848030347547326774163355159929380439174822129134084207698359889701030212560126142320384908669754518549320433316682079886736155425871477158338746121901343885537655717971802760467614908291158217014219580088008350211637520242296976385361205903332469175298322999581367964535338484093128328947697669754995247417275536625066982299068624742410495143303949013885258540688917996601388005133966775609675426804273920357469660859101120765815713158642161284367702885383470108773260937552674018285078821625870911334865680092317265246849240635126963296316097957474357822728799452349889751987645758904251555475706047154716397701385866938798197394140338247288579047099483325107163574329113611631683182192812568241358974665714552516744157525472244477419137247686731227770554757086390201150715695261126448548683122304740775147038794579766352217498622996312181917012316689405511071013899637372281179921359443771609634162274448640980708681103190335583782082984582257386773136186995794170357079662667433493090803232978678614695405502255002833226162158472394522817879952119135767944863892441630326143726480237575845493626388092030333789667845641582623719847042571511832982817377145762632526538542324561855909728951666665180368367963270838972745333763272809352791751913007133945781782964912032229971207298502141640571718455224269969298546962904800475742166987684853385765413883340122491272781840653588366924255940882454594625107650780127789652072305740792857294961549716305051065810685598749491494305229816557010370171901)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1667601506366006631029034109536298456811038984501743212279851117269147002601778892,5296933206669608390130338323956056114736908967441739427534,64474454488345583047091487192010600159,538817876078330,202660011499130490845482617143504845026398367869939353675199526148392605921081,43391177266832100416575048054430074455416295674158314074812227,628620725876609398846064231455205559959739484718378824,6106108834200333315279491860865313469649800127438844800850,64474616915991933142380636037341392727,4630261234711539544,3405119383649791833,14686049306118177408229581032959835,912699552210002187896877028657310940156716427429636391234563779949829813995229393449499635610,123349277238130605825172902185374179550441230975192149341610302581590862714472643466407892,3019869498895587592683262556847208228961110222304976695234512996937705,306633840647542233554670420402250303881282611057331197590841327771857549737866085548536953473484385881562865866256383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 480193240875451367016868763812319825197564794332298675527314342360294532309772185841075069609103811795502568314075584550770945068030635420974578917361237446168217671392712442618986004540536368716439539026464166431178055499827296069727512844892125201619032113741636305993390614300260825073235508225123087223058288380950050838029955427371297682295071179951985003925743717470710897986967569200409529252079940237434105697302045524399713817057029824325064749880609419514343298326650683153526851645894235150406433842547596307081069926348580698632594580815424687666028751629935754267276385647603521293265795372360362439315640741131369352604226191030183467724611950967042582949040181916017787785940840429392704577296783382638596095540786727323176939919618423610526113929494418392164923719330874047824070623800058551278439993675234584543666885532041216775276041481302714115680803042377797150659012181729341797743521217770115623264611142229365937370011283356038174298660209484878068940890362822207952118605625513543099440765820488994418363748249479893201088636371030633322224502323986694363224878191039990294916087037720177411762214076943291984618818012469194172660045796562845524719735663017179062541151697021970380238760019556272312495680856775408910927613442059993963672243678647737144887438500036681152791856868245143971536170533708279046126684465731661630722980291020729063224725055970144136956841727713642397913440227080438621112970720297179515847749688011949496039851084075756943326823020868473813720664349442526164268208163528394244184813614014099708930788206660476093207102322762529143990287188229451783193696577173421290233609963338367558768178164022435742078891278126948513210943863042851890178724929639486284028229489668913929615082844407978662875874632471960869020173191653988122843996547422421397591488194709633767974990443072345683029823668984906026021033824922994731075116448749868811989266848597053835123906095738559375659325495984471164904023388362458000437533416571752425082849703706205406276761683305724141765518401868789664040016571660470995068101542934441366811465339030400819954115513719785288508005150740366150505781344595090979170595298853292999143930864655014050371819158501084482262722513155461420037118202329432759211280417900182941956804896288084970053616609087341557473501240460552361543330974260209140042551825131742041945745061587502484940751202254154206121851884291085686043062633782620085175713907014770360463951277093879585956800701510357154159062943798571450368418127617504240951385481549173918527333912503621795645399518296789340712786728445950320879441045180361702549437355191708970188646697418825035098563105274157050321633435763747283228450564571467582309471396800681631606901549180668167175066106992994330573564641328998283268602896592716100140461385769420096588674050077147895836862201995212137044484)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5296642852693245338444486730221316990280192223980179075522,5517633535275781091458652611800265980586263574156188987863,1838048366348992797301489848024544373015287691025897587890438887892818554616197631]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4954703541711779626119803230750789230366093877530533417126960043118944008698596623002775299639311383954022217711950392424060913543593110328163437991140688634381754095803245086383537702932017941706245258129227527040210407930731121814074296506201112127904191655344609200171566267174329947485711475475218222904395942126054790347062592014208482199023273654096101916765864965199077115810306827389064091230393194885397077220480446205155093415354621256938594595810376551741892558874882968528289930061207063605799570022472588282595280968498165286142352323539921284496327561973489925790357358463671692079531888627152631061924799510543335660476124744694472461101987140302044275427424372606140885437753225119250422609986119505531981605760480603000524606738587179208749023151983181655448724124934612821149145678600817867900115499444173480931140646582521408518579731379575006687955527761310898067775028150452392840755458610563206974745255494561818141847399872872300190445071457730592819075613166437742174082755704984685923847256726071422812001198559972484814776974738443638878664280891365556283272810820044646391412216274499446408897976909263371244929515202521353508947102667674447267796086749251871899840239303756362821862332296293250353507572078551566358048281841593808045998668887822616808536611209907046153141136016336680421827891805485036368715109536263876561035918779330926274235166583927875788670794097040560831953581413558974615634572880860887775583938793360287506202278582604862819357022060392671516148341421979491663959698116458585969290881928356367478887994703964598009533381022614459008865673461914259294365253802791641170290898117761047776534770067007831838235379248011617224982948831928796838577353037384209302370579938207039753595252465383096629968424062176173630918836738210938871827468585164614006652734774573122697317559320768522367927697431929432001376763521335674106282240356545011983597223885767287637959311651322590954755371557006367238080369274602659515360315404631966595740299835283132236862414588630273638311516417971633428673281033298714812804179333569671379748747395512285927788978078352776594099807159681986936365924416030815103154317912850094018364582287719113649797029286527123506932441984760972239852950325650709326856839818424033944286927307310034038417713211493975461632764966612722750025215862945732368476697637777827728670313288647492763205125993123538056799588111621807962376118410630673274359293363770031586759713793034257422788322265082202479245516133822892229027395852252918288596286309210861935400927692355289841233626452066826009639852549954994727530776446198710427228089605649339186652257094432022122459787682254181286852362396604262427878800572655887773913842749128310431306072260457812173622710605310381082290045528)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [696978712888096815043700384670390925537817,85080409377229438570808282338099343907,4486062470865826367,551988664087105,305886717450398385488671441,30505942510100442195689713325323028,3405132584231777045,338263460733443958039404389848451693829817713649955765,34399838300349620723728113476449209,272040189260608449105834938,251792129262273118471965158234045243054351677096021563582556844996,301054408372735060392063941,2047364698541441415170712255066095569482695,205376111140952779020607747143664022477,35274390528624593089486,85080409565408419409273415886410101711,3723878398533872664343494800336,3723869935315049426208776008658,85080409565408419114035370538346460115,185962304237654778731740575571797358976789188057116867313319195608,3763604910925408868345191478233,4129922732009773215860739912667,3773395996563116707419159278556,276875892503038181134447581,16815404409903687393688016553646282997443998692,414710541020032282993169548830363322501181650277264419700259566591]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 219507776170172441728579399423087179112467337193462194576395474704734853196161137212694132826933405889518206158977776860811015829899761156127257004315425187021444680165457102532198524322609895225596769306837398097377278302423821960368788146772969385044051500859827927237490527537988021750643748726796220220084275251276010603205613486750981865436925180191231374073530541235288755828552588477055922504823648252991281594868240446155633182215884908982966659965411012139537100129488484412462555936281205317273411433933864472722773406473741535862801031951378928336906480800775908676133573364888662662087935331539510636306117260511948323277620029246229438703879481365820593162753053404098503493137072432209324222029797173310284349671687076880615083650069255698707628620338788530088576426063057985387651981763533967948193566082652565805473921644348640506112986741468374457124961150687462275343241700510386097518432350523156752770301899599092371673035685606339351562158784445343651177482452826425932954002201626243345024067799502795207153474544147826877018740947362356800043597467808893728754126452265022681541929279567089992009278737571121058557906184684335401977034193388865491983719772073221682298472019039147815039270078587047846762768479295029735255257486306888009238460109457720276873736277640995170734814917882479686846108609892482266880102432752344214432908864102560969843103018271103690666142840702445108667107846730061411927162890886307895968483298858620634152586421250693167779025683054292873233506825363032292473838373036106147960421141925362049313979732002237200598340629450024814841700801326686594248263242610462754787078395429458214429339490261780477867263822119010634272853894184916727632547706282232742263761232262810541078718798542202727978011189354764140973826432677332665764526010044488612320571670321685636436674639298017488854727371055721318953026341495531365954440896272842875052485625926255452074226921932112122640009899654581362391060586828629130384135225816655234875715136888120752021214912971974022632197862627153847609001836595019717801594001693713466438759487764838671129312537502582211913220345213158654742623081425991443277104731783227132114371556097279124752333600252364042143734387132404219170207563514017546163647439986036908588614392220958360972469574120423580425937811211902403251761620444211084699109275512378598064452392201249397571658415709737995274869506898197469510760318316955162319349198476083376052577748809880697961753815537677229038186414571949770102525854894444020086451496320683438680237360057248277869200907059303606926888210427941713545030237851138632506204840319019568687544472849372275327786687500653334126592189588822479274130738191203514104577533948852220266138111401061318583970083710650492332201533859042849958948440461128775375937556720098061695669712474298532173804418948925839503857168019327568816182311663007860961584265866373)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [76512670837,500940842727612975655387475453718418338935,1667601501065371037384619945645145437237730418276485462062865228806349115231483122,261158970233148043407832307,464033369699595,1600848265914471592609760957639088957345303154070845646546845935240361095073019304,3405119387944760756,23855333891324536746637619201542240848542141438633270001314406052238079423,32470161110855148254656,3367343204000643734258934494658,2179031940366104305548482412021969434669506781461998605084237048705977093834992642042379902673662697574140871682698687979,1600891688279219410828991858555335496700045352032748492422539286482165225239000575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 822522102310516407339529842453153834946547474456509233836318542438761591720468313200699377586885443116482061936609386643519209239709408099646483282823080337453138799041146593263832931498706677612617253183928589349186714520901881984729573492195746361561954914072261644277949518010132651311502409664050580045228510973743547247331647360984120808197340052099543602954260667629858648497167464589511153591506394777430533016222736075642066473446980175217756981085732920636185610527683053781663911807244498267717847634963897664206322928635748557499291827909269100311508894463869658549679601041799274607001279376032567465752445419495946551996102346435822615195963702206256812022825975950098488286688174641652596173423003575045052091834237670261283254592252920370515307186146279881173220550450691931948605134617747000980954572281501032053506395044427776015550220658289593519635143638560488422581997944511907738783794409273678373721224626302499017231163573329968414477472077320132691261081350450207614945375111247683967362512301633582849780912001001509681679347099716324525407648821760957108659993107297411655076918096262843990107755245966671448560185613914443140055782065412018096069086317865150668186883370894709755363608398148418868520828385778234378099738687394900789792653933704395002475801050087176777458249520556324568301060756741165309760591729671638455886018554250131936554170565631456420971354263565610536510160826577116704297414158832721932993151902745264941863014193041950911473263446026914226388885217365041464747198728866170018332400333219317556808342791239970992622533491718475396589463149043196923636411008251026159397681269266429695111990522956289162551346334740569143183771266874695575075961176664759327605649848379617221165161978320240484974687273780214525898102268227509834872115601676016453288064330863456212263944795898577741916937209097956111707754903648016320181142173669260043852188977586330634097869664715567917470291582354895540313678916974103695618698288766145195735134228652702159211767062530097036381095035268821723095408419406422460160655973664136117614842982104645159384318199419873667107691479772778489880309384068318004587435585842305666381504806500840567418561782812154649263071696140719752803633767403620086361169371655102518259277749139725450221999250672628965141997910834177263414592995236495984225856086086532699990189983871045292299763231913661560634498971541913370271068082346579257936771485694516713476105980870956737459501982121208908131422326068529163810106493919516592941224714606898675093075130234749484306369952720660426754823658101948570417581476400656479676552460810205790948588503819207231868729099533643554477916095631660590788768965312132434784480876322363294309683910301670864116815475247448133009392380082163652219775761724567582987575571979056928114108060942432)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3367308140872104142332653876872,1523403201135755648913548173377279565178379684129841436091748618253976,33945288105427861026458,3783299521305050677263940040347,461828554846755164491036353,3060342538067312797524101576386,253902021312825652406761161,3763492480380868238557358765771,17931789507548154728430298143438541,464033369765582,261150115777978264850511568,227301668694507496554772248,30830500685095895031989242018281302,2911926031378062348813014456785373111825284648050376352631376046110675,2062681122916541395502900851467128520331995664047547411687983351511002,185962304237654778731740575571797358976789188057116867313319196639,3773395991840173693419876530144,203564637169322260382948514738713391531824699143284138819442628613855558940650,305890112173789270858414059,253902021276796855387797484,2178967920740494672309856385005,13363304330586663328692706706416468132562434254788795390217870011971844083,60430011096258710387812933139067876190084694491113577509300865033314482162596382777813844012887619583]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 9947863164531092489197559461165441385717458483612351180975983138696220106531714807678821992233900621088291695614879197903813873839299477464639025708684490364997559250283463172230774964566751042521923182219064349178087389767189264179305623543040872416878599115719323476231988979218527501776298230608001009061007914870881900980233221924366857391055025626894245846441382627515625170722460674475565037579829094314811247784102461951376019204480940800556297621106502993317775800237813664827115620362789250469978642217667072804503719023446745553708415593105646976189034366038040669527629050338366709722031680155859156862157685704379648150643243276838226044836210514928624982951739079510271877232354122830568101060939478386899373319128594069454809066980415487759684739455011088229591930275217084878474924594389375101350627413715056271589167925143838466280331994524523881669900148763367877248417040854018677578419921265929870750230004891184052511839756839641779623374113010630498357633337288955200773072596673619423718427298294663853980266790264806852363060136150499189182045846564214384910180056981365477970615642509580730877273655782234463850463107452619589688710106352026334659937948102871815378581323391690395478409107193712870271196450222131194965279071694756261289405365694748043884117948267892324430194301791401989588559719914243829920363418096780228714290661833260632175785996354094148379349082497179030490667453600027419490483409995838413543216083684885377292589649520307269994115893676204239748781419652044710390733596294219373675957507432073092334557861824202221269987385570985312308539088322894168668776438113509480055803275396810050905706569227958333522317182507991253805149140797736669500995171357653504961409874481408847755845162631390608751487990101955506338710921346919122477065263919469455991776981855790425579333963149433355049356805587883646898851211248032778070944269082950824284906767452625994305244902320363987765944497804498656160675610786610990464698355387982577559412398020355622685120657457384211569304192212400311009552004000538620622792656604311611283270830421214738585896304391570490280668805245197319721782733737865086404888281181769548118845395534753436607579522672579683489037598136650802179446415166916204675381635627772228461591089157937969558553980523958989095517066711850712457108536645477752452500645962642584591491850556208743067944239859930330867781255392323665538148804481814881717346377563327880828514752284940698383909094422070349128886871764072777350734816924195234463482527965124225725897423278102974319949867201908140373524042307116151418390609734356200693694157896247427277410129884202897361193916699390503038999994362236203534560745850585740596222744636378349521544722796648793649315255006892797296603323041717334279880050461796252769195879639580610701665612744853276775136264717723678589399390125)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [25962742186043669686324902279264346,2228553227175755047148752353375,261159413819881673613490273,2047288275071379202564536148503400390867066,1667601507360518648347811434186339981862300512586702589582368524722159492864686229,631625224633317973171051116414000811096245,4630248007016659126,165506411458017094789034281427580106980,30992789678532008598214867193673957,29517763210385475909944,355459719842531228622865987716204495449565297732433986369936865655,301050276302176912354687353,80427705743796209186721612236208454010,5709491709672887640525387193916657510344178044,3179184782133857213492353775997,45803153812212018874504323989431710922491909462046297550895497,696981373615767782922593417164850370853260,5419550830796021552959839837841738820487604361680977541573,3763492480381300654496773192134,15745023091536398202709564798879574753651931597,46773628223418737879296611076523108576694528326094,2911930969498868552050379918604363874705276524698323179297179152071127,2525669720921750189614031714779,23854498057278216780473402166219410784467968977772714199298337567181814262,3733767407458171298338079652343,111911085641727738516723201010952614723592244296991527609230724037227468133225451779439103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 152808274914951140776439754163690018486067611502606242810961469285626025100499542742578809219607708785675292270863272587888840659250503554920027712311088630812393539601000470072617431247072127207163128885297185616095982743355528827281459166051752950538658609607963386596493549783355457039970272222616081538335917582295823949943410682033511059993192329037912903962077362450905303381495106973461574332581777019240564837384032229987249562308616479504794772237153903616383668845997515409251842653957234422363583143814523891166327659373496282774151954102730596292944243997399496387553128350589935983849121985519627654436159715687070754420055198411910708803557874352090375776379098908588588575042952866591732774246190427418831227300000316780498658619024150329236644153707388413950144207085505766849583145258222646291756159332759324112866287173478932235784042713973198955716196437123645005395654725308243515113342362844382217807875543546944229270563192272925129534027470293500409712544354234462124664777220727649034260672607689673648033950066593972047214706516467350000863352627387791704621279599802507337037581075674942508541587248093208515666183601727124026962408236028758723833035176770085400957836763623629296498771278446547261368917827291135857711784704197575649244258322041193794713608782879172015224485967865516021286191045353265019753882799958555000242450154054153245060084877523462968286005746680322879988449674180069947786295936755470336181127707133160964583523414553907750932471283007871306133545858092789671510148897036465115097667109927987507143142277521279845743711924788861054283643784840421977488262255755632771513547538289508865896088225027754760890653991609523532908727121766182672600971358181509988297778133539922539540902322777945871636980322896725387114349593974801885740058360602079852179590042771741255098673894565064137686113314571756867996537347421914291465714956470363263740354133565800414498894973276375343448934791630933298853733076310015176101001985828621617350397464186422652781730882286925252064037636699749280992391308563413849285649823041463635311531344654861283199959393003139828977421601002509695018645680401346635015664860090583701061525604423680706208742727370984175870254915401940500604756250378467398563524559314992869439591449600487014710260682402364741140983229734374275246764624507904024638824762533311620674729758896043355924560258615269028279280783207891559911841286646437567475249363644436527019682314089536492405267158209930561217418203781384960818110607509546387422962526842481197023399146680687672646942913853371395862547598380396678204183999716849615033189474937250686569229403508491989105828655411930949130755992755915012575731937509804672582065036086255113132931205526320236829068605767225792141364965654258323740771293823983488700459518021816185722119528807890398492700438291744867749779279469452546672608)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1377625204962054981138424988636404317829644,9858089164411542059226198778671796567923636773,8609116764865172951459555762766826943852722733,40981554865097841283529729633281247967928128243389673300310577,3981527350535797298,146892432085930503468685570847589284413,3733781910583041524623104555584,94768249480,696962762638974782829834699979537490393738,5709649634588562268607797672161985380414732960,880099015956133169117532535836789465567030996802174639126083468076828283775520779143947139893,880099514918526104017717463745276724188931861363695908491859002271382341438463436370670173085,107434022587465055577981566484934515186254954258720891104167289385901827767372846096104447]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8421599655469644444069420529793352190274607905917412628979460070636348131989108670887614191161340003174532040059815595752933274393594309751403494634029423318348787879751804738119116355121336474229314626075041592973439119134666122044475853402908719748227352530199308202992693221076849359190959497534072999128450346083942338444757119704610666224054466488256331441055602090131778694570265768761439510945696933596828999638469065640183576714997297961940848356993677695150830097690360446969231016176215811501775847177681083615444953199069701324338915002627010418912336274458180892979723398047159180572612976072898628354595275354506435110562294212700966018201778576952421868244464812132723520174402479242624029275452577643144647690001301544854605646696437036393983589431528353417880756582637470336164994939778796222900758015926412066011723593267609255661184188239323467547204856340699862340875676478290834618220936636730861783627152983829105541020434906306560813731415713126100473352058906053968318033101969502180794953830419703445310077337743063651275565878083059327014227032613488534526251646358934146174334471491223959572393215632419798144734356391648482114790585340508896973604293888638120654917855909593692728070790871084841677079319350954708209963785655935739547111385762503614702778746851674719576253738649465412821031334774431267061232425891109870721076046726766315218928916326649994411787111013609043627325660731592528871798456371667476049250660482077320126234283639736060204631997477969616656914057910912081465873955105496425388476247785838231307782616187451501828019808753299973938223987697223902965874539695017342405812919200136907342135796848561749228750743555422272160895438600673594914002147383671724317352388849286683556767374216942357341800552843355191578437629743989948827629208897939371704898909237710260807057885853156919509042389767249204611810312959747129920592008535318934237937745789121933841142035992408145092313571053854226297042940389094722020848724525710092854726689131124097534480538045862159030021385426259839501991356760458696393120994870326025702651482933334163986847668569884683565103177732230184745173928928314149136134204134539879881002481938331948601548822103395195743099841614514401386042965696293231199368501451221611113562253132025050024228593647370456908132341663942240454434210868925909550144046338208664369407056280399789138015518332188892529424975728451082309983399433379989144074036148240731579647881940178590954090281062938734128706667234775671656701787475063838658426385280365243352614874047890945514703765192406151887049502364837755709754929378707310813606810692936428100396296987759805501481995593277644789532792597768853384030898712223968309817023011572160939040419944153420032896825646583748095707515155306425645959124199284872648022397848279953234703870524460637665)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [102823148615,168167706273830821572112055185643945037,80757600544266084901756893431337685036722810928213,85080734143377154207030551772196125919,43391079082340237869002195766138244073433263883349358444461396,277818063068330149456789276096889240919,305894244658814945802501465,3733767402735228284338795330907,4238846938763663436497638014300,5174273838200919420804549104320636114019171677,276875892503018377040215391,2069121502376488532259658396730630276267360,189425375231147869802389764286326652262,696978714916545807370400921198742957768041,460763976526589072811205348842716959103500356360789434463340903787,3723878398533908695342758247788,308313424697861878548544877,2535607095586705494855033208175,309521317409670403855236464,2069142770024421090913625362110526580735345,275160580959274943605189786606227832179,27585275527173273435013798521617780,3367456857047807555323187477882,85080734133502650473727616095751126397,27666474501114692461457323891506565,3369037809536089478,9817686608908242480069699531586955,295011108088938316237159821,309518217924320462598323599,3109892780192054758674024447376,170161711527160271948743985524848082323,3909592909584809364,3733781910583041524623104556437,85080409446555291025315261403993488790,24989127030200700483504968248901016,32470161148255189777818,37783490024808610938268,4053593749522496925,4053593714894323102,30830500685096632955806379701878176,295011108088938300935814566,25475914766627096899847910121717159,208709485307637860243042913880676154796,696981374021683408729886701797839614033329,30992789678531565876357098164436402,24339961226686310250395827815464371,308309292032646041163251124,680645826567217257420647813165535294668218,3367337155829698741366789127611,37635573774458804387263,763347065094796080839472851092812182017288872358067660,162184477164676966329528653120705019342,51227354403185312182196019815560439370377219538961461190606312,11374430970148408026223771425199643714831302132,20203587728492718965585551045705205,281708053610262798514535927,1393966072005891313583303992896390014189050,251480184870609704674934267,20771713134087215055784415351225854,27747901236672262112155390320623103]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 802805799264997288225213674631955428220120492654342948107514464697623642585022523500053775383716465899602764503047968917051190686071267828460925780834418038660934043641252156397183190800194966293786986734760670334244422450831160037126326528934832735190183325212356571545532964470458257204734246981424221394471567193097275289852134290698791639975680460704840817238668547481387331719608275643168332539816588217178875493656573657770076092216174250833254117940170751212630966303183450209169261536305544535521558748231156295827454624137426249767387298263017316163093772589751534749371586812452396537583563864547697495281073537310469393522977126462271235794681078886564874185524658382316514482118688890750721510092148535471455795887205819313114693659274562270119630258869047262277049798862611622260300759926150088157356414034570786211315807597093533822806239229841219792943145987710163495773881442544141979656309603152952505958100334823575348867337129605572256693627260245755172015255487298025162625543992114931798451386429892784699176935409998436031772240466250011198790563653801500436978484555751846201742348854145632050644709035279761217582229830302747484416162162590989807116854274367669543699740062295994652969581632529833297358880457773569129122961057403621529239381610817975929691956698170674088848109140280136491732420584837621591754120277965161685701073046860559965019680833425947531617205859177245176954355194408028298811589981288250680561647576261812216816016805884665374327049790602071887451148697897721946204635874949137053287458671527642104345837065683074883518051520242219936153489303566654542771148382680954096894952577066834365854596479161156706685560594050619828467541580041257945900641652103091051529615591983871758702252265501039973847840943644596497710087133215512655762204508581044990825762306091129637297950721201170483187231044886149592827637231524471452693599131146641366112473961203004080816104803908587863443313642027794301033779031510911295822190193806838335432095401798939552267439753516462600874485892467425105703125234309166500935822296675662393921409775183763645009094255837823744572917591089954641482618066089882202814852629364350741575757543598583515915180037291083266317540648465160886312304521808140180818176767836661712908192965546527100300719635292773823336612202889871450836995387670891130959433818607954911604613010949582493188715909547944083980893917004451273065184751627225167354847156342647563897519499454225381933707355468004459609642732546906045901260181678290830883045047962608447386918304963365419582640266073326244482484050454911631502609560671033442074360077457446921310101721353838362234461194701962323255899593289621711770231091747403239427264143201174868902572213211107942592974887495315219368428753915589858333663859893927981238765495856726529862869855153348589608202612144737099112480608795431465654217545683324678811030880393241789051208484411054070931927322214916154856736)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [227318677565578017557153854616320654849,302259497341747723753045506,2476109802223597352983478255107,301058541002001273374523024,3179184777706134175467579653777,35274444571820121538194,37340191303813672124054,82955779735,23041728506161468258095874416721560,3723869934872273547238477414114,696975387951878086046353748768245974449928,51227354412163313617627381498393264853281122617676194371747721,8609127665863885164719243966796142371498770321,102822363051,696982703330798934589699265315005591994285,128159419940173977735020462,3367308141019678125708655869871,114096783287,416360263961302281968477328551774860337592975472786291404317278198,582745994706937,4159633284097212339188403290106,1017776598007885200119804274038352149720420436002095103]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 80286581977040081586830873077660651619117697591293304678885325793448497911029232150958463512583169811898814695290880471513783584027418375603688165692162183168172567424582546592493533584919294502009282264218575565938007252945372461390594758217827379569311668522433334918819360597877603883075363663873505800701404752778851393175874288885822397377946507042221221451637291217126146206966340116246864901796675127525437590918758454018091613324697587056128621725177856654252743926608819022500594606452899471288617606206696235349525038820246825353875585915290872591708425650540680060754995271944303729145405513398495027747996724745270955459978188033401254628989971050063314004043124103624921941278391626074513262562295642248476449080969888475465110530202712360379078080383177686114431132751197054569839834766507117930324970285392089826545458435171845932648182736998488033366413818676024382880196437233841314008521959055742427917812478289743321827171912266888552926517651394895956230706990525570155302162357106139993536249052937963310677009246416939142764659268678383475136994965149713000273924316558568703665056401177374668665948327527277990826443943007115529948109614962778800273639091605893778025884715644921122651319072204619777176475035395284110676025439997385668601552311625056959064859830049814934886450174495143403612063959212381969676140581698937943210560337444726666934004038033151692267526209937867812895267773468273553897642794151051642890393731060279108351825332844995034469749940306888023388227142589484525406716801324308124218290572079096255877441048376569220550099323408065326768541691123233797640924241249925140818182488216540822250072823948497580552476315718332743213822666766195940532027570883719134833039007639322059524234934963406079775656593437181824030852683953320909404902085537658962868333968454921029414325102678795123731107539618416545547640830134341999715764183130647273749972944788275470703978519283989790028654427920066887453162802065972261155957371249174251734898585692202264896321021281739856282116548005478514245530144806305417205225425983418197631245187047536324874780413481950266697329787797490795601681372829846615637933133506592123930394267145641502552030595651695393659903278632751350716504115799740447968391662251427129129564859809906188696329564262913389033223778727178094165618263516931821727793639116895963767808034524450690704414541280858173552463649718391739992580861791367743450422796904259849918725181582803159734633366622805463888182064436638621813497326924672916051093390779818391474465631912990485791631358700048577563635396713920523466225984780546397032055027294370856734382853842798800922295763533825171012638479123276626408066702553258568472848832576700138757452082632447151233193803891671634315427715763051847913871254955904071121102561920804680469298648255675826149458256484454246194094130605586424237600531920832071995620)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [472846642593824,225993748123297664182642430146966601763,4486062439458422820,4209277832177764939280869244966,11419337388782780924555013006094598384135028790,1524614557614944906539621125509312399687746,696978715322035523773821349377396588560456,115706871881,3387157494051966750919270121546,3152895787706761292,13738620298054461313885115237059477290586095697,302259497341747719458078831,58441194949686898082013,512428528091361,4817510920336914944484290252481657758326079716,46773717415497865997893809079955547247503487942894,163513948826715592325604758328233836787,1889955794154136005098758281581500826903559992879408595807797328943391950017806612,2535609513438380744113234329878,35274372424054317793559,35274372443847674577176,416360263961068797215707141923913830798367792763336741422327284105,28558900526089675608296530587435402,28884132119914170228036966392971660,696973397598874832533676277728827463975310,5709606073129982796475721409966271971029729679,85080409446566175637804836508893462928,4594223630059454866,4269832506096927123,3496097423040248503044232200597,3451289536271081566087060105192744551837918702124431898417284709237142,27747218134252147851672,3387150244924393752633693913498,265991427100954327112663452,3723878398533908723930865877405,2228558057861086761056303727006,43390098249263065812537235293973028789213104228832974253244831,3723995678507222218809292898725,2079954478262363281442927657382,3723877190198438995841274102183,261155133526670056931213745,3733781919438559667073520124338,49217995226991307795005758258053794776399873539826446913585607,2535609513438380717723344650696,25475914766627096899854507191484874,3302963749447370185869146695969547238669795487696049086406575985869293,41525139137112590804730563349373018476835801621547570294091832660836925951]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 9615980684505876857397639359671213108854222611442534996836901616970904091256248025048004129001063318179794338003817066526811100588797773725784953602558254136424306376695651445846754710916241261451610191762037659195796538001175243246043797938789048036759174086993808458855089328951312216863368995352050532850762863649569077459616255516591086042097980385496393312616376692905229661978559555233035869336315626842339848299392543715576932296130776773975514826621030487677172150781442299532147884067751478974998319573438532305136886213052436796209174341501938255653215358159556260727649652522541233387991104386612740407864715159355342951892799566087605266322789006392599243800799569990903506513234816294216587731107076219055369625852701254861960688383466290296683430403873973097579909285733755612433124325623600717854380300801530643543276088261316446502191669246166853818842569559336080498918222472981014184708410052683103196306735086230015632113269530294035574821194684586337830694293082608691803996457302779240424045954566556923365865243432683913286506539008800430130061640689059166680581083171952793895303194394290286273525036063231261385583089615134311106054725396493577661559547266591344303022964740451729171333758254713254768095798175722070239266233957032353505023379238184067254729300443046533779876169859955548964771043404929854187121084947580666430592203503815628781509357892951251431575184119812210803557553333634756377311899488661884528777829890914889151575307832407989228959943380922025809335701737095513237971455625737101357989752157020010692030928738315453910017253459292709445639262005190608412991177742932263240912749890626229676004597504026554443490808757090033716091516055526868515286048881513225730539936325310439953133135356993612611355251301386640750720942127658777030382265213438141469969398693550435152702168777944256505117313185503818517023861676399357627758676331109888978408823646165731716261020860137497374409718955746102440365681743238964026549351113856616070082507468551600948591433531239926934608343000961346225832634772162703142852401736189609084728634056448896927379029814287421560587229314823967270222119406922365496234206047653877210962188958674942219174036130348061774551390094338896167994660232263265449213896590385521758109649491025431417051693285569530468391826389221391874308515433089331924913969821401572144964826913903043107880305595515339509092293333539089839930866214664540395717586671957831120944009321375108544658674276906873019064786620191443369997109322664710073863365237225242720899100023167788399356913281028630299774949305181927496619713384119438085182309204658211965983799466125523766853052021170550341994721820722426127763607155788542341120142858507487696626852256431173480342194025427117141317754764783510410090796279262533058284838122758329301581885226104451928639926603962469832607622069293059751634306096913953809608262592737908200291475332394984461692570294211279181118752868804441810960648348)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [733405280515422033159703674336358122374658471311786595,3050428136091370625695795004022,811318243473650799548487119374744941150850,85080409446555289696609179166680171141,2864621454982070918,237277583079410889398664550437978129037,2535609509748563508813944898195,1388501613280131897312077593726989168689815,85080734133502651802055275002784924313,4139817788514937198574881751706,1334056433761336782029968529418919460487863,3109892780929924521622406611640,85080409327713050205361769213288137403,6253339157256613981359252672227110171034241140690428904142,2535609513438380735317409579742,631625222361430574600788342190643834667745,419654487638749878251977905048715682998743733845384589207941825392,419654487516093363569493338954791860838823510434741588130208826255,419654487516093361738022273435417631930596799624067167708321825763,265995560126508718927528934,3437809561731836819394782272507824907412930973213074084299095413244924,288968250058431434409886719]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 315521977950394884386384677324415222367658297067701391926558915335509571884921477921918798584868334024637695516774618606844840061166260625835232998380365569102748889223804152410478496380510454290656707375677192313054630816827580549009222781958610013618237017946979331192665748876855092884053608936496042880943753727839028120676311668749209416071859738403585877822430884310447070077179733132471389998960359950493537374227699905618715728754162540514846568895956545151700703980440742067597710565469282226530753301939512978020059500429557624110453642235984366968626800539753847602182561504709841417443403684458958844070259938036586933373546240105690523312208534539979043065796538536107630406837492850571180819350553128131869449617669996709535408386479986248440216508193820392493944418363308619374517809304356006588561388717407139578194773157753671993362256906247542116386780378367157331883165907021273479212031191801883023271757925562915948464944510751012432651505996560285350194543407809883193518523561624712925801244879857793175499208768841765415515539610436233701299941972636370177705185980744990187239801010793644377403155790299865398033983278606623205843114958869591370861034743684407394373553199712570731280837886235547841627722801106506888118264850622399960250254651227640819588861515502423543442619573393762720899337002703890656451799450373037170587195893133963246378505233365124099051470173330420004935707147990795119621094568470000633288742526483667918851306912411351836350359906356730201007600903133490713413363001174784888651490882510159708123251684988304427077282669050530665403412878579763751817930504284271421665848780641620282860903046163682802492636836104572683306537834516522768386468013229098061050317076613034468334751290338681094398769928542927217185193138990484008011397762225963213614025338167685485776349537999986745079572926615427347885930444198381254172547072669961545564032342556878736443109639382924775528634378685064738329501237226164100956827087875445766028320634612539315477616594240289597099261291881630414272223655837496255974859982585002433880068324204848494969513836049371725941001090291404944270862770840273319588602934805839002861195019066925713026095184689859048048127420587542989970783893656965185008378119537377703807904564145431046522786258915764204741222695278417177612007096889840749431345195677453366187489934069588779883636235818525524296417251023160460217626370919212103745744850369483219692734602398906011697730553302667693317206291469639497161535238344674039167391989338813701640554757197108902977883942913712641578690647118889545980093023778554629289706554495543960225375693288154695645724265922764400711803785942331324209112055601337556733099426485818136127182767591018049390747235920651741662133627891968257920926335347436994354517603579083466276999222938917075662286564808994473001588)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20690563683795981453724519863501849,24340010744287881665606823780434975,6253339157256301362550410659886107631595160597108888061104,2535607095586705459666366153906,3377255186353266526451082478772,19473341764272217500552294321603765,278086736225526344729150646,2535609513881156660471224091834,6253339157256301613006211002368222141101673767066321438020,631625224633337783838457141342288332080456,51227354376243624196801429658892908116675956825131198617896293,419654487418013647126173979423915188479648595259577703409151002082,5068937347945953880156994954797638900363816237400038876540945643750911]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2475268717942356311337807397752103535603117186758551315093522753646553481890886321176510330118514332948605938000486247953884914484393186604970982636211027850530728040170919267954425073187845950053204873435686310518939187782227304559008270256088418083184447979453658437827216412338258954903398048146108389219875749276216778093292690683130303906821465233706401914364073877540860703876500475050676506868642461285747617720260102114869199007961338763805712893579435830031186466982094456253617481200294643605265154000356163480958668045761105220347364469916761086262968685391856453025954663391775304085086592501451916909080478498946567087459035949973080014513514322635229626392259182485096759831078020627139870883684183908292826949137481558122040601690144208602962871198304922871279608370286669124132303297193241110079920091611877212257817740928071899049040398651158832680181946648377491235090376986556693930621339200463663501824995678095303491829016688166987046112520949279998000309586256168075254589834962903267072044792394664461395165997479383693356039768811761209195585242420635068904395783692232712118416443818548166067508801892149435173866595402837725184480822710230792521989393605129311743223851153155355721171774205425978759032484214014748669529335526367443957714988388756187725207273722460988159558037820882915309333151918204954096497710899218792308628505885627544845215535424994824333722327285124386746666708356154377060632027062405330131313918455444693041493409050215644335284768736494334355119320072291709618513848481192047284169476801770409040881434723272725450293060595555145376029975907814487477625028699247658510874049105038980629731242944647779403436431090050346277466996258907299300189185082107632486776839960045594468625987427281298181066285325154482534605368667660617027835320065849299194094198777241062844872637837868873606312629460728588835084327782549197826372489317009206324609790476624824409585860758296844003893791749424096499697984445813546594695196304934933842635389225860199088675876710906353458593792471872391979680716492631140023229195949094793981522075234737621092382139775386157223098574625114022615935096845757146098915774073341923382179810571176872967482128551648970597016088510104119581660198591900734569164984405882916358652795342713335139372181412847157595002648933707006808449638950227977961268412498903686310661160436379497950351027258297434945655305222869281907781686861327569363801499523518571542441917358496737443734509701225575628463347597276490742227927693057657119176013158399749010995598988524896697944657279670880259296319351035270524655325003234768481527115529645285251890857301699729649837045215886591163908162053432742705318633877514835576155400377333288843606126823455043256539355767122960931360332659155016742979263316923513400214903139269624148)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3723878398533872664346716030471,3179141250915274771736566318609,143573987109859426783292477270082635625,763347065094763349920704426255628372997445128164886417,3260969004756780946,37635663806857926166420,37635807867068273149845,2228553225847157128276899809174,28272990831202523395643008119694970382773799108558679179817379950242449324,261158970827684766871898031,25475914766627096899847910121719728,2228553225847193157073919133618,69726127061985655488130405614980129191491400960545804557343398199219261579823530026933906044057176002,1039009708461263421235945349191944194873391068649926561732543563090115918681608803726806894579,5983536107403460912168503166780748670043546104367439333371,640612346364774755979063315811118109345586936443389951]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 9589418220286174016481505625224620715267749717645624339121753979003606114624558214624045855473691735937639273402220141527716774195668719237316838011086032286207833323762376770557138819714890389743905170116439229200492973494085547878400636912684639055676807012399119993907027119213878889790393033533000851227909807084110334239626368327869140791005516605714515577135177551149235873389064939008733233572731359772330631553425627691693559771724996239082540492763493430597985160374059979481599461293815349164343356549109642643651319257903773626294299995176360887525116684522481580681293957181141281010731744826011012409694974761871908250272404784925855346224251499409079424345865720149666256424875166751166220919442873014123012772151926151592809160506085129916642139295893409229806770851216945905463009858055609605011430258242261414570869204681486891662188459211536730032101578776088330089000016973395764024492049625638047329326520076147560332573875428789660978850720381016588143453630983012720167805789639472284846748919231712296491760669142110374748041875548568686486531437060570026657025350980238549423437146102192212426798145392039533204652856584173397736657920417343538210497904777124050109005155390358727695855512125614214516749956791712448682664707580471345832053228541271826700957891001683091405322180650030034740247478957890799220258746199524040483918286944505751913478743977855180606871274281493252339139315086402503905715833266350637462656105448328722794906141398689624989416644251786484822507344251472396643316771778624510326966877351376336147269861271566285408507907512757150985212574551835447117947632919195705218877044956462800933291730320665106265765181844394961626778074589606769716723790600090891806918668411272982171363048411649296381831180613502330163139719490629485656470318567877184845009457826472252534643155254453916998246777189770405978700055908537201215792696712181842770647800129117312993978912277014449294984352482393298125384692902146815471056844445474855815165438049235531042103680269394835828446744188972723407419170578508852179373839524902304551322841224603546622438560085864940974697409703762561765052918387594827100188711057986545914799656060000069471636468560043673036118320061688255956133419730484065687843963027741205777466212215719906376639928761898719446578228089261082807225298738538856092884632015831360735649022301981021170720130284929075810663417995895928367288122906146024714519875217100528998777603484302460024667453044439447773374284690460515007345059282041402466712930583977271106474002109760929194415501142445109956950612049010406722300724205123039142636223747669115381141450380244163794146630637632685207679377383307640780150670980431855012371074152378296938149470795524492122981570232564787763614682314628777130889792025503104615691961345172710684867692700)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [261154690570570116933535817,1388501613280131897320932553352704697354325,8430667247133718657670989537337495504469117026,11374605215990840502853080362509074617657346151,83086567334034467470276515978724132976,1529994602086104729265390968916284338391159,49017127980445708872144522659086146641468634939442038584199292,3733781910583041524623104559325,231612340889211071657769647369776420041994304453462997511570239936136435091685,275160580959274943604685319674408880407,3451292826074526781696164640878274886259155077816638344677635362540009,146889511369394916912506330647872031210,20771713103860527412232169717484015,2525686645587860659281306339826,2525686645587860679074663123443,230704401976342352743497435118501940472800511996823165237146161729430419294719]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3583416562770711110466329384873338116341572792250961777035605344942315857663339420880810649357852906106104714979185505326246450502027252582845589434369428176742230206638129962647110373644796993287325302746323071715768767464581576790717316498135350190607935391535306460520336192605487158048612483605214786922747532212831103805977357206749944955085753670005385865532713315221241763713696843846373803946451019943423742497193971954812536650374140311619569476033962512611532683129589118374243938794435136500110639239250642484768631637413445253169975019365399824071771326304827296822537532823110121769492730848966977322007896108831127185483438624922068050707547821080660589283921673147502161190211129485718802879623526501433423443524361352760985515523633830286038246613226069018588746565152434814300500664265525213665798229903514494473243729771707172840638851306519703080085815131619566456175424322481079587167733484173862143605984830782956376125015172063616290521555231660480797685685433639404202391023030634448624649187693483810358260148824845156547685906508443090215515890631613850264940830037481725096456618804528865790401488960622924574032919376348443566468706708243116698428581492745386801104201867041687965534653269516574413464590910178568277834274140005789455111861909461827769271140387982857432998567663887639458106033025153113376871628061013998130271622478884816120868586342126227010887680382798659852232699548301795003996749782988715697108773974026338346629500334897300500563733713390869698431567301188822193888235563745650569072627597619797622388036492302994523648290778760607622758710256426520574420401336437363979163931049589953723917593415833783099175233788582665899880054362922133093137323516852121354226961049713634318453355851834157806768289724844159604668413091351163416887511412760035286459554817949659602943125213929604979840016723406645125939794219281746370568828595826159840533476629732532895980900382809472212425112395472933035832855512559487729433482858302414691713577937696457367939804372576515790903263674072496696177104866658854742229955332533008050325705044567927871897125641092342890287469281705398549953230015110283325625205238392571543841935496515326303649700192437073850655343369170382804585500009530019115341487706636165365703668803339076922228692265735375840538444353911771984209856904635354062281795716334979222238948819472558456841051273453415308993802246114731949907110149982013963871917402691258119956570451494121618657758498281458701027011291658069389289576308400084147453730709163795105194865793338404200652192587229062205420964902960545443289403214945358189585081193448129289102370640796939125258685649541709587497744016474963144729320488989607890440085295148568998216506050031002379420992141219115447644424970311844455904057473013721463044938208475574336505784441704277033287109404167131376)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1393966071437825365387176421834016080841228,3773395991840173693419877059085,308311358410295443220351502,27585225991437814761618774327347728,170161873994446093104884662605880510997,696981374102783336584288512231770889931297,5709671415985387214280922161650049456648636980,3333000207026244150,4100212171066924124447533025915,20771713134087657903736380098136802,309522645683371894986722066,3763492480381300654498920680211,28272990831202523395654954795885460247657533566424616743402773553743285217,50021464258107577794358248966799373268045011810556284106263522,11419370059213399892184681947863272733923822572,167491896118407033052327064748453546991,763336834404896072012032015329513612835120644589243377,295011108016880720856894454,30507200268062902109824331571547128,66294237535821428561167010287085716811234728901137739397876735]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 16927482018888691207103550898030501742538179206630572220089405361029956027400659946786641001030254118179453990187454421351172486129483790212683947863152648984967829098829614903869905964947505503055168795679026880634278006887832200636848098744605785453243747032163874405195244165299888965990652664177292100915404943363399677075532444727325974779593498819041073757494745139582743702705498452520965818332050447564660935981141779751191086755490472200172758800310864395322786866667794319729145893629269015850629474581679456587869108917013161403419017623983012088193305143434801690998115965065349146531218537700047078787784179108891447140325644489254138344677868116788209881015424312535494414462285359226302631365322505355800044858111579304716705625251141361528997432595557520966286042932168978536013436842770798073310741919298691921251083277802567028990505140700306723726742730763408888654145739899147788338427661607458044506967906472719604421509700106639731551603385747357989942222930799202008042736570480162742269071587464355159047879285171638364389578273367137751182353044797938834848290772254795323406549221529227852116701687528178080907743207262360214376894837118709956399163393696004154479785352432854183036712706041753539333046808926484155417713847223820893905349560773489858799942951965171021817982453473149988427692291103883585123386686319527009156495542636072183443422147734871708922562002025816136134305718253838208779288606864536857891258990100734758418392037680985240781609460964348751920254180946627902131218897229326994385680238487510474840627307039724922332411273120290800592109390899283680803445051027008797653103921716588845708353440880844946433519665117379625634705774603122672707578364818819491396994028712035738722766913334930269309535677818214962654274873593901659084976489154812843887877089839423543818389282447311180868618994045869260930701455029560053664588917762352720902936626381149784054735958115988364018786940295007734212395652500679352947700030787402170959673657117097403177282542267070505821421251501342153407530527808019041352464635221935202590303940948319693013250212776912906359086116554606899264984913302974581405087764497498735736610814712759158207075095416776583344358554108231936926056135408779410831651292006174224431996268900899335211437003736445428341226267767844093125915341532964180074689574347219541144910645932016558467828040861862138575234656697296080785731390600946122709836289920164237051923215146340807057451757053102785146923297015611253471036683996923301645318408283872479617118379541072512218457472650548039834169423192454452378996656202898455693420341972283131895453035093569998256345874082690608219609383971417996585105705663428571763876093147593272599794732342949012818051976979328798310370458919587953024877954611134136087453147041551418415694853462470865870549888059296755848008842007861489665176677747681160370363834365)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [295010370147117771401088120,1361274370817997264504687130654354963319967,170161873717110042143558576968635272471,170161873717110042143486514976281906465,3405132584229162274,89161234958932730654191904971425666479394146504049,3333061792829820274,3451292826074526781696161474107098554114515939152630936190918949490075,28272990799936128412753033696970103260273639890629910714285537500399553987,42076483526429155699557034813274537012952292001455790974679561575669845490,4090336455013078189851198180852,1239234649656232314649227126607506184886287383811476990,33670038028390675881340457234484735]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1598910743790834637743266647345189801141677255941681836675789969245886075210742077709637634313196186891213605913101078272004640586255050160570644175718997868855744683205604842492531811858024363439623759375959974393046094052941133374844463264187745722566009928328724671380300032635867982126611195016287859992463134311812649107137887938911395360728753968974444851477268900816807290861572616891058992897579829067291920541216110802091377430242554069410176406702600101234522546525859873738288382666230246715452653080587923167352175939008730845944865897068827418681661215605706690653625855649422393962844320840636188570918959111612395169377378320100689336804576082944120798811328153152090192908929066235717274912155897323990334819621091834638630533061849565475930490537747860141880350385566041929275728179054471165309823846584960263844680596680318307851822807111978782181491494186158818881773713509524836698420252035652582278999772354649999121127241150871202991371003933648651045684748553329692129033843508833282786455981432345752376425443292660249939929321579384877049773487162568265790026997245405962761207606310833297861619286459373162000562049391589333462828347363596341842074839387655345883195592078521358424355415651464400850371487258304811399809215418229254350034668308982739361763032692025716021315482242988276488660180191421880266256321436773429750394159601100244982857784096520129106942606219122301374047991294729890402638310594144766280178819838188383392942048162182147941676278497007536216922775657489670642873459170158436828038894727728908605335583231491269066461573087282148585304843205513229940697549136994951825262029942667938583173487959519938575875726439180702622654159336119257272247963789188779286688817753499062153611873283395707046637441654996425543992505642373438332683724196044912644311906954554778729845500870452864778971551849278175930537558961660821140819941270950324654143702922981429560316262623075807354813270500141594591966774302376354025775413287585684134333815451992213316684086315758846457517345044143297566505480934080436143818288064136940799502296340391982358385222360924914810099018472384456057622290392280392047980605760915772155797901940229670408507523280240278654700285526468175045743481664625551422667303964110543086161276369660028723829086411313962470213671448420546058758011139415842312932032270383625141853617463470746191825202002790140291355643979924532353661550483059162534735142513153899109222528137053357215547252589144907894663541090036417568722461521448918553900588578550865208362424941249914120901935871141166598034024712175507380437088827563321352789029219700825513682774344749000627612901033391812916862098710519550882201533165317124169051039437529562391853289859946733950349037908439856112923192162239437728163304612)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3451292822257828175383427274108134764259768082679244967090741360086571,51227158216814392916647873122521724013553350594389473474530863,22717160465124173262914251029007921,28883300214535773545686455465168434,3367337157157936372267916512821,421300393342020040937326807966262208565014271332408640860334739085,673538885071468252455168324742470654478876550013472412,45200429436969505524800624278022574102258305568532529878683309,696981374021653712680776631060793294474945,252568654493521373645191966818897383110,16950243347468194056296515078833350812422000331,3621195402294611686,327668424527592,261151591571659518334750441,51226667791294145654697231580479289433889730212195843090829127,3050424501049752422387882282825,265987294813891301225680714,85080734133488141592878647091749605196,2047343430893508856515712272018072604036944,3405101791461592913,4100208542518307598323219844953,10385792154261403776670171677904731,3723878398533872701730648805216,419648862546344500389236737131200365235609565207553576987068354491,1388480343036021127503721462058792428130242,30923261397104508964712211331621226245219439660749940161171889536733958109,30506893262560675186602127021330398,30506893262560675186564740404760544,464029343240161,464016995143650,36011575443127452585957,295006827147071980487462887,3909313615108526058,3909335605877952493,3909313611885727728,295010368921859365391847411,3909388382436478966,3909388382434512889,3909388385120899068,3909335605878345727]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 4435780659668267199861962874570436647119084075186750090408314542955899163666566515844647386412007747867094998086944088042786323858938828522759687164667374750116234982519431508145818889875786684908804161298558350827908030692377470984222304021039592285799096679229752006455221818178320101671947084864690645590672919596651470073658631831019664512490065613960186285358033391325274181113269132554493114096218691426291832002833788593205294528037571480217293806298461970231474657113693119143027920195438381410918068718815059179528109251903755873205830462768393021829158895281889116602581215800005767352836189828999747717936751548084042479457779211140605775701035748162041496827575820286378701063614186311851031864952843150320945075788419111199657681981237960774565182253261976980683878269285351558845802369571810911323097605944010855353600980345996862999529992415888693436443929208216578508989622089794731834290092842538960981170739022659432840797582760590290539749027831667052201035821631022736769731381276127163691173014222036716168384432328297961686830924762880920501029309388873565687047396396946383754123162805142552641584601752602630077437180042884779990997729417544683356745364691415831733481952278126977140145705902741284245846043262289539166022688131421106710619553025605616523459641048108866131696183222864510179633558332185168220124025990505158366170089626495424355081538741903282343343254902338082128061557081692600316858849554345084660898420939647921060778218889176695968204219156707758876354003672223290641420339127765164257042501534370826000890885625056818805499925260875359081704615493605012730693132809495763423355424179441355033479145275474426232786533669319643152275057574814428524864513978260434147278530711458375137876500230909857488307943069419798634965770242219558092677227203026780992601737836065765630071164015364414766463129861881193029911129804758090725999724892606314179714808196906882603890789585665582978528548364178712425715389128635123942129678953156782310223609904274506568364597230467524380372836282521464381909273413202721398553175679149260386580356412548056510973240822186280431551593210273651193107162502787213471152837614118795062129368259274510696967327990981486730678009019193526969635814218564774809009126191422739172960070812255027031249047292726433588813554665808167358563805537851689565409361187675758253350569615895957667074475996473929557443765798568961990032615316603691113277033446168957044907824454094284580502438030147041032859968299756855343869726829558566142534550472391878416731701273288080218001876169874148484033951597270906274007597620755478659562183807303715528397553082234723306745954092002583324588934901677976291951274814153414916116329918119061938531940282689165973435300319343826852026988633969587621410103963616926333869690818445421199597252448051919333394956704770173660666350336750547923354597967345909739119991582521562008932142999987332474561816954843333390815513957069469910471096313)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [4017421996933468162,2720464469087768581,543190959214599,3909313615106953225,3909335605876379660,3549128999011897358,3693384937729839119,30108635386924524425234,327677014593556,48599969959619527745202618936355396266441690402839,538792912637977,464029343174682,309521022117658833593454619,538793987559452,3332927621004283933,3333035391398334495,3909388381899214880,3909388382436085794,3909388378676416548,32469800785501563277349,295010370038993982719676454,295010370147111172987047975,261158675986180504375545896,309521317409705596817264681,253900693057180352771149866,3404994012745977901,3404994012746502192,551988125061170,309521021829217316309454901,309521021829358071515533366,393660598145079,2792522055609634873,2792522055609700412,3404848873453015102,3404848875600498753,3404994012746764355,26861179837974454259782,26861179837989486841929,340889142710346,2792563859868569675,2720464469087965261,2720363298985627728,297428516934245598341320785,2900529274313134164,2900384138241265751,2900529274313003098,2900659049165967451,4017487970315489374,2792522048093442145,3441091004450426978,4017551756753850467,2720464454055383142,3296967015181275240,2792359320372531307,3441027207811518572,4629977527157018734,4629977526082490481,4629977527156232308,4017487967631134838,543192569827447,543192570941560,551988661932154,222465965343991384744153211,261155133346521670568661116,261155133526670053709992061,295005647204097173703250046,27747218096864454398079,295005056800169633320161408,37783111678449780805761,309521317409705588227330178,20771604159083880686265386021048453,309517479982482315373727878,309521907705524752689811591,309521907705524744099877000,309517775202462693835427977,309517775202445088764481674,309517775130387494726553739,37783219778036588040332,309521907741557939702288525,20771663611648759644268030440984719,309521907741557948292223120,20771366387544971171058219896590482,3404994008987881621,3405062204747042966,4630186451814731927,3404994011135365273,3404994011135889563,228505427822304283288064160,3404835679313481891,3404848875601023141,265987294922175630145376422,265991427100947726281363623,212794558642941571084341416,265991427100947728428847273,251482546378114711788474538,268409573888082164520538283,262354761052225871796818096,30108635455098540708018,267204780931709796950397109,267204780931648221076181176,30108635455098540314810,552017923559611,552013628592316,4522135253719863485,4522100060757840062,552017923625151,552017921396928,285334240503034159461454017,4269929250499743939,4233759698275684548,295012584026615990945009861,4630221644776755398,4269863279802077384,4269788524017242313,286549955228785302863794380,4630252435397300429,4269788517574791374,4269775323435258063,286549955228758911361667282,4269828109657067731,2540322667446685908,2540322671741653206,2468265085219918040,2900529273775870170,2139341748600321390945778553054,2900384138241003745,24794892297939217600739,24795396701117885108453,24795396632935279284456,223678138114639618760298731,214005550966207424289493230,223678138114762767283835121,223678138114762767284752628,280502669871779273676968181,251482546053851139497545974,251482546378114710714732791,280502669871783671723479288,2540322671742046457,3693261792425693434,3693261768534937852,3981522957050466557,3981536151189999870,2540126954376941825,30107626648766975103235,26861179736819384504582,27303361114260523241738,280502669691635288582148363,280501489100014571170844940,268413411711666180753936653,297427631382417280946884878,297428516934219210062254351,297428516826132819005362448,481642737193233,3981663689977647379,3981663682459226389,3981663689977254167,3981663679238000921,3981663689975419163,3945494130235167005,3945494157615583519,481642735620384,3945494137751359778,3945494157616566564,4017692487531319590,4017692479478255912,4017692487533154602,4017692476793901356,268409573888082166668022061,302259497161586142177218862,227304030166014491901710639,281713661005971689616757042,4143764709392568627,4215875087505740084,4143764709393027381,214005550966207424288575800,3134881389465751866,230931693140413786476237117,230931693140550127529611584,230931693140550127528694083,4215751927169667396,3711403721937441094,269622632606906276981494089,269622632606972250363515212,302267762383909433500455245,3711348761386602830,2576369085911159119,4017551754606367056,3152834207538499922,3441082206209921363,1709724839472539217797954163137189877010773,2416686261009979831313793175895,2416695927988831702742238646616,32173914026069122273627,267204780931709796948562270,228505427822304281140056419,228496573277049315358855528,30506893262559937046592414670410090,262354761052225875018043759,538793986380144,3981454772028723570,3981632903649841524,3981454775249949045,3981454775251784056,538793985331577,32174922995128408396156,538792911589758,538783247913343,4413934498418938240,327677015380354,327677014462852,327661982077318,3981632903651676552,3981393199377568138,3981632892912423308,3981646117386998157,3981659301863248270,4630186457182523791,4630186459330007440,3981632903652069778,3981632896133648788,4017696910007619989,4017696894975234454,4630186444297621911,3909309213839217050,32025871844267962454427,30506893262559937262784987995099549,3909335605341082016,3909388385120833955,3909388385120440742,3909388381897642409,464035518763434,233961733657485314798940380381366473132,4629973128035979693,3909335605339509167,3909335602118283697,3909388385118867892,3765464512067817910,3765460114021306808,3765460114019471802,32173914188804359442877,26861684241140236865984,4197792511221322177,4197832090420269506,4197814485347750339,4197862859295969733,4197726519854125511,4630212839019925960,4197788097068683721,543207871762890,543207871959499,4450033669553017292,4630243625345503693,194651372802360576362467794,194651372802360576362205655,310712679712929322119516636,310712679785004508343488993,3909531332636332514,4630177654647837155,3909531339078783460,3332995813542220261,249909873458461736281574923807824302567,3333017807532872168,3333035391397417450,3333066177723912684,3405128181887947245,3909531336394428910,4630190850398179823,265991427100934532141830640,265991426992848141084938737,285334240503047353600987634,285334240394947768404562419,3333017803774775796,2900529273776132597,2900379739120751096,2900384137167262203,194658309354667810784858623]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2935705120750346871385715805226796702062929286971973992409704478098482135018114484197831766071701628946124502474446734662321598021229006433319748206657955441674708524781226163391983887748514716366658910250113417496729751466149896510876808812441400429849579976147665936046251602798265358108196576299772882896537234567916008385353592552795912420131225796618847465245214270623392856264663011336988693202805458526858438019382790129677039716025381245084152131165293393480538650958964230875202201333183015526488271823699263519131720320055955969505184962024717336603820306085849266494923086039611308512787673864310646744579870521891359513383914435190804199791846561627706691270051427977088565654382131556321316325408068096803127318826574911381499723422596032643165928609216445731926200438498274298410952715471447256845075286866578742326946684778583661022439929805615036442969369237290589985964206024360007576550700315357014714193581627657161979781083523083807631567536836927063473699707575117944985847176569267421579640488630996993633131090110365741075180335266425971034467575419418646783674223369487459922623544629752723899073323018588830604157924787294910949335976239837859426908514671307494927150560255376619712512442456134356013063568695840842566152648523606069723380554506513108038830294841499406089019821021180988291918947956664013489307719185786909295960712468217535883172717401389769807842050721792538253415245322654886790854667073752522601135407649857175263486715109444522607897448900515061946839474585118895277115703452656954231127673768360893624848016169919569195443888553522616719547319702842672623943564149184169787439766008583023853834130660699393381746388215069105423464014688125626824471089597115610354648734483750898057924937379676936262020750361687283754356458469950584489475094967065540711004990343405966329986973228029960759724193965509768736033140781303901751197693551930565113935700277555618714493004408909546185995454655249580940666500995826147759484847389837509459127675645662942838369054644373120042016773884168439874423333621625197717806831700028126917900386615122880340383613556826861305406800584530875544236810461195199534715074556333159470153506870922008411077894361198589061232852064870724892848573206767040128677369403217236041346504023507901207512083317045716871551694834307436421601679004711052680627507009755964370765814544301421613712442035226090703947757727036535681007426582154369528849907589704725306216207892531138614734761733215408590038034380005921787548540451967571077858645964216104311909376263884370403321393747916639188375194646742929400084050768785960893937587526269015179245437823815870229308183123787419598698128878260795673833523965422408094984624644791468853234229717049887839403298083985527296131810720998805984670414269663083940125010052022179369221830257889041063187223732524120713783481776420527729280435138977131807638906233991721594254419144494437151164805033526450025585417292702686483929996099860913930084251832920935089906403671760318172138737897276539673285413411849435107267128392001856514771540811648948616986574465127798719549760810148476193904553567030801767876735148908289539332922874594533052881559021107814659078822296240867745417589654324995663757325857014620755097558732174500380540170976287712167677923039336955485027350600048313863419217997963142581981271640494203761245416918156226733582556361304577101736513123629581972201935103802535413674093736837326514227367882750912154161605158059684491463014261054702090174024270383818503739242779738828844647609869659948549539965227732885093886389101008983577080989176081432030171270777401132419775369553988943220087919389337880024635368692208248826491314836765452195367504502044034549805268024621236163818543587414674606877489655998533520781868574311438936057451433456579643380461505391834534349744392852495598216804501335672738017290446003719795218215747326)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [194651372802360575288463872,4017564951967126017,3441104198589960706,3296966987800662532,2468265085220180485,2468130931916427784,3333066177722995210,3909456565845643787,3693384924576109069,393660597948942,402469310059023,3333057393710486032,402469307437585,302267467199971058545218066,37783183744840985629203,2972668238117622292,3080825021809447445,3044796200899727894,2337513710559445538330243387928,4215751927169208857,3333066159469384219,3333035373143806492,252695900208876776013222431,252695900208876782455673378,3044734620731462180,4017666091199189542,4017666091201024552,4017630921591050793,4017648513778930218,4017666099254088236,4017666088514834990,4017666099252253232,4017630924275405361,4017630922664792626,3585298547746296371,3188933377059738164,3188924613448323637,3441152570391614007,3441152570390696505,3729418120178455099,4161763684406022717,3441134978205569599,3441134959951041089,4233768524702372418,2139414284150363155545570824772,2079920626715704056644019049030,2079920626715704008259601814087,1916636463795692325614072309806430837297736,2139411874859382312565744095818,227302258882196275537269325,279293744088092273029698127,222468621639056402794041938,253896560878381844193497685,253896560878381844193563224,295012731402221048802202203,309521022027578026697708125,143569605772624238988365413941470876257,166828499292906827820227497280958911074,261150115507762287208288867,2139339328387931393361793929832,24352170440183073264234,170160981231656687144048347234068353645,17931472532025100451799034669978227,2060181287704068120257170526837,261158970233207414619787896,1328608592659095868902732495505557891371643,2139414284445529079530338079356,227305210361248067991786111,33945288105393228632705,2535596211121753634608466645636,1333981987906884943908055821129092934161030,646567599135572892450641540223903670406274523305759369,32470161141624292921995,295010370038774063212286606,261158969818808070590878351,1393942805972002060325963785051956774326935,2535603468218824695829374128792,295010368723722972020101794,288967954964510066754933411,2367204931050850553443844575908,35273904049691459277477,295010370146974803480040103,3723985993964836054261940638377,2139382852079269301783479734957,2079954477524385385892320924336,3451284598551642012118139863436328542070687716247578766281184628855474,20771663609228546569633141534511796,297429992673586770173776567,390028974789407903136817042906656954256159121530928780394128364216,261147459050506075830670010,34684058707055683261118,265991427100947724402315967,19960030464274294592935722260124357,2178953410826303723212551115465,309521021757291681923486410,2535603467923172352289665995468,163513948826649093879038051512514007759,309521907543375366842176208,309517479982480116350472913,11419310151569971976482688010827401681598796500,89161234942557969351495042643163097972023280554709,51427314098055787765729954670023683499036823203210189167022808,646562848229324719778993205799875152308168511598449371,43390956527603070404484010062359225542452974142973830734303965,30830530399283615339979516988216031,5296681768098948387167715106480218326327402160818437378786,43390417044266585187781369985834206400122778634471250225156948,77099251887572134650174473174322915149732374991701,297428516934113639766053718,35274372424055123104600,696981374021534866810227271243581487502177,85080734133488141592428278340436251497,3723878399419406515654096606058,2297877871589615669211180847979,28558900509164714133691718383457133,1203323530166492663154808820255669158433649,3367337155829680722555200918387,28558900489821163078004112812987252,28558900489821163078004112812987253,309517479045548845933941623,3723878398829110705291095987064,401532843307442696184387073790116049043118577647980044163098432381,10304583310654611597380836070151038,3783299521305050677263940309887,83086648750906405624236197271744304001,30921347036822058446653348777704228067895352174332321175583426455087240068,215211524946524076824810374,267203747914057069894882184,2979409827417419911230545136828851138333724626966261492242100995969957,2494027109371633126388310254787131361189286729549369105862359327331265,140244263905665686298733594293140706245,463987315018025158134723799774416989576816645922247634,696981373615767788967665741560503438693359,6275211635789850729803075659044933470090696993508195244982142598614621772462808478615724649665534,1176154116504971767489799569232582329029631]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 41049129411476948276596521927526658530259168301924933295421367209781378414745561365430605502734816514151928561321409291243655095860980396158055752469442257129881155778309768117910329243376170732255796650310143511789902453275930111090959639071390088020004207971500296501412765715982836531277837576641895778509970523177134922243877000964048710957410560396524795540181954227015031607409000108086944349258917891368897568033246698631646479630903807558953125917509490811095861152199651744809488532394791909261298145165194709550237784600252393735541632476949221397412661973022988405937529386118756057904520115416829648347960769140801248370388842865377695409555177099186637139808696158867585634033708616656705388982114519273950214231518875777697859403330140786782370379962226239604973092297403856270056908520387546646766719082983172384893608181502588732486876488724931035402943806350394971863437152008519645929536828268252337417656903338670737210469822833842041558968678766705051328624743432760247416567953031135788996075460144991359220668358910079366170184267865749905214938795763607483280147461650760896442223797453723141121881357489138859031231781593215333460266371421943379104115074192234661661045754796241386325973903978737444670221555851950899867259056947684930698275699083827234876095862284094335297811447862389967713868942630719337851732310601489909196587355610338464576295019673443870096074731874548928250167217249207543185720038659316526531061310879321509985977807219084358146426746794984238057022483242861861655007129204897268946904459213811590120434336481437609176667004126662188803341501924356080350878950346105357697449526898819833470030923589391684512605211499213777319545342378334053097983294446837061654271355368031367628961766049327240673475754479970335644616291098662545781416749271019935497313738606205964407413636897273224735293071302852739015951024719477738950773049035733608520849921378407494352153650236552571530387488142774572772708061790260892989045962631750784182977419817134425368774917953169813307536132589795565107825213372445391977181165303426383460576901308094417410079471285760032127641095583848804145226254899439601005181367905498346090264398738502094229735190870277276953636624839330697483245250270531939238602614561474494857615591041901515025984045278321564433514280025747714912562343622237094442306216029317992197042482742178958180971743446474210043168983861509264854861936479584472700494043959454231844841115636192956550377031247296715170327138795860773245724380529304753774905766419207586847000936216350719686607709847240146442763570221956952293116087255371112540612338105498923689970746436975923976464512027145433305065851718426906148619097169651526085047884388878983248860675877304984367256120778070026158476014738771730726185455656858320288270612890137895608353535722529494153285018700413424929701175151757225629739714892362158285186852150225164242625293438983633551035452889656699910855448764076626997119085551562734734858914939949468512418422702743080284179692023720117455405536939423111954165825351220519648381155884153014092717308707108858802271420835426326726658944974417509657911907941183905568556961493242138228693741398638700762981705660005648387974456906814988788471712218418872758284919332699909834670272)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1328609252161371889694249463030917960193261,178940502614072778361296111,186182250858887068709836019,25714074037489038347096095800041971784490195283899364829386001,41522631664591106760278804109883242817175857981588900396866088807229183277,1793047103060032656535803767589589274578340550291490399924136626771308,1887406916395059895817138320394157981936070555770382403607999262643669,215211524946524076824614359,62868275123024976572208603,17007628640789416954919382433818995889369338402637139238713148581278537207,3763492480381300654490599151096,68698829199509748281981413359992043205261718771196,3733781910583041515824864056831]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1843203525457710786480369830585669657951487134348632570388177140080127590038282213293670563911645412230627995918966404001128160462075586735895344262903461334463471495552660562725757829572120231224783878809562200498224215135149532221418396552572458066107888035457219639588692514051989966799134545332999256004256070555124738731346635144079131619614721812128876604167464042904485987002047423892130736267484687550001259394413837185592662199823327080092525900443188821161934769620931590931363586189795631033430454068410426099964332445765632192402577274502133443869293944279515302163771062476415343634094368411081761975148846474488107269346062836917257573952555539136567503407551113520105114960892348258679763302656818736226493647262309730953826390239652293732191459350560280896839054938279432187922298901223330618700139411576572836933387817391678046920840134744942897072174211301940522368691406503938361296944308607324782165498312911454302718134775420912300297422725582357355196431019068719533449032491845756657060118319005092627582069840838011806860266981987769509217086471505542989699136607964857833739633805496663146352102240062916868567882018091950983393948462214093102630549494187691404884770665060733169871077445882059274660903686509552927467989734472947262921605867349104614042764592480623673492663146646249165065900876972922997946136087830283557742877851569381784799917166285045921308652713842802291107148321189622766038000260916064481185936556407694399612377231345255294147292216527871929891773986679028001297039378532067641992611842357902017644704241450072498671816234494819636955610314646279568368164956396620084888320095204895713888965964984605067730971250867421620668860330559553063212429181112938361894068392943101781931395987663260006041676980914785986363421471014806845925743822607903516847973136587566546843329392825224350244708437840009318919784846081727992217351592928502436121370373668579934147775278799036874218322567922420452358483776437497611323154538884505342700077069591802926463143116083886668397164110649440757558301176025388440778741846356887857983180882808181097536751291448156740754879352633346954988269762657064502245309089614378967838270923517542561836278816533291535659801324887713606109178165478532799206615930165072652466284356100230925069321639691534127433433359122388575543842760964294400685500359234266461679549086279976325958324171782450037137972891618911978037559003305877073380849604115307172161341282026540659147380841983124815998004904061101892686014302630097985248188387057401962570543259318571988616264793419103224322835458706596771589084425392847519133129320780786651175091787092161174421752531414087967299561969354933630681672542220177561027777888353132125773304728044810818928372437575003386601346106677925464637712731354396117734712478492032734917162600846400942123592533436)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [40980549473182821007151454875036834954490537386421672435340914,295000774993570393043654328,25111177995817051428247416493916832656001741231708237923243705,696978714916476474264982386881187235288878,253434219076250274159784600747156693117274531976422567137339922339,12750135731944311972978636243206870619316184891358054888385719257666450273588533090224,15254204377536866687000707178321845,3179184777706098137872320190406,68359729561618058904879481839906975567064005719831419373573621002303756699416418914006242831664732113,7910593009937388671057015499431333804971915398280132691356974686944657925668201469526905587128319]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 340617558015437515229574945287031907030946709860105986623196022446958411668631858919235658596513478055447484517967717129315509714339507976178248079448792115478766763052902323383969534257992881568764127806181165676321567464554195089248241766162164157325443605976733714648591776159027241088546211750390702027243288423210284254442661414581620306184652317191654563342866602799150481904119269766082379389721543402734078990259416888439530139128906746913885159854172270387460719607819771423022468874981051465492581195443296371931242816693857702680311379387400827455540516680056898026163971542879270825307166636607592930503015398261759839551235404084924542921698345700716625395863710257762521584888793112226511718802818194153867311236145285671872892628232135660280890811575067025842089224942340632205452972487559467062960080511925512844028732039059975208907063199699899893098955627995853584309839675912198959946072383753153483073436915757537903437445647488105921037779199524331362759302479075748984199230914411095050727054702742806679953215237189237547084415850131499110281130579229520817181092464328761315192050529983034864654398964836527660266474858370798628128446732763469637614164576636032582285210085562886239044072810750913813057231392755060904842794655044255800162541660431165023328025442749997002841662213485977558642949189261498474033600090319819254896675338334410577170601265804067727135617529268150938549008957465656982806752433032206493799673761193448321133009223407906571797816551197383884656175385838747928342538449982747162617556056846652984618748444688471668900144420928736382634136402034647894471591163894922222648943583001430403915629519430427861662040703251791845005679573444137565181079697843769282203995606389926034554069112753983711079510333151353197375349828436179416462407134091566712879111340585976873350605661717554115396247539715904768501694597895321415776900294099386868184553782110155527890091915511070081558436161109172500266159240622198553800321649675609243226468397351972999380162395641875246436261775930655447257225967413610661086421315813430848226656190423911044261257771252573525003785694351019025048675669406640289121099053178503219958166963687879155803990150994685228632350235156230879930439923664838950049806710688542584152785460072638800330549178615792923518361359264773816091721976884014307621985026224525747916554164035376582265212007647804560874031878960681728063756510788130954262637906010798564900849833354488236221760979072295066761763791710428898026933377430588827298057010245854450079391877737889056985953063988569815151243001185622863887899773291428130421024190178614517479288571795879198605041549856390436042954193762324774556783436975345236314693839613091018452929562502628288255795767509693746487162479296707140354670146828806582535184003333726835749301794611670723155125)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [93547078084425386124579238983620977641053162788910,85080896402660028639841881043818797114,3525789856442185996880531576986,3733781910583041515824864057540,2436519902286258062873483040996,297427631382437072156186881,2079918205322091903617055218123,2771054270328372904258801086166991592319453852099871660516,85080409446566175342656931329540643301,143571390723706983691033610798794299880,9857604578393968964932700748899857171341007339,46773226782778588182942700253644522363145855228396,363700301232320797436762449210940309011806025470803730886801775102,4100197660414881495008198056447]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 86391496399743115971748592391716780074549251149309730755490159431907419014358316700357545954650048004302546516972729578800729149061810104573360171168333560362446802753213032758749849990970967201608958416498146007941870750736020305499331871384760452012636920720899740490559700165412223734288384258797888289639830331015385074377802844585546729073511722825313826282281983783361813130911486520659644340971688893906398644828516335653532016376924905188890615999444056923065806243150108670191758888670021609511398388390182507226078378913925051373404719474285543632366873091362373214186207909990759398282062840923520740768846018107883475873828032690354906106139251869712817913128243792344137385967069866674117492898009331022334592180493193898787533535522516866914166340313735267999369495998937741162879137799821116141850933250646153974673343861848847982674022617603813908793867404168852357099815876933688852652532084770796846976747419946128911874202331377398138637739051906277183627237284309348054676532622971888247200275515931129490368821823045400589553382891321877744701966863177922226432063346382456626169152892847597165880107858314807163105599974977093215165394844427507714207011654269226027334963388697333677051086669201557612775289674253380182733774773506328939216355776704281501114017295047696302965360600027122629409803854163672423712582442504584920718506452943666535380938801884270258898180187770453278926097247707699530224768280978421768103958991321790268737315480427590086315663740591678045168009394193415398725486352398897373373373295531115206153320832251797838780244206558715899031343273448115161963613946493437251782810707889893220757428227047205257931859544857851197818751404518503229313097616123069729329813936782951009661326435243264161938130338874780227952188118677147390615525324334438842460046783747871722941646244364692191310228711167566882188254823955300659693072092684658636915807602191778555311440926590636604441301927795699859019259836232886498112075268084904614475531453994642367041196758122067451218513558140511411741362762565280962200851290317935707734186392231915994544020663139279362469477202434481491164539852542301175061631090556853278601649963004691966976730794840292947977734836161065859503773667294474673608055462853744401114191001899965610058786546942576817613947764467024392693277324757082314317166006284126010144103018934239771508314607312400429607723345141129323780900152712894531640281864426631908274409693579027563457095983038354078119781389479846185877444436724814481691378261686437683830610026330480593687313174098288515423919395572235668258325023394591004442219979516775511277923758998668049403219618360162711939775654165563452643685044316033396386049005425828333203532696075085986115300632074878868537625202416272472538962064525543677343116854785524909140459249026397)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [20365975771641299059039754670266888,170160980676984584779034500592588053004,3179184777706134175465432177182,2535562346734827625166914181856,2416724941175538743136236755799,24910310740284677643804671232049658869879176429318679833238425,263307447483628403036290680173173136287759607764852203814461725600,1465880602580131108274844883875,696981374021416007640461382470852866136999,1685195795448827531417561410324730756719480528193484983132494005623745,506845536587911304360067529740454167592300830678075542012798000072,199128751912544243199102530001285937864193475843681097946222713820,338263462116209943065016081108709122154040749405592541,6735543811396081613467667966744097192793627618,45719055206410781561520304432750670591414236287467606667241530488957328366,23855266386139148541925841417359945557909452888600290308691391691062926335]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 66741410916461479626992852954239481348239545896723280285182980909214752947258831662699476522524218341415793704661608531766015556633393941902192107268628589210992025792366385551983600735955234743987707816818463446017898911138952609741397922923832431177074415168396985301618805617704329711602604921084104221170994188476608589472727439669936475046810632829406977230903124888188635086457519526002220658547835844059094576191504404827346824539449023696368524770927644927040889599291586079449959059027879975511178286246294100638276426334266887116076425681730786880462295090275701508055698369192049262981607947529623717717476970407966887689692148581495859543430805088443319763635458885502194908362559878321667488710876862851923448476173498625509961828031136801476594448578608549930040453104259944004764775468160641027839591377180708358891776275595127222542056670660903505598885888590493042945609445442866800564557324359919350196646470874702028735951262843513526580797017183130521298995245970989636340673228368818281076188834269372242125768967596900278775617842700980223852969617303986213133696226982021997198502557445001639123266259988429212540675217177930944621708981965571572907726675559905425309681800371415852129908396589707426195839265117225704201334721342131574701640604335785279951314914724874246006140027408863758037798150800229613154806581352108641148070040556142316074717819644887369439465836831649877201970965023785410927518575365422705017273283037233877243661802849717771633960080457528442341688092823015569887283456667797837069168102531934218236532370603203848178352434824127082260064478782828828417793032018035989648202595190179247025974835133546335901299939353101132940042342568930080362642981637542308539709234374836763349769493342677344916580410492287737101930180196242833235531535010773689887521607318981159890332573428263195067289848190990822803823734962458415116430484179067893070569766177526112338031705113480886144037277345900425267882639754573382805191242742837402995192264782485218458319398084125857878254664473113024289911412340934539709161767526656686905331951133634225875442663472445392071579109801933915519297115834220801006005109267633186850612285150488262753417447995637992671724403907502544588318698370302820286212622380768816229432562141502529065626286513051916867928617670419825134847127922876650072251075344018416103193666440424567409976310087165701306898395410607818769984184223513609342220796561548887714431545451850279281860047639762977219240240804192095561237313342344347024250316254876476705433118650332542844112842778896805262039060672185256838951621097597459489276297696297440263006481538224210101155971826169915085171964796482678690179227629486367275621287138255149106107310003699568313398070203443933065034116839615362820017776774766791960356580377320477305304064645058038923519812215809969062457192724293320483119177596)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [25312216926781021462500446212133262821217667422425685560810557,25914941313977884287632619593952239053574147989554039355759743,3783299521305122719464814533760,2771054270328372904258800761638530785030025685390886067339,696981373615767788967665741560503438695564,233955243335930953367348563517127810192,1725642297467782760967587563709559396668194568953345733921532281248919,85080733846266708632088552369308720290,227305210901653616742784168,421298182894696425475399643041272813700523194217262648204129098922,421299389471537190296215869258600910026392248803231513160800689323,34536322565486463114415,28558900526089675536221329599487158,3387157494051966757516339895479,265987294922151439010520249,25475964284228668315058910382185661,4129915477421837873158001614016,866419994680513,10142403245063541571758180453604547,9813504042794500927569129015747376431374982348,28558900489821162807697973338234061,17526081796417994928203347501472976,253901430926938898808397010,23964885522705764887641850312381596110757113118181504540639070861820255447,208698694233674632574857093867522317528,1257898213499503969488221265114,2060145019929353439854069308636,359219934316970558836803138209192180379654926189026525,28558900489821163078034899139026145,1822441188097977417226865106146,940938405446855746217008323811,19797771170528532677318195191373029,15254194472805265256936676498267366,2139382853850444941256790138091,696981374021416008845697781199944704384239,19797771156017880778713777266515184,1053669613641259913170790741251963410240296709643853044,85080409327713050205361769213288439029,295005647204031174551428342,309521021180690184077532408,5174360963117194696409209141979780315047681275,83085918346450797260202215567088704767,2139382853850444818098602663170,3763491271455481050865130691843,3763488851832612105955277462789,3549230175824272646,696982703006072400959157512361247574580488,170159033932141247012686231631111544079,85080409535697858466352200908467625235,19481311094466365250837,1198462580962195445604309556505,170161468306633891232992272972762733850,309521021829408666232446235,170158709324407545182366215014141844766,20771534851374907582130056791612705,130944211620777494044849686628416281891,114900826844480251318997275102969779333603625817680264395421561388895207578937,17525824338742845138919611322621243,25475964284228668315065503156460860,2139382853850480939254598360381,646566867894072487116106896407099430598627783013391679,3496039392091609289092491402562,302264220284781501362625859,34536322565478410050884,284130480582260752565329224,11419342833299028947884925535744638070156746057,9679204061322215352506456779446945222878879066,454574999820965605759802715,213351479155282400882130539420792577379,309521022117447692461956453,1709696924710913595497599189044768573185384,85080896155065975563353873184518593897,3783299521305050712448312401258,696978713618273499355357021874203723980139,696982703006042657753380574843540115316080,1293136659683678087144961562232299833111827869521173882,730375949026714308992658120529732577150866873262300544,233961733647573330970902385238375161221,28041825482103433354632,3496097423040248511840325229963,2535603468216824822681478061453,3733781910583005487027845094800,3763491271455481086040912354705,309521021829217316310244754,2139341745502133229442694798741,85080409565402373894641550811883789719,35049202243182610560976807781359002,362213089670055453337377838006939334860819686553443749,25312045251360751984194839138781275542304107015577813989612979,27586226269960476249261733025832374,84416119808756542218413859168041196983,3387157494051966750932156603833,43590965504806766368484657939162000145994166069857082491166152,12479719030289945448927350527050205283113652007603235079235017670671097317,185962304924212781039658784116336827140138582650850670695504305642,3451274720703361169879170510484453269396821533011155066773868775497202,231598204494923246888157052238001518043879991505754053849041744828076850306559]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 28975472214896316487637629887054606700329002299943685079740667789142591397531413452144956639135813714606399089589726910867313674427248380134247889469545485844153769003179753394077732621019572677472593340735667511068991575609993606209386901928527826319805081899947663213915404582877359813132355192849749882200776515774216442994624713507725037951963336062161537595252529315298813953054369242344768596982025636638135016286389625674957755939179205124888929499031798137263915675473027769950212319279060698424965389935902999653242842370796988011822754523000569954888678426106343365904568115323849356590933415920997513238678545233183655323348418788212446118056424691888673761023418651496433481802824623434030237424636812365107152626520595093200952364544752864423397663182583941074536145440362288700813888371212199853361848457316287620301702397081890414101328470174620262265658687309397280101925881090836380214232224190595024443379908317315499816841697392900996057140292188968905377603932503763317187925822747150123720787277827004716921917095980397592972495843172739570665260008377397122554852203406587801650642541290358238777097612545179388995631947906822258642188693125625166001229498295878740555247612072321505525073504428292019063593471610899890023104123115116318156753476795920287137028626214412769558591984410261711466774562978772022071873891190189861872299857248293084114018561792154446564295343115362819316781822565056277894591149486205140845409628627779207508521780221754767300333848089672593100072081370567431355253086687939575267032518111811401205706376284247296092670593503002844187010084543033342686004701774898361444435405234033404696060862772843179523865915938080054929809744482990763695279713156692308226847166505981858504101017496135803219234815048360177733141146644662751970362992228167308217392695628249547920372449772101236545147864275264440185222635931436428915555236408673776548230908833967023522924138228747026470912561618259847223679380564315437060909269936521087998578574392598020324784390308082820569758562667541244324261711917183952067948815354896244935995364316804937183561868406993202936525959846115838160340464775751314779244967894035899568524213236344634931226878595030827226715692070273534669284816590533220148611924900469436478366588111193958651111679301475472652294025918129641813503830504114936369870171405253080067155530434421450876179440418451330768782952231648824256515771850586648133494208089201123299889790092880764201472996708665239202126675596006839327807316383087790832050052491694849433819116155936115291777405311295566658661639481516878481734339329943848263754534148493687450308403913517697625070884543969288911653328777912668898475264534990739984267296153240544574169193464603595047019774181621270261738831145726650430119171902539939962535428556124758445863062343958066126412959826078053820400041886708037018087792968629842504845433555764236171807682761720086246021845116227184003116081721413834065313493663273985314874486121273788452779919577859663595161604421737128915216570264168381346307455761026673823121471432256892200836430492143773434321932247676425145527825247616200024416054288960804196418694259435450059149076582407731173167057839140919565978267399624794)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [11419342834629717435670828586998769538481217095,4305953665045814859,3163444982058277673861671566462394706114435387073877139020,2972677039846907469,434435903609401878343431780877575031413284795235218014563283033678,31879288692395890237008,37783165745836175875665,80391956981480696559043253092403170225087346138706,28927161102461859159635,27156814112127991045716,34241048387993196060245,80388701072681711088064588877535363564307472997974,36012007788691680157271,37783183533699854130776,295006827147074182463675993,295010368921936332549578331,261158970233192013135502940,3723874771755891354516119674461,454574852319145377717313118,265981981647278481251655268,411049685295701477432811109,261150114426746624975330918,253904972629681872006569575,261158970269229623964294760,413471373767621662277951081,309521315283707463119887978,222465965307826231103479403,3723985993964926137249604329068,3723985993964836027870440349293,3525804364289945213765622586990,28558900489820425064035816133418607,3723985993964836091648558128752,3387146615047755792576671964785,2535603467923406563660082732658,2436527156283483226676721901171,3763488853161210035821708500596,3723985993964836065257055870581,4278467070700948196155867684470,3367459261469784698387616652919,2139414281789306021509197717112,236618567105802037540882517865114787449,28559781940611000341638938524409466,17930848520775196220440383373336187,23123214749892437849155330336513660,28558890586300848794992708804435581,17525824365341722594201208133279361,19960198763676741543545741379395202,20771386279225018552927245278469765,20771604146999492466574563649805958,26043852017422370636793523790077575,5665020908972615375894433034490618513646575240,80427462394501091991190860925938228873,249922448552422044208484159472370605706,3723869934872273547238477422219,11419310151569972006240404144317350303599648396,128621779008942860494481291656733814726587713347213,338263462116209947717557475083036010086855633216822926,25312045251360752920842472360232246100998469825838002785902223,3763488851832684163550658059920,34536322565486464949906,114094038675,111947931284,873017064447637,881813157469847,32765308862096431931033,610644983990280449661219447351039780817104313422274203,193450859274640665521839775,5296933198995163491502133193603257261226569276520370101923,303472260372298475667938981,222464193483615634893594279,30831134517649564064307393183243946,5419278418212866073365158390427649824401219374928139542187,1267796893830773849479407361709,1198462580962231474401328520879,186766919199930102154062224684907028144,615302306143272242577532168291425498750641,680645160574104676238666171266141550730930,249919852403992775761147759165726056115,680641836936118580722468741052016205258420,10385792160306032874743317551570614,61151384498883296907039192653349936824,357104622165920698370215994932537900851731230160217685907326197434,588077058090127572922502725360445660225211,1203382021391119100291639982768276772773569,84413848218498642003787157114675289906,295005056259649692946292532,27666464563740175296339029747851061,128623027654649400329207783175858785424408533032764,2060145022143088970226807103316,28558900509164714133658722028543835,1339513579948089040129841248959328083926881,297428516934245581159391114,2771054270328372904258800761638531993955863316617593511842,295010369642650810051092390,162183341349698050092445177477407367081,295005647204031172940554156,1344958095141238919487567035523473047609264,1214212566070311123049417687951147717910465,4288379048182891887777912217538,1181545457953217475364611000989447955177413,948683696300758378889335446374600815220433442978740464314344366468633793076289482,696981374021366463438832514841483410202574,294999743326995349807456208,10142403245058523408777011075538899,84416120086069619604328332739973504982,33832327020620519832999479015530457,421298181325388062533733079519498203329531428431112133052069208026,5709682305019911670406052591537007417095118815,2535528496811536139776366895079,11419005193429330775497247862592113586264268795,295009041476857592047624190,680645826161777071915654236063123985424383]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2093469942999258634049978466603427131801595925300996515202796228915816278394994265086679817677879192811673517829555229976906804107792673505493948037328742603462702119086523623977731326121303310518279880104219344460691598534390072521213100666560028281436830488767657121745276517424218962677153838629686141536554352361892260368876137337050315006156101129412212057560871892193812099660293868788728143940728087623555411665424595020744508006855522977910262198930013192558057487470630111530269011781417266570904163599346045635447756465198775896381905155463509548823866585581801287263354516256915399766578960283939239485174287933304550732326107018480910556380047007517109829615092967814593207878767924764658334528387712212055189416748006788909197969868851153933007313726442513926013326138687250372972442980469089379367174530743201963502346793950042169779028454528820565099780926734826606574329812417314825613769055621854585963787984374865498248988447014356710510851433482802806432319156565814939686251280575206248248042820906767060234001308123188267405745054286831031007546094157184402006954094157055744214305913259196610813896131913951959425694212631327222751234837063382578838661645823458013197231203869575509048214055953693944497010123465609473479363258171025610230919973481760264951413112215111664537820334245921288430785284458647347914258883242309735228044364653711772521066478470560733124944118455102136211123971910733051352954674048831856644940847517910818722795625803884923994016611339212222484019033528152803417221900983047257729181115116876910361659688539869382612169496183475013799634300340572981548664109176607162841711946045778118478305372398995212357984598675367075454900832641534958537219052116682727833504089489062185586947730244848086134906534307167461828178566675134584588996719415670067447780456733758142515427795219339009613843417538336205688937507343556650956847813440447469765479332129455368524155647608160011946493362169578167506920169308967907755639122986328006995748954882492269322799938372453814047068280995186799241393451732547301147624478531033961414869956348075987210934397201427722593108241748479998236564047325069799398430037463167177323557507679092756759124876571095908666688276173336628058085114951537701167367388360303008023802485398112756274647069092615820628186496182053114470152649610971440142985991691686746449790349721530850784582987926645407194838698386487513800963667150025209726694448024137533798246420173151933119846774808848135144761995979781427447915346352444309454940508131261226769063959410798908037489924690000710150335921899346827366388881604352416487799612996455850061791517041146876247519079097154513219160357971019960584832772401722955713456777143432536275212856718722279246962591705501534021035567728472884809326818293566322093927802765743147055650280139691031327613233862510639291918139851885288849695996769207514303623403157235065604758329600734630920828126282656310869155066533513729586170925884749767529752666767833437378358252592146399325267375090067406988331815969743923640412925560044346238439114595637513793774889960773021253508996243621266380976764844790972849934494116871571682390440980015221290389139857852411255607624264480673379635532740889620076536122879525508)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1624356272192570948028753010712,1339496299578436233903888876517266375565487,696975387951878086046796524675807601910038,696982703330491886769607320324698272686360,525619979149632,1181540805411853203137366059858648229765443,34536322565475725697471,22700476639401078758960952552271856291362079642173013850743274,10304702164987346168193954175967723,3763491271455138766296455209454,696973397030898053499291073124651592475122,28640030157249989430477396732699126,1685195795448827528416732192215039026559039177645978576469652849189369,23123214749892438353622262155469310,696982703574168036743981461126198185714175]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 16098560675941881050105615326876505622628642156036661179703249450366709740599138214435281357690262342266860590118484328092527318233072502796328611088227987953213942571014181348128892373709112778602012213270426123089576204463134088049206713230921119558667878834169342848448484104888096701171559713325829366151730703840686662141485976550053926418725855271008778650234671489209624739201318727244543878100723578687656306126949550971031308134741149926768538236684801298225136079223658142312676208400599355921548647984514377587552095369919200856488849014447743416040719140345657406013118899174020340580668348292996120475937090080160023177509794343458110922442860042035523272206643473122707042693368099651306361552209026501033663432747544454040326244246775851102522392252056877025060537874264192292382489477323688012656599912753358858244644916512945980032215782019165821580915535836418507855419278198340794303936865299894444543287819619356914498467277887938664873413730211033164053867315068496432704177441318441467236846410398488467887052595273302070451776632885672962713824243285210662532683090254908721271894843846261059033674014370526031224419104094943389240958169966438947436325430722880653710771355912618590713248115997694059512194112270173452096907984524479926122419064180930397229071147564361090892507405439023130520957237025640255838134000421799447896132666961364241276529439895895188757705387063631152394598418454993025192693487131519328918296209329133781444920384276825323173305524404903682851886908231393421274719941411871829681811764573960904143667646885482156762715286903729494780330467071542361027950653337146733117444317834543499794099723888537591213177521238569252177727534633705078019653543407392070752451260226197136301313299821636000604599221308506024602507399653878053730353687425954616961651026617991628117606701828173961240680954663431885077441278738467237106036490567699790228235052422074641267275848476930264152478223299930852425292672237814808081299414241309845936996190510644987351939280045958495009170721377614332027378514097491398153986687809614852536456782846314772854218468521788429305728466124630960078156743337536495173382537214436745019416042148023528734074824627427814359322337046845398960673986700196506010927779431959766255727142233019868676528340200255487509815463854457664276276890634110849935891475571671242675559901495338215272930022219162704330716465918690340688737214889577246711823555689688578453191487840506980174704816753285713262827234249980218212865080177496007272324026970535846310013389911127346766716996160469169559486924006706178218857611975491322821835152891696149692667530374219836326261840026429033411177791389448699723301416779218038532759542811993946055257920698348778785392440070774812118696208697867398986346735704461213005235923544254311510321126520097163717514576548957886804833007344161674138039473862504882496375091708406752775817413292)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [295010369642523277441131028,2771054270328372904258800761638525949326765243471719982059,1916614522122050365728239021614737618953196,25312045251360752831639491566109753534855596735244556761981933,766316466541099088505119747005441721819919221948965872,28558900518836120690606541751968753,10142403245063246333712832389964786,2198811229291168968606778942451,295005056475738919154770933,10304702164988674459927425531798519,36012007784290412422137,24295778403438452069759549640893558691391079933811066186445976140236874751]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 58643003872326935092436467847316549930335961105783102349621616783291207127066665826942559109298392289547422149629026850107583277697084134137818220102250081890528834847313824717147487612166793769283179750853509046263101286715250896438886542104512884016880911503621319891072365573997773834482054397104081617465854982527114771852231559583811745057925213391849171984255050108807788440456587625830734494440715423064027434490812580503055724087007688602316276119415252674162858032344832230106520880507374930638069397813335503027650299642087904092473193795799206784985856483952115668766560173686100844864280704352193294547730110803834423204175419531554055471650841060929374755038476338180184570792517122269334220117535635438585754065408467181593982208044878611401445801467010498621262282113326621480040493867470654999589256385960386652620699515077775623094819049148223735670832094258631226827560093767217488107089444646746185718966658217255072806561738495868761742159211771390534204167709870716784537505865544105778496949174572998960570376887763985433851667328808064814329650136945867958428565121549377827241479542485284086733833124672072462853876559328623077013861585730450605164506302829652714346173406544537378349607324261459257805285765223799266866100976475176802596349410945848042456842961195525522969987686187344962161744781665124325122821678246428706979551756826292449609688227270323299344664355334566480575018251356589075447014310711981894438124054732142363020646808695078085748917335696060671820402701532292599851484810992618749877354365551348621041137611476892656393333343802972873276624924140356188925550757219532467056579031240830727691143891223447519089014228166212037091626007833298715443538961994039116019723752235704556417931198715445091476925287284360973136673515042345769342321078335704638956357909192524267501806213980505331019551979566957965544501751382792362527036642763163927961519761561215731459996093345153860353477967301949845581537516393840123999206203057174551172349400708381204481150969781036606147746637940751422719810872159208804559933066475895248901672147429333898233002138539827913484427865248328481431463879046904794577067224204230976495978010213799973443183713175690167583267591975029046035920353714887617448960373475904682484036334822515350364539977150670128653041692966881895506353721004408336829666616199858740072891908342422050989048411379621629372559544660800436297857317139601219187913008373956344394929032366880732226844864394809291719518867638882610721798759591072693062001591646321348785584781062029325218398581343443096861841194588486216445762016143102306834415762596047314261254411336532796609431262880059882152743691992252991910214271516860619105421887837572381584964655517152351712949311645413833038950717277442366723458212622321118872566176042914726286085345764430551626965609200401861513)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [680645160006068428930598648413901045031961,101557443125555262396720154,2297877871588480788506247717916,261158969836807070031832095,3179184777706134166669339157556,19797771156017879625717491373466696,1808404685000782326967822273122456599803136611578787216790184779124604910065574992,2416724952244666249195367851089,253896265442083553451730075,302797146256075606255071398710674806354684630038519772165846754590,27156273680172707112231,1267796895159029499184875365675,23964494578792505007953694951177907717469497206666602683105036089076114735,5709682307679584487682053929564520142815028540,302797146256075610639576310703383560965739128187368831133644383559,302797949921293089056663946488044572535334841058909168937654969676,696959437215928667054697933114255400658253,302797146256075607351197626708851995007448254575732036907796161882,22728766788543378646395,1822429098544362923278727669163,696962762476675882247957647502127163008429,2925457010532100493320683941747655928328798347984978131903279679301110,19797771156013747356886596829603325,410110884034715619908632717259718502443816539027432959]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 127587337136057501620666472611470573316262018181547298188150579667270748640566363157021775977305738296012236179979475916551002899772783620977220301827868344228472031328753044247339826665067276122815415413559222986553360763881417416560091715397087523207758126549981155309056098077652463231206334060213309854491035133419543253340092183892862138590723647741098253857087259244962948741314804154120875336026656333048211286600108839168578497661755299082785131336949971912647614007063488557233798306260002718935523919141858941039076151953789309563036265008254144966797360585873158036641143431920275194647139423096042951468554121726262432359532430509251035602001623231257118497891973150482662745506222007551403771625537479144215937860345563280455546435175451660505549177530401011578823846631884857424252239244869456949613734357120266105313302999206610934774390093297767896924047725677060143931410887598739346609654172352595647711291400470828640491815444507655040102258511362367998930838797359534836740681630242441298060604156196374097481180277674165415056166336483227116755135886703207553185825924494538756380446636274514964066745365860790708378539157573812298844989496513047604491089748766714781950669092506566296509368131371655461129152923473152938387351273181317230307411886587393872594430841173249460685221176115925244321538532970541267981341552983320779189050713319345144953243617224894536652934418008851566201974350100485181372051983143098943180469243460161769517533063134141156922174334288092177409011764023829750715064547539721581164090813476821619337112479318376925278509270761864152106703744022142707863361449332375933557880218287291724965023222714467297446505515356818248364462256869877425429479242820181827919225670263710392036454958511408335954517169852101345195342335756567757132233987863789001871785030492582878340328518158249155998008538188190768034655012660474750855887284601863673352487456852934387921222729175932773913074046209310393899842289315566238979482910607599024644483556803168518925335919886040485859034375932304415963672145378826528009671187095535119458463305704397404476126776959157272294220596128271888208907713931162503476513572237457954094278452240120459101948189248307093133791870427549030972530892155009377644519800800643035443908272521759516633214695717245817847118225375941541726208063470923578098031375458807655119309181263551931622498469757472690284146550192415485819234862162799522194316504510417651700123933219761285221846542805950409587144129779739629689651362742389248873170807700267853352110484452762739605728395246960883963509104990811790522653020813406365129460459430170859519856323786437666153289016603218741116852320556888399080284151360232543268405864538343909383255619840352627610769246234422724623558099663053863249283958449696962698481312401418235018773014216780919993737552067678267984096022704393617739109973128414288762947881849142035115771206448438653129080171293563727303183465752330323424)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [178940502578043981342205515,3289299455697326871476188477589651117022305087669791644091276637660750,294996200885657632695412303,17039175239502735727575826860631642,3289299455697326871471073221858992956808592190755284653522480873760363,2967249630577094273739799248952847032360552617943459325846,23854592356203865130531726814644484844994507508755376010960977761111795610,1685182629001839265801165225846788865017419389457676016293676021344183,91354424166015459782622700260050547480682336020412,1671702655668263936921442521452186828370506366194417758745226740393937,14136299921429014327272941443549072209573512135851736049108984415012677611,1671702655668263880050394594179332773978645194277600812545637928560632,3451274721306061252679410488096624718029521420155756861636978114455551]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2074634084938394880857183220936110348135502869059422426285125791699052739834118063112673425279320581370593265856413685732737510994213998391314895121372217126221534411748116229629605027270770836021556951291024657883870297548537119954608764941135759895697630954023068102410636182109494679635508406202407428433648891650973548464949849650014027433240555078305241554822404716594004412561643538648024461153018525791394331953324860221971510050310972402340045601860113418300206125057416056559835714424838658347670159864200300387200400930382271868491511710727255255461176614504641695898664907731081167421238705690348164150570493375918122323311026822205060583121038175960742730770120176188339397492246897851154886842454119536967863237481922320208245562779769706495127718460228456133185270772154336820021505665746640723325058440882192567381686010350599920836978686003440296847193681553119922119538124203269691505600077230231500668377012762769935249587937213734139594999585626806516606458115368416334033450616153194750308443246157239256638834912322528295128081778149566975642418098608485238519613128366294072537222678444013170004301292223368950136797685250565229945191913433073313115143511579018786451466992027363815692829423323678500473897834543715664919312751545660756437927190943523761196141552846421423148360553601126336544606508524424816401230152232105640984818567042001493283513759946012906678828415497922390316526174656423505580997715949023099003221488075127612000907091671664693355074866070929590547527846131090522557664395403499787335536500794070941619157790665531448440969504431427157899102837286789956637520620288945181538338667262525701157091361831469846303013376233732532764698944791458494838970041124402175632380869294310483436639938201288093475917621383885932110320437272381729685514509671396069657413000091307114108207934880481801449982104291326731082975387983693584562520265479457692265927306059860430090801892709295551585687062018825548119098266829593926382344293056786561519048723955523804170378674166817472548346166660142660968897893116776928830991732117546377482477362118770169065370169290899340849136090901689212014297113147767988721318232664146894768617264371193872317085966461413282233992384926767505515877920041955432338883113007972362697623852795102425349931938543310205358863272294708590876043843176349667017080087908462492845430956487505853765094996962894225894550361322908662348704670764578859833117529779063492784676439179197547056654797953780976383046995063218856599876919695339496572756986061184914554019313029143339181774004213400325541227956300366194743537362922244061068340828674946953096171226379297279033505643942778266218045597692896065426694144089015859155946166926709173147077677290211246967410223282995289087331205816814814704585480671694893293362203518446763174525787183023208849867311325249000030982197856475484157119134372871313659926272)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [631625224633337783838457141342286721214511,5122595579336862940969239954602747606389814390020129354947677313722421,2771054281655144408936184407964552580590509171535866390992,1897358339054561827969065743342736276328975752855621836022710326847445279193852408,1862108198521176583893008750967442125253119]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 8379679983063330905871273434859520488250506770617892989279147135168481493329507993111648761298501231421892758712546015227027799777585346767270332699755051055253887032381983463514915011937382440356348445585095125551609066561276815984820445462830949825269741212634659160471732307114872987677073236936797868113794781071253104220658943858805308403025608709292692013321792031544969869829920616212518260254193305077821038064621835280672263613786682840067691692956376095719958162077464310345950464854755362872903529332619197920668526111212087992307023257833822126609266248471764137838014406364158674079200067593196744864162980261137730455942941788158496980819770549593392860728480730324545835036668378543746039231228885462257291322300922516399348258371001210117332686388858171921098118614927117883568192281580868320452007585627974649576545072381380839658379292695608262151610717540468447972770011704091115802164390054645102207742374529643404078652440672551784626513415681413099638654265297339575841769228346795521332111968002083727841092299450352235270988562913620592267143401960106698842202905663560920333353290570670459297524483925244986703979996801582536432853890429224315733516479154611522492786020778941976769092721633487802867561478011018674493821113379516064613925896497479780323362845255748550049455097081664960640228244690571116185892110357922249180930519558096193584731046506984706128419555468847495779400278418690033228906402591267341398211100439321801877204383370844538224311407756562505047889511051456779941282885787936704420363021840221716604881418780739602966021985404927460400826141306480216621692915389037393101125660315205261366669839946249119977428665756720777841243606996481803810839272932850632719653151506951391755131854175950625414930860469569598007935562789701727331178900517318911601032390600388073610877982148968901483517704225628056492513323654878808495477407603549384156767575525633782668025614662331825943248313920518811694035297575739332201398100317439288866871861650423088105035488028106365759742932266485400606622987811058693324956423626165710504850997433702420996647399892757032392323459746475953225226090236365735271797138553653279431384994195817603504612350339186964529789890528316274754790873859419824218199517814036148534483606248183913562856951648155737903230409732221782390951170791630561709484076125761539659008198081884691308825103869007026734871058817627559071596215248255416856959035675674917559806144507677809991495192483431737027993004326395405621268135036642486324771269325908453911798274379217564734000363894159732219960616324795197740088234964617892317355446956123428757874098199477601016675658018690373390720044069473605284157033315239099283046656876126622787626966627433967855924722969448018474614829152093742145213432404715599469135533754374411512223595454614030056)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [13738620298053406123488049383899975463304063589,22700476648380544818722020081715295903570922532962257997294459,28272033537509831835784166503309853450078216715903094668878985809222855560,338263462116220844728666919823362075497135811481660315,1712142575668891822892080957124102427680001388741780573940900262669272,25312045251357099077589722445784417024052951959600468362619875,1823251404814763101911314677862823960004512293017838680802164228683730463557774335]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1798309294419557076665761521623101276155194709348474677793999042590784031227242618763661942943640795307656926465354220124753769462531781876055255028674820820228837149244398514545256612753175817211518354578760446597422312713729114350984751799232878069369004226939128090900234398324047429693531238146423818999708883601855717919559654821261180009532010938622778347310377645227008572043269523860438787990579206521717759193071200834339665596517660352505944681644029150408833232252493284674561022625173826092445783062427698014953981979084037844122161710497522944323439582044618906885968658769874779399434915877877241226950321775087227220967040224315502588693665999611425932542945896581550872030135804964298989485143223576432196607475091326579537723564304327515741833651033195473560181607324242009424917469195563063911314648245165756329858276472799808361739704200057842582185478201944329279579051522019485133112657861885755713257987491842550966100866227332791983436874606574320410453096170390079549099447924173795286819197505756288158609488199351826281320870408420632035257989122152947981025078659508462895181429978230355449007653490912733270779883073977567109524027998612580277372920020842034544863811065185299378091263078259911386347497298569070211514002912717062297481285521210415328764634416349594597426935493526161661308223106897622889602767082907651971145102400585820545626538357214213777787336047909542279042461705309219743707292412632606352575532175520876935676688982866567056555825667990196719859426670438021060258399373463227777229228591908976765469419382819833467846454014890745110069253153607261995627487410269961818604297761927753964213524649464798316396866208833433579433270038528582274308667092454305537777448670569793499883258097218441550047712279046310822693528072492877475425301851475759880782727557345942239175166522339984506218361172952466434406621153382608139204279596322979518171206570859572107334789301509342849268183290835521787183323736380239331464900751312281523231066954027806224384378657940476451092951461928598075276693440701475325752965129430266773031226452506556697360869937249902218596248819298279794530316223864031815206165267199966308179282313579261032293073758547141198526690003126848889106148069040997950194239444753289970381562611378361616339747547972607853598089693964547538186147167622540587948724500411903052436334381974001245630902458923035030038445873812573756913857444976725702507852550178041970318555593490632673847995462650755538935949877308906317613290103577011396106507392258635217579050730571536733452895560369061438805021898628792243118940016649157822936420485727043553284952667928719787434671609569522408610409435342796959264207663553688303246833311880118478484804422523266580055646219732501593016678391226860770667187580765683844626288082565989575944087970847626075181216)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [9857626359123907896564194150754422115586305077,2535598631334360073257547164887,2771054277270639496943475653353498081261032460854615239981,680639843094124903348364165354460185390386,25111177995828743575161426602968181138197010730130874447588662,121360226481302974444695151862666795419915416929762981299370036686218805154220454244150679,5709606065818417434142855213630995456699461071,2416724943979443842336330509787,696954784917943419850766515666373256736233,1808325071313849558724720614340468071460650486192809142012492378163797973591813631]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2269405670235598874231737554554253441845761441700022133966560166496090939308452654366349760579680060399130829225853805439547332809607938550485949142989023239446190723393162885270754744792670031157537276459739416360460633096701651316937160135084477823453903492105497002938117525320224749743206180652403895045995094547559301255952675920829007155528886386246477571494529795904801979765950095156929729454864228297778864702830974463786252041859332768311460191815930013901309025127316797150990900531710259157609104942359491366290051044054233329060495433102927427905869629992648040379883601715150279378647473388346282002666976353899083601473068581848094006176269523517165410068750532530596943337819384642869084721435275450410523548685714528316425296738094655801773739371305797501186943574110836980163888198491900978586913017215616138892293975921699611420260939832248442433128545766254046109157072273334427814985299783636471023047812169677241074792321646227007225410727023730238769888254226965339388054365647799693109460437178218051979842290196353733413512860505379220881507835932727220746663160089683470302893511639906288274385141517417762687678927056975117844013884574874647937084074383430237319664791819351426766663362040482834748013615107719703672275188838922055206534937309698003837508026998269291572546244599373799987164742604830571186333044673954971645434072805850603522680990566749749920842928682437326811542774233946648059530169147804920620234815107557156693347358944383715719798740138019431859254251089125440792952255618766351823174716664044769015603838592673981273685549878343038077868230956828725756846012549079008709138635686290714284678152674660198353655206542777662983214233234279306655596008379082526787227627937858380918333934071767740618988167744054304954061432937185000435647874354524795036980767494715848441051490109739587811803179845888941207686409648149933637382054038384456589715227949735002398997166475927317441080415453766461473286600249806595443891455823460406466514718788233818588040524240983047293258426672460426467166188914170581021132080213951502420020405685136511516613203502265822303051153908904939209330330439261644715125881150436563100335664368785049488973607249815506821466105810955004405480860650229946934358448420880637175807521721304408180940325830927949478703304642447784054287385576372296472108121825885075217861385961872459450380336749301388700016186293082334792440072583482976337766726824378444765156418526351685669033483981875013294408441729361696952865308173033360565346040146851090861551377346253570864228467588758417281452699610891091446507856164223317190641134006827078262791416678704617553255042504057505564994264920203925837283134803533440383401594868522371898145861792948145481086994769278201835214875907373116302208246776300210520179385207625472978536317381398494469436807783634250840582969872698708)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [209004190031384701384559594413607831618909453244265436306754399802,249912469606897050685832703600873991777,2178967915869959563756218248869,2771054270328372904258800761638516277625042406860460027588,1725642297467782775933364329978005279073927255968083855198281521327813,3921930668718287733072125718214,1881862310573575060661037985483,128620351630573748646313157450943194881917008506572,24307708973696325434115783750961192467270476667200166164852448,3065329345192511160674733458690466818931524270049756344131,696962762638974782829834663941942230937412,253431808669183885674371287805347733887709321200639023291251978083,2076124896556220775511896348820386531668928595828759664517531532947429,14136475198933777076521156841384272706227461929183566081717176214533599212,181356583113603409152339949,3138898115006556591720249019100395347996928741839126065137,51428148107909363363587975603564004956580659978225400903659514,5709606073129982836128491982981179417375993855]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 4484216391577112320107768032205671822304285689365904641740522865041193037042754688187582444698204818978567907990587580978843102478723903288772920986424864368580110947115056396641449298314381096051914180788598529087655719813216791617624287972263791187053363351331710670883130767519364995266367980129648973609743518358731597549809582712841871782319470175753853944005017197369481839618165460289422071163330943487528407339604377623204263894054638680644549919935112593691804135797064682404451510978893774950323384620910403605734672431884212203587216699116017724528057335773084638695185275776014788507634608273708959779896415345484073993561517387631339284513408681761504452816340970692612699779423009994429493428632410172988123937229344920107361119581400207899027790700387831343546045285887872630480187260562841497757400443473215427813698553189660649930318095511576500345986904724172573361743339492528084222377156391510742686679752137888425208079559520210272111863898932006468809724782573122483882464993174884084106527528028135191552222957523179897327973964587395460678210939495330575509211365401470073321032543860161696058878554238464506189321537891485622375537957262639664498879588530037214201879827662344956299701713950345349023095665355395789317119653177311310763457047494820302898064673746203841743841156543634414828039414574798464118771667324889905562994608704695247607683462543888489880851864173596298409652143376622080005880015027605383366486323878620274881724578570709800798501649867626691017431802438898243043493378533197615082968693644931458610181269996634301593766990750768948873682592825298708838405038972018332594523117171653005081917352800818136606580270624043213657510886372994842060375525973928054629266836754486474745542030895112025850739624331792456214799354066034535742679000860824918563671115655567799905883862918398744635775731249882892333231415344655993459116706347038049976707521311491992500609078851090464181192995327492159404858332612060331608512821856401231327506960897290992791620559557241451928950289674064814768226294020780665496940864419783496248642309316949411936987440864861084290741954412196836590546294181311157237864285980065061921675593044570151512681226383158768434910638218493273208533207832944485980916785694019890373852595696307317220058332157177874010746159450347468440414129267992933097817023753060976442254709753378472137295785333350664091228644631850687736299868274428849095145023339938921060901419764959628738345491110326425782049815501046794886867274030724016900422528535953986647660298664636659027130158156983041034016689430989530140262160721750849338355916877331391321464042617176142160101913893952062755875483856209182546369160827161655616236279147310812436403776390877527850085126814532485828487301281341536800894208797596710243025181408321197223003906043397104571745699423099281189771385825148642185586542276)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [3783298307951453974819004870832,338263460733443958039404389848451694046025682551992716,85080409278191818905044700130189013398,1685194149944270210210787657092230320581395704444994798324929131868578,696982703573880802013427365412065288122797,210649694515110198485657123466686537309716306021084766650126201284,5709518951538156753835542721259937385081795014,222464194294377922935288275,210647283813789700377226881272862990620266144723674904252381557205,1725622549002295440424536227930637178722995748840181240976942576333275,2157006382062230016109977941871310832715054643532890012140693424075259,1023688338586013684679953650591449182269951]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 64014678209883643109241764937156984084325002231201102499068160542550821335520488960434490773932574763400341979112362522151419505817925049850090397926968329272252098912520180035176086548483274585894390496960944695080856544795742278900789589712803766592312961428122411105468409747311980903071028687031422479402876057466137942051757184786660080022579006833740629524305351785091808833383356694968176401901329374070372661484275295155936896335779524875513980602228779029001890294762963217831975002241672522916017550353841281199403611090157971470665101409840355091238637801513277089290019305129013125555350309197440103927969666788509510530175842564492314709967645737549690493605416130974097288643157118712558964278580932442925370119404093567785729777062712994969197893483497439136218247331644817894782463350920314946536543378401243368538239364976265786949021722307924919030861981997415101251538061279236185905823433848545740181442176435736486186470295118375041778543577148955190784238442662747153100900542588693061348228705773361152057992915732492797414601466008414197229665327173129527947037658713659143717699909306843521491902156048570430601856116577034155252144095298604223586520991363976438020773769905532944362973567177096749392640159039546623624913570260807301330997468443398050379020205710136672297172803911071417812179414670004932393887342509394942993245338293898930375501403259179844444700210102212550550140325692711081516645987622641767383892096844383477251378566897796651919084121555805096086947026534607414692608438843390713769092140742941889850012590014815212686455849007693050344756509152648074274714420798648390335161700821160217274900448753369713164486449586071141903008533009660825791679613142102947091936708258020888873188816506264283631348376358193216248922653584786001079703138631908749177441390089725337517603596075766907265175056213874663489754847284543442915535274798373241582790680496728395759349038768482390238782197712442338632163872760629828268936484304130869624370082996558816849825617534960107232970218938059287281933826628056447182163566955576017812567233076446087433622908324047791345465844276512844893229261300384142539025354275623133907151123840886294899207920812859348169288633174784794502762289627332535623733983449327143629975153611310561193191087049158936436251166219255516633024527326709531704683083725802266957228748816379897618233313499157666267117821071039410873340253409002275481644569156738154586061550066115330859509828511987565205130425067024977939056166050796548985920748189010777031454755849457953789762074267670692652275453868880782594216037154733643355349798482568137194668814237632863316351805422653555807572882271812252953416029565633046999940543868932953426087058301817960966826196303506670987077215866734793632316406317066575110576787087187154528802087279709789185493316891857343475505026321690887794895554394783989702)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [338263460733443958039404389848451694009988089440006956,461828554846790351815930778,3138889131154965872018758505717957282671470699180867351506,4288379048182891887777912222691,3138925053404423452127938014027989759176535569915032531959,25714049517560383913054986904693335694778731226623323469673471]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 3183535980910072080879533423740295969397658113931552763396268431619385371350247037900935285242794144007398984479871395916620065939939610602694486342383390512177118680950214138398965914093554988641172553135789440020959799841756794558303857107231121625809126776793252657251842872520979754984725582471053257076497380577209668524694934203289629508673928431046785077792862462137295375401730527189144028474093229085712371318505624255097416142314397049709679324370148246686963302528125906784056262306642722191317399995111938501064086929292350537876356551071962796637637501974589266111854136578629659873133970539181754469419999776540814084640610113391322852530259904903554741987783422459790104160806349137098217285362312439250111534408827547614348592618605040206136765114272325338120002164142764995975647508353593800755599715775193091755307099020974766494191850548156434509213994398749384787808805164229906400689162545338690902689365271255267673833996288797452998939895545973229529066526387635765426925468924563050441812126178621745386348148579246749813650243641271118933495668290620655295600852579463631386260996817711806206559154329363597124042178161374598864095872138722690610262970378162442743127680448464857702572086863439355313173243256661851269675054305834298532526478174965709054881417399443170049992299103666411732727730211002089728826319950075307640172871419368910870879023650956500988465844613173002804493686628218351653353849056003077898644441767965143901368233334620515613077982658081011052069939920901076667489822277726178478016900761744654869572952870578061783584048344866972653817601444438404832861235113535642048828541788813443155395957500017029266565375295172391766997086705373394269425817029961655773985308822984967277920689946629938091776003913279094943475559013790249473949415790715594457246278873356057485272613906774644748678708417311321817629913691431035498022184320512395383972229384060658656320824759792801643411130232699968096683573426164917934389233662178931968232907485770268194343964193201937259831351171451423155012451593281408403755568800666816133735194127919617532976080062372149749148377965542378962755773671464276505320231417898028297976424791042944171296252193737125563163669857176555780276570432228351856479540246012205429930457395499954054454513873613380796403507574944587035619354488514706401552987779287676643110948984284180634179615564870500944284413736033557823405266267374823567904482421050914674847136930997035032966477055954084952626390787597102279257380349378262080612483110088393652653071060475109718219800120810973425370300267390704893788913394293389510246746723934963016993000656905242658705830242771030491180102294080514578451940439442943054859348850432421578173702608657327579170514678136842256095347873228728480989306364222316073391176279881710812786208989859085978697991966053588268551887425219182270081424629276136823964371435898700)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [41291926359062983159106981182672325928952013419544,338263460733443958039404389848452874673668599912494105,362213089670055453337377838006939335004950267792094234,338263462116106495231467823237860422435364886150542363,374185711083070210043302424156551125501971667184153645,733364353473512911221040008644904840412613648945935407,553775032278291560632171216400727982957292658065044913,3114369202500219604142200563559276713987951562677968860671]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 51263847532526664184736047405376612870244844208543435156997247010273329058451935664842950458343023402536867845723902710245881964951262110091700268630792413049289168051056447913055597146899101808073674758881632237934937750659471786945550374114666800401632077105727390959955611402457126443175796038723983340648098471385920368393774919860856590537087984564216060778499472765431648070127631609830502348086707253342383554708089319889333384444893325108472209504549078722230314877602464510700554210325878124792083523236428709747130825399554734533746056761685266691240027833719660009980260396082686157827322363137396279564635273177865168477793926435358742276485731937842749469977832409068157081952482026641715672995353450567961543799811410862285104635530555674351733799242182955366220184701783026237358131709352881416686432686929263884516086508797767902956648906299530152541487192461332060281332984783291974317180960386615639167380326128027285530767252730363869458430662546713287123391905906861704321424608358268543003561076931003021550564314617028946680724614552105752451189668995715232807132321087223047309275010148632193883237056445823464672573703340515345803449201419212517863268457016507010444913792427131451994985041462893805722418015565320165425446732631501088994629748754504001380357921287486201186363164896647299529106704137063202169848256883520317549468659550122262774248489632720774720634380203679130410155160488746066107886769572588641949578679067361552836293086748347570830676530006467927494476561265046735350036316018848402642273161946107327734906510567829296511233145548505209419129498726698758150696981758518236240190957911966300365552379496703751746398750200540083382186841257314750463749517069046311286963109792929160057593179462909238432442608504318151753752425798387035392416737542906001780005658519979699046374566876104145708065434775769590919655463411012499994049074828458062333092869090731894932249472218066440603242703206982492281094597019502686046470015508853221102515965561337858968197190549396543809051739046609549094480008230650626822618694694360043186006996305523189967121816225128715579521944983218973935951508985495663666220576420286634348746607413298962905217774414423323868405716756257545917075006858256070390528350209785041161813645133146449684068515553811361236827867438036429667490176304597042988004926986671145253810681989582891745631783667680913194350087023524751470995767750535833010186685114628140481485725621446324533827729169365341562651997065927676472566772494505291953909499788722484839078055842759953044137979237640334712370517870868664201879663904391431296149058041981222893795972031637591719934809179488100075196414151278608564418351838905386859873767384581642673530895014341699249683151150255562762101835780926471539848140823113642671291604204650614748)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [41291926359062983159106981182672470052936182298141]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 30 s51 30208 (Replay.Compact.unpack 30 30208 4341632137574602913820726063221706012808452277323842558168646819045010833030677338561858139918616303534661390122835789223182389120913985742753914522319525818136256797081823343194525796)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 10387129018270154446440566828044288 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30237
  rw [show get s52 30237 = 10387129018270154446440566828044288 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have choices : ∀ i : Nat, (10387129018270154446440566828044288 : Nat).testBit i → i=12 ∨ i=18 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=101 ∨ i=113 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (10387129018270154446440566828044288 : Nat) < 2^k := lt_of_lt_of_le (show (10387129018270154446440566828044288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (10387129018270154446440566828044288 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=101 ∨ i.val=113 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
