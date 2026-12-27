import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,28589718409218,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,59379802542094,332092513292303,340888606314512,393665164447761,464033908625426,340889143185427,393665701318676,2911758290802637288882579902485,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,389272487235613,406864673280030,371679226531871,406866820894752,512419937161249,406864672362530,512422084644899,512417788629028,389274098044965,420060960624678,389274097127463,525614076891176,420060423622697,384874976874538,525613539889195,420060422705196,525617834987565,525613538971694,406868431835183,420063108370480,406868430917681,543208410681394,420062570450995,3268289863133344099724308058164,55572860981,58794086454,63089053751,58794151992,63089119289,63089512506,282920816622902522117689403,239714206650428,459650896138301,486040249208894,521224621297727,486039175204928,521223547293761,521227842523202,486039173369923,208928418009156,244112790097989,459651433074758,490438295785543,525622667874376,490437758652489,525622130741322,525626425970763,490437756817484,525622128906317,490441517404238,486042933760079,552014168559696,244119232548945,525629111111762,543221297156179,512434433658964,508035313406037,525628573192278,244120307208279,525630184984664,521231599505497,525629647851610,525629646016603,516831405510748,33021399134,31409672287,31408623712,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,26577834088,26576785513,22281818218,3664450022650534889795930886251,66311589996,67385331821,65774129262,65773604975,65772556400,67385397361,66311000178,66310475891,66309427316,67384742005,67384217718,67383169143,60941766776,60940718201,56645750906,302267762492004626020765819,274910391472252,266113224183933,266113223659646,266113222611071,274909317206144,274909316681857,274909315633282,257312835670147,257312834621572,257308539654277,556419732115590,547622564827271,547622564302984,547622563254409,556418657849482,556418657325195,556418656276620,538822176313485,538822175264910,538817880297615,279308438048912,266113760596113,279307900129426,560817778692243,547623101763732,547623101239445,547623100190870,560817241297047,560817240772760,560817239724185,543220759761050,279309511921819,274910928015516,274910927491229,274910926442654,279308974526623,560818852565152,556420268658849,556420268134562,556420267085987,560818315169956,560818314645669,560818313597094,552017925607591,3723878398533908750322635641001,295011697808224143180173490,398064284766392,398065358508222,19797929666750622442888318721102018,25962752021862809653139989676855491,305892473645230301950415046,468440545136844,30506893365331175986269552153202896,2416735833167861125340178550994,454574999821002989960433876,468433028944090,3723878398533656513547049144539,3763492480381300689685440237788,36011917996005155180768,28883389355891336869634975299932385,345287726633191,111413072104,102286266601,36750057930947762262253,113023029486,102285611247,112484978928,86176993521,696956778759917285346620280948422588240115,99063206133,468434102685947,111950074108,102285480189,295011403236843491831714047,111412809996,696981374102783361978077160749058582122766,101212262734,3733781917667420008022474756431,236619865813851644096680911161841193301,32470161148251430588759,308312981921943310526550360,637611153198628654787030661695863944155971267641053594,17282603826867026243898903331508648,295005647095979992025797033,696981373615926283982748220930853237166507,5223346499117135216590079530153562082870511374157430657516,42789654520767571292848953818727191647011563059774562279363071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 134274104927956570547805873405485136151410098931420041306180091149425825430001537369519946110736334112120636282367074583681293483739113346377772703924034710886846917890956315732798801418460214710896441450201995122519172267100056913346983564257790089670102740852939965726452331747543560754041585597436235176796953632318102036163853488734666914172079625425278710628491379464221721251815319050397249315581028895025719608479468963167296123020727379942241724025328824704387491202859127903448733918480249312409679019019733029331422263614513693193367714244928285274252059944639973661041536681816545078477147286674697744828092577156436811936754312567004835110794224283217236822461813443382828298029214505511508640383583877913202089138818459062730024392303013446860086189227957059387058958110223975626926518316461559649458241628169310614237216110309372249306537154730948554975475942600508924702846671293701983354733489554933445021871991155896978312761726703786300742112504924183099669354234007729423382328726825191611491309827428071693453981429878788878494317134481729054956272340598707685643519160790750611557162374607978609046945759669212220065984450632255766609342358867731618440014482577714908674904337708576752519257932900293125650410045278252858577542750107099357148101178527927643910879512526708475148150912256915364398477351912061443349260462972946014899106663072335876804793331640347173641570001189460113947997896759994005305773631264646371704322134724642118418854221203454764293362134692418265937789488100316660074235610047345870501050432696354030506762914068961665715408292696605436923256639501264044777263173446647130903531518650367214410567326046101583556558255195118361670213563023939206577971764688710182181781980695431595290467510288001552847040179889721321722598916300047358648221955252335935898453254461904941859496534249034371771035664580791789396934328315262547164731205917079593749425838149341181020793024072740555717449372270455277144467671730575417642219497289838703477080584250024707070257088623744307617256741779746502009676195348525426995372708077499170639007260670533106072820789993298738990558900922593958870548802446162542279508082089006929917645346280203443070090309846983453605979582523873833865500623732534416745291631887264941198699115339012199649677588619041982662664424073029967069558924609207769394872112823817521960964870450697449009722689980813578797167619174161591541733119940437236000528835801462347318054914819976999616235133646999752838936562390748869313692722070706752279872578443481931882273326205026747218620099419473198477193886296304416975647523238416253338018383530763064203346420194824590797946322190938586623993440499850342945487972257577861540717800100304407484321631964829103751835665825072635636699685161221665958614509634385347796006978411794182149249014631845016872804957772182485753097168543960338960104653062085413320353556756616803228062713372848844583894069752852105238342035458475041865114623392414510811018030198983996074219725708269433319250377003499287454186998357401031059873011017432825488112462277249018213169058097946652540844166642323554461133413501384542914809593990479878022524054301390223123404306109224009414273493260782361938097090798915446064100240751120183221462261771666676919533398360380362516455116283460506796249678058912229873274863168034254748865969809583957987986768366349149689141270058087930505667126715831173684658223868448420427194882335176173306124933956958604147521640616382933638453091131873591672585748203716671688219873948936369396763009729073399607135906998625888798756242269238785655236237954890437009963669312770050)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641553936,61874471430925549456012246001924873723971799647032966716199447,3723878398533872666546276143640,3723878398533872686337485443609,249909873983393047769216939650610631195,2416739461273719718727813075484,3733781910583005487027845075498,16771336546733791791863159814881778714424382018,2828570663971066435,101211738693,3733781915305948501027127824966,3763492480381300689685441286727,2069153403848387370242970064074012760347208,110875087433,94768960074,3723986006510153318635075801676,3763492480381300689674971222605,409051883999822,138852468925220766119874323716672135773411310473818,32470107067667943395961,30506011840789485334709264214954619,30506972598331164416485742591906432,3909597323735077505,3723985993964926163634930586243,3050483746679072898637832458884,3909592900726428302,111412286095,3773395996563080669823899800208,696981372966780231897218115868670190162578,696982703574168056091517481936670884893334,162183665868291610893845926274540934017,77833704945771102089319551480624739258436910945225,4179440331810156906986159477711,2228558062140731386156382589905,309521907741522755330184146,309521907741452369405121491,309521907741311623594218452,3763492480381354750475570648021,257530126738967899341624280,2468265072335000538,301055737060873274921718748,114097165277,2828570663970149342,3169355006441117659195662930911,3369037809532736480,416362875922346852433884306259935761396805324961402987144989283324,2179001770811017834512662402045,2416735828444864021969097069567]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 254528685096865560678269589829557954267298280079586999421063851422793261429114049632276689093899296576801468859125328529429790987300549114355564967152799498034427847201738204508861925565717641998887294003545434691098616300301603953701755306477366906725972143004954800025006636965472046609506267877973933009260147709852865677118802573176450278015994737509728864887792775373276884974291764651967878679823697003825173460207353211323389354920051611617697453362395435273018755790490469325573590074419193417791821063692333389513985185845443291656143000894963286619800901093131632928746668171829416045549359114077840641492550141692784136914011674706426483943714024498239115046428351780399031330962692749697483280208028854878543340829744975885613235842191889442113613642142655237999534994939034750242333116805833630189196477826908353666174610853458251011361868711059242588668003240261618698923640353682238967789209126009536573284534220579111955991796879540952396582721659013142157290173208228639317573561617125857380603175265436404228115014140494966433016589319606068497076222791376434868813346680806872332206513074527897603255451565310224772085231152848549089876307184286863385083695690793917144506632219338748367004299141789363423551617498851130305204496842044741896900698903285157312740695407901743507443467032902201102889918816679880161428409853775793865956070169943063466749314926211199921808331144960829565487815542570363092020703137972733653575649489841423287025241296071379195293600190126070924449082990866205562418751485372495847248815724874039902930780321576220344053627832110697243187087099079436643844388522189855813264410635231334519919590963771968409727321738580978291881302519486287285195806291070520439119254627928681441095769135513483231914319602164146264997476967996502749367526628654730883557942140936197435994998208884123190682435431581237004068812429328280523286256035509655333693006088570670654402693311724861108105689624756974853235239884601058262287801232329450895060727201575786561940249892159608978378591842048319189898626603995581525633315218622878401417067526896794282145076793211381769459587777946131753869616160593651147648046384944025172928366305049238329835968748469637060917775156075178958547463847585921563289622059059137993597299392900443656636247675936868754149216319191374522230529986210011821310018883153014644755603346736668409756563096191570274832586529308909843730649491325144395451893651028561317639221432468126922226383640808209328065013454522027710895853393645335216611302046666559627460350131000968788530091044815919568579667665169493829929266618924303262411595096238193061832515637171234443725977855360203171147941499775378439370107025649774441354268155904655539801982409533971933739875303964876238323577974338636461013246998179570802796152680556480396057717832344674579281571714928355447947656795878242112120063006622940349339152593174057575433155732014375163788973026506745965058557)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2416686261009979831326678324224,2416686261009979831332317598743,2179001770663443881926211048473,295012731510465797989471258,2179001770368223919152820294685,637613710826493975887874984050679905760552788427183285,3603145811899356346,4107722697297138875,295005647204097169408267456,11285489340842026963568477662202473927070553380,33207976830610420045095,138853539469905245913234529062049234633521312437551,30506893365324092436534248543589686,39195907386,319167042423459685991585083,29517817253581004346684,29517817271173190391101,324003336069786156507731262,30108185147923100734783,3711348761659151681,3711348765417248067,26861305980577678693700,31584104822205691008325,27451601799733551109446,32173968282603196323143,32174472690159508329800,33650104160455031428425,33649960036470056162634,43388579648772437710156,4143711926126646606,3351060798986622288,4215751927441757522,4215778316257695060,129756600833365,116561923380566,402469848454487,411265941476696,398071264023897,411266478347610,402469310535003,411265403557212,27452034198080779261277,33650680691584670012766,33650536567599693698399,33650680691583862576480,3855534333513405794,4143764709665117540,4143782303461774694,48701314078768254817640,4215848693592888682,191337842972011,186939257492844,472847183615341,481643276637550,468448598136175,481643813508464,472846644647281,481642737669490,32174977212080062010739,235322603574644,508035851195765,516831944217974,516832481088887,4215875087778289017,20771713134087215073809799312283004,2047375332365407694500056957029581749097854,4486062474086585727,409780054101425289357420254657293197749889718538160708276448269716,295012731618618168333964693,2416739460830457272853517997463,2416732202847744546635873949081,19797870205724148533510801257305510,401551526218289095458814151990508995611159760999187862416175764968,101211411945,111411238378,3773395991840137655824617051628,58101693361881080312274279076918682853559925478896,22717170371062338806867943487706609,3289475547184520617469767811542096875817198669480637418070723466827259,696981374102783355927101590028242425746943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 44785068809060759863731861567119158276445508404478059404163668855358946570627880003233772545250055471304015959717307353532275874339027573816304499831265563374159859515543168552221020994760426766145573289810685615234160410752023855727036668209296558912945105986450001401969469056899684040104366221534569907978073629495427422032935436119456589062285763609173336530017783691397508225377977305598868282552162325758918217059490470977016478445965306129975373106162028150311680625130064767227761821905023839038158944593225699708721021974514366529210993160598120290519552171664284777169639956223789385775633756396256834702432096829389121369594674518211660981632868636618620380027479161655415460800514962724730037853149807163052002537731822732517851231577880521179580999294300530306460498577008797283355719369086601080840287921642507098154794735472036035245471329291185302812880239655207679910320216145447513616202427599868385999786452649136801066568881652884769129498560005914643163771561588112171493248047542872635640841065076796167521298900781057503947161639288692168450486308257564206693379549202603748771051043218042801950201383364486251683974202884725638776659366289022338105177336740864902131989502085873840031743472877280239547343499378357615237045575406826040129055672151314555436633754691276127817803665702581729895865842876472515988292129687422612736401836701614498795273184224414030145283652992942753537334656539893442811872227951133393613128891114916472616920551879489390369399622290116190612570722142307604691258120688579974786883308171968478192535174797502860196158312439624222724274947860763046102963238752582264223171950007802225812535288118133020527855796710499279416324411437715036980895290085843088249755364754747816259529814784453142439531898982520863557423301594379787160502646861465228534543878441648975464348708393514811844356881770329847179757698515997491419123002808422926145317506076859678845412298197804630480759082511552987972734724009510162655924535246581672037022562325645484096102526079952379108119657434914307274040390765383880495078390102676135832070406310397978189331753514774315882196115991955927685072606045436540841570421915408477241707133229424544019557388216614412424408008967434857761383957021946636413554650923431249730989319631971541227808149291559563017761323526667379827519266756698432684547283745167397877186426922732809908356713216063771718934956967235630610787301487592379692250518061259550699467350213256922818539200389794234167387082767936268513596511276786686935396646769520535301254451338892854331373966361354648064399076015006623945344736355805706450028268632337507786938748645361717076287100111296941171284165114245531482153232470733895403717129549719710820348303435334132883799865390395950811900752231580692294687214199416823009765778488131173513914178672025175607608797851213499437471582890710714394012263533096711912790818558625445756364866426126038471024077656246584961478735048073164181827023566894058094137260523403763696590673370305580950105180842096391932874286212725606397)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19798018802064361204413032713819685,37635699906033354151463,49016833681418294042571426930860102238408820381876464770258558,32027385062549857801866,2466271571725911845520245134987,49017005371816762159305209184181785066809222717806834667132623,4169522296563682141103287572177,3050424501049752422387882792658,301058098604371898172446419,233964330687431858985564340729951557335,1916635794394976446887844935023269713549018,301058541002038669656856370,2525698738240509980494467667767,28558900489821458297997672529565496,3763492480381030438512956446522,459410703171527897864083260,3763492480381300654490598872893,2069121502376488532259658396730630276781886,27499846955717993708409846586920618280652672632908989451828042211688814487,30912660341609506204669650474178460,1125515574950397651098009421534073988658370132133549993,11374741342903428163909212233718425665079842736,15701113137996055841929145209621450079559751602,15482495632725364684552175789640362420964400224079731382944807416983973043501804394434,1137511580746470614784402671131184640104554291692738499,393640733710277,3224852227480262599,249912470448704741061580530212209956809,1181601951116881242089172329829217628231631,376351237688047841662508045296508588520097223764478925402631423571752494143479,6972925701803325059804319573366035844544768438869394198686028699640267578732431159230802592270074960335706111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1046602946114523894328202189341888145528629116466222766805545443224688108555786754407107228554863522468548109567951418101737790891261727939127324066441002196493516884566070629099681557106965491345304880104207236214119812522167535136988511308446509565052704653977687351144242854729296621944286601328605665721437292933724941093333762458608397896709820868908477804059613745897905727332250670838111211778714030349218720375231882711706383601695906649866574048671587231810069291093487669109835971491407339030066512270426315788115356005605461460254865754474365229148738584664207204226407406656715003543355279045782834107477876563113814201040120506923020029459096873241199900711680358757083715366258577964255122465881281331992127784455405408529197840044805149711051772015105413938461867026972921230540555145471912530022361994514427973418710213426239746124081615639144692845070625118909405500439668428324865252072803748973757918775901202082624917202384763526819231987356099150498994485858707742871672861528261180802813162215959176450418184265260687506732647485358192096367383856856703191228149949068578800926202081498615324450474750487480171386141526649616147761001605668512983762571816626019729948440269586601719926272359748759550109558183939819228329766100157325515341265366160757498082236957178542226037264797175900195803996756832379446087199366457374143208911749728798995661197091093022116706368970181095540384503228627112163735869667597552375808997105570589073178690000398509805756118110552606557121783927446423477196180887798974246627053462503615229950860346482578008010396622797810713015340257190176582994472123336083991727725294371896822425002687874209584204177149938984095232039311748513553772701317310792587564488989396080539668741982038011733008730707504245410723344900731906925077218665321782130527551346804101057548228660273575969574122398560116949207756219500676320766037023962627557044390949199407521231417416107220355920075705731752699279307830170891388038477426080510643765732982273880757032200478934345613343489516152352235607060994165486293017904620414618503134170240436993048538975868327096387163870139970294893350942630427287246004953861633788471372987930051900479650991967459265073684918351862213731599476754004707459079176748383010936244536550286430198196206027328786454225594699602974179354490916606182466513849502243050897099277822438824231190847565044291562282280317472228477120188914164785757880094409772083695832038188473416010803233331854633345358787791653123428254503730493597989459193069737317037041188355239882903464223963936436781583538943500502150196899657706302183936729597935298656872403599814829178357037392177433838091080181122435699845827756621202114258529291660565684165730280943596457803494784197329808766460746743541469907199820792591697137827858095394220181291252475971016494793660785678351460777931300940366196725579273828)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5983500205251256596974973034751408608541003254571693676603,2416744296976998177242364418108,2416750341606096250388237948989,30506893365320402961618717065877576,19554352559233979247999911381571677,36011990053599193241696,547623098325089,218002235469401622465695805461166823525,3981650504696469743,275160580959274943604685319674409392369,295005647150023187554441568,2416686258943944477469627554147,251482546378110312668207461,113023687014,468448596138343,2416686261453242209024809802088,36749967902938632198505,401551526218289101304999107275706966022408439365414206256964016496,19797394808945982849787990059686259,36750256177291491481974,409779651606661734117758492193894418782263888917095415038244985226,309522645467146318597036430,112912420853872128606908587533472096403415660239252,146229116548539546457785675136876124571,2522033799097200599128036224824982468113497503216298221128429141667446937318357716516066338846966268478259882052484176358,4575800174833408487,573444380959084261746394974045677811791045789090363263034426383386211326586294707948352162993700368030207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18831679963483023279211152108061565158264188158854304885598625473326465787300209521357793835958909412348500212192810721203336472140380779022546006443415486455618823930767168666679595482799624901224360655533732052483554230250229075935207345320784542713242715140615019938190682744817593519000276590431502947247809351064660263737272947540354314534901039146062943863576816867396565074915471174845370178117021350504916224784873832267740093492941709430852282123620866568542996987457964114653397714520474600839712371899256454419741859807761327854359886238843563804434135093073168555052383138302752829573445306192496089139335684947995876265233339673476958826366487880298080143278616853521470780252742430097612226410030404942924281296123297430463503289185219075223554397945427761052318830586784614438687839841586461936356881717492675302048176865712274881303216816558964844706154214205814623815531881369758914782584024736766929401990548782466357548916401385178407843601487752478678332543584310529988414521533831746276595491255677536079939962162645619813580627287416627530404757767387251107201317175172825109253614521872199381609546949858180587950457726850361388789892293861169221886805511634728190583714150360639275389368001754969627296177642694971006351298299787089659575062395482335335473972711486560957263671701106488405391281868667484223578971893141129890965464574872808502383798569460041064609559407269469986866309833005600615586216404337851948009585198695926327180013755637711788452774241914149403693438691036604301096386113156605829818273596729358168610215946083049192167966791241564010790673081386934636460933563072914387045208649948530411064432448450744081534734678051118245389690857894515385333527339840813066323720265823691583918092078278080959151304417170957423972870088677789922943229353248946963481010808762877531089530475482330577095866621255712127703642726054969775540668203888543287344852681690692153591157152466323148431612988844561678945702456503198032928639693246924975272662610150396664759242959750015498530830340035642619982546071592998449208451552813769543031903228096363498113616927858448651962248019365378017103866128170232366233415645889106677248963427795609304585245567999884119111367533409643206891657282361344842890391161185081836101748249852481459308139225886738529930367235571550769196115590052976272677403911828103637481069620821573112834498319280468898519742669224710157049044795894107860356456350544805941849351879697539079918916303639881223415600227150440939158549902676070250733708600809648475184806990148237743902130061186146286458768185293665437857217622689384811905426634813686290190273176694989702021177984372793756561496977227364495864295177899596962899684761194803630355839248818449286508512021912528156854286120325212520176815105547990143291790994472228227460309217171792899446270257009044219956180290545248157158094167281)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2069121502376488532262019579972065099389556,1181601951116881242091386101238852461435516,3050424501049698372590720621188,3723878398533872666537954482821,309522645683396082896181940,4233764126655847176,637613710826493943986240756601555841019674156587195358,297428516934245611226209247,295010370129103360006691809,3733781915305984529824146791394,44196019524696080702415019468565121930135775464617077683690472,20771713134087215127826616226356201,309521907705489559727774698,44196019524696080702415019468565121930135775464617077683690480,20690533973234595540424794495196145,3249035628188547822114314515625180157836335506641177476233790945729532,3733781910583005487027845078015]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 45438383490172088373489989359044673722827919372350515888112908564649493784347163324305531302432792745273561983039655198398554339543523544009901138017549336524304882064106428779887765384783631538248598432608577575006393325754224556296344697987227889456587515272679221533443649061380295136328286709755196558657335975923211862761869169938869889271020898850940368922446514835700813207935738531752567387540109861123660545632696040550988063652620985521579498990064555487100790905705964939909806231262202745952416917685638145640494825107393925820005911371565934750926620980627910270766045009245918260702939696031297511751487499799789599874792368981905046867297785224251016448934782433979395376245005483170522194724205435561015098043250211270499591679357544612441952196574594797715912601580401479975115828995396352958383482512725428986440853217960913357855262532356725683856199961530303109170069748216513383245173785910706763107926985043476953123337586973618564071872552727434218796053147428988857774487702037243836873493469064414781991286556287163804695391901123732442253163189673627566303208359054965466328213779372083807739857042954926778929874879934545177850293645581944181666576197600059189493033743088765754744805563049225462916556240904989650613991928458974084656662419622409624850992915192627046743519310574498015574855510366644030304474476583869357875457206225350320885255046143662704678597205441330642518035374982289726035102732599164883477620226313956830202434272585558393269598156435274414473564872449081738865252530020647425541562120377184245882197882941299003456137776238570258821962883572928054795204332876425068094841341460332610244839155256187361744079385818301937715091893282976287052247922738981082186869941457727622092709423670684114047752737789997967328999516812204329898053828257155591918094332500926833528753615897501944815962348397863307734716716317381613053479601042461541660600711206604169624229856857492472268191038666582259527909275620955399491537600566105715604125509651961998930757257634470300298854804883954982475245582116746654194770802967033331301500596793167799525601923657120188866465903536608041629996368482648164641394996669496965048322276711008842833067031833933659020717856532616109615789830668073811107025409568203509095147321716329399869279001939531114782336837658745169182478579697839454620014573939491126492901804881984546541343201309637283999711970509036284480525759777718365647092792840705195663770668828187805231676683322442419015321743309047020085673967453778685243300052548015672502306651710527726925958387538619747632526726945602440493502307673920334369761172593985994693934503155935123852478350246878760887560224517410952286953626893784564558839741980986895617600590230933931066117030346829850791531480799455946319094989014479480849599753882513)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2386957563523451315283724344359,2535609509748563508814213520424,2337513710559841927693408279666,114634300531,309522350427347328759078004,115168025718,101209382007,114632465528,309517775202462680950512761,2535609512109710710468713061529,37783526058004213341355,114095856812,85080409416844732296273599627350252720,112486948151,3733781919438559667069225147705,3486308759976618446889656786248,3525797111177821447951516573001,5909940410886059517121080597777005979756250366274945064351,170161711675713076072135289223885757862,277818063226805817298431785350772956586,20771415992205140432098727211343281,101211872690,20771693319789193640304440762834357,5909940405039562193512082999937705816083302175357633207748,2505891697611853758122102267334,26947666773497544624622674565811385261891287358920206707020484167814520280,261155133526665655663467993,409779049176585518656762163439293886325973971400869153141086920183,148891466416062356228358342777999728127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 134568355684816795719322131404856089497562051421396310426914939290734575345294298723138659474236168447574307594003233495336149625933798926572077954077617390806513267883662492916178517414844797607274209190839319226553206111102833165782962482741345019697692473997129929739028917138158223991005636868147646418843642371624109680690890454484155834183784072733780307096046627406507601223589275144172777098757963611204471203356860097945961725440644632459342769335985980401901179249888533645476920618266693796843578816063945521124919702001054460604973620271107597696903384990146718724724145846553995474829618409499861605306565000469652307113700421781050129341326985122431720978888840148110578424701442118572868424652044836593918888575643727115049648643244164302011306364261496369823972016786506711206371377070324096991057061020347233024728238094252054127649680717005477373768491421615980465264547854576100405115094909342875749681852887105959539076821946452510367828725240721826632630414090371174198948571400143476662346693815811616479694744353311039359623264786165391433475813402582380565626340629947684683533222320144188680016131529930347731062795723525288557360145129183545691644128759101906194970648775200373255215791764255148372196915656929247878717904792221927928132131384272053434249634451064725243538328328962618166876660273835716743383597379446012817852196911416419096274005323670180744850432805692926627756474450020175767246043266027801491581146309490867139517530604936856200891775368648047758688364495730920401800338611904616661947556174453360436235316207370582635711522055385100147575744273557716946667292814683291656652924315968885365279343150321200832658250819273268713223913291221988817887604619015348928707651200424119614534717772867141027272191274034325550973162863892139446366521718393437599880290039353852209119132185426945056466006809186022883341154024108749682474540024810847454369509597370555424143077993709383768591455366540725538212190563550141081320676564064410608585378402838592194589702185718495067358969734516796728774888950312221520997073454344646579692743029033387325553752821723742348559943513045735487115395810406170932274880475508958112362938311586868107575365999060322059595346208035848945490619838833119712419414954534150902731438029275995253661196740746558121022433752127895746316692001967012449927510758102118413993803784508940269815551484875101382751717066922264891864904688554441644430760536533794000576197831346080436665624839960874221428167436112352302030265752122782292699854124216529110457779259443995316948511560326486407912359548805797325805879314631785243867590348879188004726436253178027538861337659447381328506656867632211270227423021116562692856214939028116757755151667873602776902297910367526309965573336361647647197580300463802423239902120423303388872088741279964475301444027015077281940305)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [237277583079404843588110059891242180158,113021460031,102284041792,309522350427347328489659975,2047375331797450693488095628601432407678636,2416724951801295813707712208559,111949291184,721428272099555897265115225309377418701657490044919599,275167477691614204853775309866681638712,168167139277537778100984269539244154815,13357427290041745097764335348918707005951309521042520136353852645483684495228903268351]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 364457544240118523906268375819491261216319908476870172038520077331699362783916507239551044100702680507743990140254566223715286066805370416133209797020801950143854011755732784112135353998795843168400150706018979694440436220795831693349064138685092516656537473888833113051683995675498665539573474602049781971893882652280652470999784025026439328881661432354862728528535242449775155866840686089629139616279188850099874880485748043868660227479656867451914611568186785456600599909391076412834731515277743877511867698894300630303745706041249109965843711065808373017245229840523891345958375330259349529015295932433841615490260501605611273213536602276511395373566616001341901195862961085713039621247007065173342336286498494776582218634212250231274456513553321704687993960779837492901273734172494772807705764047001740100628006885647784751855200357779210198191011009622728884054722498251162681053938606854914817738369102556837657926942855547965520868861220272063871988072992166242827070488458968602530570195428712798023404819388042664485826800938840212228086233117426049659548187277705150251738147066873211007501749629867682195852642989077630826376340247096757679441721017697690242811259591755163359336996561712744768458033584450534599428136140644243004053471982276203988093025865942402376462864216528989195215572555041720039146188817638090714421015929925325044247571953882340947559363183009968939259910625945106227090241090987231895038850407096285936695208036593310970349121249416314352024940946624100610668696339604355326466506745982482126586852604801159084189379199606317831071729038616124930923550716452825862571784556785040908980180641021594095888643231330697870753790734069482300775056528527957268646964197584131826912168843416620876748295339623443227653501859553783372934338765929408073060161910859251960306740463231266308032827820658667614701075504153716199941771529533038371563192651698890379725338769149794525501255006699489174489546536019941442293102769045773177157010682024307303505184083895450009998250152368510779775523788407239876101592000253875348696068159135794382292108044443499394685420209360729555035107751860920152293909706813008501938603781149041564348576007319649808788162819099543380678670328111130210094968030435167469107492570083213934583850314687251356826792522703535362625385331371504024273063058532237015748252526296949818229303617643859256479406124502672899088648216236493045447007098658951759766346928812488013681618449362831117857523676338780367670578505558841746796479239005335654726491253557687536192829780654979420925247966324263172959507258581153758898837302151369490540012306864006492673052018616926372848504226867207527644076355467693071963371156643665190624607887876591497931989770635308114279664577879490285741614191155802058291330208631716)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2900663432448319536,233964330687431858985564340726730334314,77831965416805733158909795267041256118176673341706,298635670749404501880971531,302259202013680962824380684,308312096280054001072414993,5983515176145553587961698303743831407216922363413180424480,2139403405146746744934171713826,36750112053307322605860,295011697808224134318661925,2179001774795568617424694124838,30506001942105612290022095569297703,3763488853161065929439659827498,113022509355,91545837868,309522645737434884141359405,3909566521305735470,3909566521306521903,94768898352,4558164037853520177,20528274693979708235415442967011636,86177915189,115169993014,111948767545,101211349306,309521021829358088429117755,111946932540,20528264756611389824956225522442562,279293744178296237845061956,2505885650621626557101383459142,111947718983,115708043592,116243079497,3441099793833468235,543216461881676,268413411711560621195206990,413470488450011326327759185,538817878434130,2139414284149948771611616125270,309522645665377284733542743,538809288499544,4053725690921361756,525612734587230,2139419128709628192471013138785,3367337156567550485514051789155,2828601454055203173,26043881727981985266321210938630510,393664624468335,372358007887384040822153585,411048357058066173695500659,2047372673909416101696358834950747172675958,308313424607778891958722936,272039746142106232361492865,115170386306,3981650504697389443,3723869932510838033847187841413,116241899910,4053699299419365767,305885389230775280165593481,309521760131528172884664715,4120019207563023184390914056590,3367337155239348846021986361743,30505942512520507894589773817061776,547622561390993,30505942512520507606339600282034578,4053730104537194905,388074043542374220093333914,2525703575124884535462131933595,36601799413621196595613,295009779743183624014012830,102285091231,3377255188124370147898277372320,85080734143383198393100473984323559844,116241768869,308309292032646041167405479,393664624665000,20771713123204816301605542233121194,696978714916476474264982386933970236350894,4110115690790947402684741460400,268405146561409287078224305,327668424647091,111409930676,309522350427347328490185141,305885979526554850129715638,479174071467806083448592376126446961828281,3763492480381246631094869959098,3763488851832684163550658044347,30505982130228542017157719531495870,2535602259293131199588933607871,3525793482629349026009961341376,116242686401,301054408678979835053253059,113020543428,20528274693979708235415436524560838,229719520333741153487626695,2228553230422868340097043964373,35274264416836689207766,2505891698054791874441326797271,115168158168,3763492480381408725489834435035,2535602259293131225977212674524,2466273990020489103136084238813,3733733552221550857218802983390,696978715159736631650144885105955707691487,295010370147111160102134240,2505891698350282099383929151969,35569466286038946718179,3050362845242548135563302150628,1125508632103991030462686182256869025419969172814438889,37783417958417406108139,4159633288820155353187686031852,696978715159825771800767841024046118478317,2466248598445738116050577990127,4630248034129551856,4125695326173929970,3367302095947641991225313731059,2466237713389445674113899209205,3242734684593889782,222468621638926662837903863,115707257336,4100212171067032228439365919225,4053730104534049274,3723878398533872664338930377211,3723982367187467326339911819772,4017683700299801085,19960030470331173446087474541208063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6323245217709284015417651783111773384395510902575354796426591080896129817571980603495203029599511791721336202010468329283107293762529555571343594373928543885370145953248633915106321608463792225900647141843750450321137890800403567274542688458153558025974674085424729441170675842847113277594306819837648451837464224104105232630892834918447190974834583204039145064499134731607380235562234340803975324374643624973977403471357615548926660581624920567671856639561830863994223961986517774673180719580937682684418554054663270361046606291390772658455796252357465170173610811861879449431293570196479083614268653859378758255439791920790231063442998486087725538118702723326647124384417576407343724125870005550894998509467661062550819681702784833576703601524705311191858719323741082905280009454636159574213281855944963963691815428136602113566946978534221284173071300489986442047239184617213218834771630634683476091700237095852397440024535167209773069412060273787983722040916653193147768036627055088591353213443467717103456337420052676598169409740455436712117509204777883074069566446477448881384415664754901415213002700096587205477236700253288014853841880723053537642448472080400546115504065062587266035910046180853363030353267882784531088019797239614725663383080226081625595069305570288203399215808431497263718742387710370587517492272735108386662957735653332391902690733770049666972402031494603765745116128453071410779154983607036986665675959980020469716618686568008988021155389869220377118711405024610909207217273019326623678768453851367108403870324230840257890910050005564364387009290544726631121115140563185865429782904092765499738720765304689727655227783102613788779101053729782436131440259412900284791176192683423496514220001283089879918365303828093170704075180960785215615583579377832313174066319103761384798148382764086685517131900685488956540282179753110722953751897474213651293253095722861314011303120721315943983677581352819455202464339830242384276524501214699814400291405952190450761108253528704197336127448964628644004095453190274353181816643786226885731350521593499671846354751003646954963659655392947816049454457431463896205191179898598163796934205875865502070031041287915034137185863926214698429343252542485876467101999775598898557529586435239015526964588663659931847123181151646241111590669184455565044125534933006185894240611384797800800185755641098925400310360098230956939802915320590202100153159770933697134675499820465729287944043593055466657083576609457125419302845543632787330921164017714949084089252193921058420158065164239163240508400964689547503875890622874326663168095974200895806097296108268982517199754761697180854701027231736483368279516644026490773049201840045417642805347203859916630295843252401345862189454189402549745449739555449220850788627249544722906477645446695934266577202054535286687810180467021665639947402713293539151276590314291216700835998942853426246825938739387959831148954383439817810498631410741891459229502818641191150601722405040303012867017566820430443172989054838083203028941120402277843265586744732976905984841652882174651137844404319611864601827978614505258385743604357288834664572556717496340683737944472752470350706667993650161894698858148722453662076514824224167167997)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2139420337929748923379275768320,455778612383807453159629313,309521760131561166825890307,115708174857,2476164204180790063686679863818,558584391508491,2535573240645719407059767665165,305894982168248144163709454,229723652836803212342010383,2228553230421985696149980946964,538817876075029,4630261234711536150,3405119383649788439,3050435380791725033106872869400,696978712888096815043700384670390925533721,4486062470865822234,551988664082972,3405132584231772701,34399838300349620723728113476444705,2436538037502888989450579157538,301054408372735060392059428,2047364698541441415170712255066095569478182,205376111140952779020607747143664017964,35274390528624593084973,85080409565408419409273415886410097198,3723878398533872664343494795823,3723869935315049426208776004150,2525669720331436369244125241911,3773395996563116707419159274040,19960169131705718057456368527974973,272040188053505202720514626,261158970233148043407827523,464033369694788,3405119387944755781,4129922732009881355036944900678,32470161110855148249671,3367343204000643734258934489673,3367308140872104142332653871691,33945288105427861021261,305894982708768070848750158,253902021312825652406755920,3763492480380868238557358760530,464033369760339,227301668694507496554766932,459410703171492704633397845,253902021276796855387791958,308309292032635029942903383,2505885651211994240328923128413,261159413819881673613484639,2047288275071379202564536148503400390861412,2828601454054285925,213350911158652800849216742856032133742,4630248007016653423,3377240671420984715371491238513,29517763210385475904114,301049833021617679476105843,301050276302176912354681461,4630230441943573110,15745023091536398202709564798879574753651925630,2525669720921750189614031708799,3981527350535791232,146892432085930503468685570847589278347,268414002115584923433706124,94768243341,4630261228268692110,508976661703661302822216336,85080734143377154207030551772196119187,305894244658814945802494613,3733767402735228284338795324055,4238846938763663436497638007448,3377240671421092814961251066523,276875892503018377040208541,2069121502376488532259658396730630276260510,189425375231147869802389764286326645412,696978714916545807370400921198742957761191,22717170368644487167638683527586473,3723878398533908695342758240938,308313424697861878548538027,309522645521213707139392173,2535607095586705494855033201343,169496123834922489874507014452664083224,309521317409670403855229721,2069142770024421090913625362110526580728602,275160580959274943605189786606227825436,78562805465716443806727869477873631347266789745446,27585275527173273435013798521611047,85080734133502650473727616095751119658,27666474501114692461457323891499826,3369037809536082739,9817686608908242480069699531580216,20528274693987530789730627412206396,295011108088938316237153086,309518217924320462598316864,170161711527160271948743985524848075587,3909592909584802628,4125765703511384901,24989127030200700483504968248894279,2525689064472805861817576268619,32470161148255189771085,37783490024808610931535,272041219575793519569085266,4486128434318418772,57366838705155597061037238707562788833731428131671,30830500685096632955806379701871449,295011108088938300935807839,2254189924100148150681750292208917024449391,33798488866542830003061,16771385549389606205713556529441638531110544248,137392037848919196018428872005521506458925913645947,85080734133506275479650433580506325893,187007440781945798975821441919410246468751709029692529810707414768461812120770165678187458,10884026937243248534613395312752691284942169028,19960208737324494452344765805175751,9318321265368873911149021615724841558600435135439221466066,2387020436816935488611519833044,217135016478381409652224084068420904962571751843838175061051714829727457256417,257530865419563517665387502,291385068013400438760285167,16770857370669050256147540917086097514274006000,2535609509748473419240485954546,3367337155829698741366789121011,37635573774458804380661,20203587728492718965585551045698550,251480184870609704674927607,37635663831053085713400,20771713134087215055784415351219195,4594166460012504060,302259497341747723753038845,2476109802223597352983478248446,4323739348758471679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8735473630190107879208362043916800729976732193486279740695645473785699016221958262486898971485925049723589943370351786432201660091342288937980813042170540777460344517247915730394708853687399338049984320216497117374845527566234242594827782446720835577265555594598156035467164797451048054463304753585014126317130817038022813857071735012544960801989230777045124897776929969817397782641446685591776389280830380565273484318824408839592649666394663087991533103084723543608377965186495145283403656647735142092787301799797831656996552208659280717879505969771624381943594492415239092584275164537785319084138451625404951250464342001805251576607789835399442980044554604887986039988227409284571141027056582768292822563389327721793537371739954905144114912589492834951412771594528489142205033605752038923321795131352876415027732954652562286177599166282830272785482438441717076881626662197168914618187830620644472665911209367500187521358798192904452273788484942810994795009996320264846025078939665146289367704770691077789934435444555401269619247917934120411915540052780192584102823339567575860063993810115635446219451488710156881573864435716816403850571789349673870554935039082854579473665478582410965799778605436865387028355823695161375326237815607637202775572653783620921244538715665088807277341686363939071678898379724750376719325651082049945522646017655450291341892356284941344612847167835322268115497136958980849214607909067886201495799139980574073210781556519314591512877279512828043660185479652124497890516415147403306385036436858840466082075374902842608035922487050702219276963061369970743398013074401036708702105256423192493622295298509133182780046081500107950985948277885347151174827292553603363504996320707857966051113770456558118617772833547541421926824407104226123856055882278363737298045476069203753338424930360001862275236336024047852121942897097086126290564176300475505309755826007397247219762410643539639145380103324636536104361559001899288615715957938885185186997457558222398515089992349664267853825624122778237587311468699889361440751614760832733085194467540646188413261167169263853673148529593482621559237730271525222507909123108506619121107312131139728054106019393124294990790312868199144192169604301826641863460580571823543104063268157852631952214198438940706177496174737469479060150152214040939409567971070675063359516452225543164504192634973076593296754429417967954614884480941398547011207902057441269895794658146733577454402315496914065082957956825921168529223383076414980583605095657017161619276290963844195775452376161706970071304150412350053607057976155534688267231591771932073760858548014744238996393153522117001320482224521688212330888619252936668314368333588964707731417873231939771411228943149973816559989471328663691687194750906410524090808546229376975049163898790147489618183764624606094488523112252234509882402320372694068267262626299890489697585260485215494198605978818160465325438644009194117203467285524994970378299122063585649370979228646936796070845669227920856722662906458426639802628118065398860309360071614705003248069675072419137607511589862585216967103644080077951176591017557980764382067635685136398987908827918395790745970387392691617634363156789817110428918879666223704863179192702733556076261413260)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37340551996411657495583,3050424500902124420003460686952,301058541002001273374516329,3179184777706134175467579647082,35274444571820121531499,37340191303813672117359,58490900147502390790198005455852807282,3723869934872273547238477407359,11374757671803362417099152322682755375787091079,3367308141019678125708655862926,114096776335,2436534410725430145578361463952,34076300279830657165962690926617787,3729330174547207362,18733987222525320927270656802742948008827692328,924976356483030000077992987179852485578137957569275179,6204251408000368999289225971242150796932142760632036992357,472846642586982,225993748123297664182642430146966594921,4269801720039974251,4558164054496519532,4486062439458415981,15165900697084577683212991300057834766845224306,757354908202952226587352639246071330420563221460657523,4209277832177764939280869238133,2476109802223759482598521218422,302259497341730100159817088,11419337388782780924555013006094598384135021967,2436534410725430138979679413648,2773168248785530329362929952231,22717170354137377332263135310554600,4053664119340869099,1393964741804221002479084519859043618006510,696978715322035523773821349377396588553714,115706865139,28485213716484782499316,3152895787706754550,13738620298054461313885115237059477290586088955,50825227534339388217537671221308635110937566622382386324088316,233348806928068209736590847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 579490966073720353285101216839449299582187364281233575102717664052746240346044682036566835313697459488110177839483569222273688687563326242221062526700917283572680521598902143023761478177168041466642644776331218988427370164557819208457948205399169221542127707420756624733415266059783196628565914271865511189411380742555900999720465038047159238166153164539843481574741475544201640163670832059173033957425125538159569895383036811699240567240364567452561288261746572386894225727292593310153747147885806945675241358629886131605789914139158178043064296629749208386716374325478193326640087221324653278961780019525658970027165792863081092739301089856762430532387975038416872171909723983738817995915795560100854551262326939902342751041469120302455685716553264349804282186975402396337544899530265866006019830057253084786821259570032324603376413323978762264620130993250750304211126126470983575285083107892428489075842601032630663098891059515030972711873431207914007758190990841117762249639646766210410035632670893046468128415450356325149858880535593147698325587691461997741883424977408964217722590139543274205549999506060502890207844684765775272516481332676872402360087092427040855419589317197521430618030275944722942859487092951043099464011761431404109241783789293273296679664857772338838330092822186082776393478491856327366752107300468747677614296277775522948785259051385856553856922161890542820902403610303932583196804319497304359439566885851279072806330289682077103609577954090733635123108722324054318839502803724690205220522616479845974787846247039579621840558063049051356222188700217332471324857347350107167002094792691567300070597228492323499097428011913891390255227849423848743707226699391049484948494626301586655350743796960042418826712031809740709351280118014660293067403690464117673515280494663312238519488968180781717756264143518206849586171259146225729683102317423115532524806677152424701015846997808358953840781436350859292908618891271900583459386550338323482266203519263890900180815547917515465851995349806705363188906503311854049883961699532917289431695828538755913031933279983183145904063723046965624762270614883434083086676230450472680735142203237935484585719854582998011434749645944576880544130456332742533863896171966004826699324782413089192072509767239896195144852942636524500521770222338676650072793769835288804659309491942809673832615152821261988244122427483847645706216782744945851781791738468511588067263740825070127142665497077831639868310847697645102669017110234776240097951985805871731374876935968025322429963659304006793096628316678240056575774312017511152958988103776518850443686301523724097803783690710943233178593755178332287317962175189915740221257616372003431344498781567481210196879139590031341578590058743569565012171204227637156497542408260356435780677650469847292437937625372637024026429200967573804768015667909934156628481204818829706346085966102676597966045022160529993305645303617692)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [691534195341860557127450378257168260015643,302259497341747719458072092,757354908202952205319542378082318434998121671556507246,512428528084593,2436527157022794370221465085564,163513948826715592325604758328233830017,2535609513438380744113234323091,35274372424054317786772,35274372443847674570389,4053593748449208057,416360263960996955640151948507820427548970843542008402310144108346,28558900526089675608296530587428667,5397422866262004092265109251983708565042505532,5709606073129982796475721409966271971029722943,85080409446566175637804836508893456192,4594223630059448130,421299992220591011485236829215256645261286884382084267614868514627,27747218134252147844933,265991427100954327112656711,308311653612226236653709128,19797890041791246993900453969012555,9500972287084772440599494899652845978140452686,3723995678507222218809292891988,2079954478262363281442927650645,3723877190198438995841274095446,261155133526670056931206999,3733781919438559667073520117592,9500471390110868836696876260580092529588217690,2535609513438380717723344643931,249914742197525363140272459833973417834,29856974738307892383735692444313451,162847711562510269136046826814946322305,221658145058593640961147347281169412528656331106305413974990095803270753069023,249914742197525364174461184811103692768,9220241552579888012408296987002358011946921197939130640363,627012767945090216726562652457304476706884149948382358504047290367]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3973397064884452475777220086291381173919789625012197712967037314668374547886441026928547687696641612426620580779251888155163456701190321512276624308739280515186904763740419722116669984673762348787600592089399870680959021315241148944980304228881738599954604170031806567474823251704406719617454117166057255119248113442476764721760393302714250788680240598556744840610267895140664424007753114384879063138128138811584936656437320141910839528284373539769309299089085810276413032226934664876946392874056801062791940699814164970530196197675683170707530303025674740948156195754683994743076182218950915420577132571990815066477422427906537931321204228651835323982971726637008847835885350524284393490118017553635492191535594245322533784165890310639592945824343372680236215334335455262474371526889829516506258353302573384850190304298846383650766142537993656628365312686656793053623785643903500278579293632677012390370655396025904483748642148015084167201342315495337142139146307669617516360229507221222644110553100269606142227826022431082820390559393065747257100226375017232800246070912069974761207100755318267829264879205103353808904283338477720138295275886847167280566300248056076893126120037404273172274850770601531454177303981511776641642249495957177127796679169739086096077306427204497671363856771684593818105476655829775432688060834378984863380305290081370186253128308772285800036819406577966884739625990385434069685379414343339497838806555325116736948026862655169580331545692090824872450274528346945592730750538936514542888776831424384823924855896272419121799211758435774973165646195809259489009840947134641952486642355930369554330745970314483949229867452800975608154633424757158495737141566968792264354491495561125022511445166209219753933568358971542708836956713862961896497427567112779760142207359721725114496218159775056301415761331451743439634293748807453059784719999047081338331197895899766262242453804866619457331477481121916166619640136903698282013944452453352200834139593709334389246076993620258442646506877827593051525224020781939969623072020443712885095329829536846940178275545148533712656608162014962589570641973669182401806029056075858714772274391666644563669424929300855674164387888345728450241670479885599623119371390890804230536960190493815134341437793220268311342397411102416447963923508157355484555606229908831267738475802762792547901449838339633498879626155501834876738832217363209431522772885700690038694795057178189920116637866936511144989700619866248045751979803370190186701329678490753383825844631310063849145033748419645986970595265228691154758972012751336997032350560084996722706775581085357908240624471780301475604483845569093556756344873227493354817558598552617380423704232734866747866346210354833845402235776067754294631317104002632554327321230172427697958288476904018470440283614352802408431296438344326714492711589586803204)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981374102783347463882910898697907349594,733405280515422001255148760090012262289143035599431863,3050424501049698372588841576633,3050428136091370625695794997531,811318243473650799548487119374744941144359,85080409446555289696609179166680164649,2864621454982064426,696981374021653717518251031100181190551883,2535609509748563508813944891724,4594166460012505421,85080734133502651802055275002784917839,89527011781582654008532555619194179619444469705201,14875226307609604745114690283408467189805924940912615077539287708105397542682383264254,5709649636584676159587264714924126945789225471]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 530889792720355044577697311996080341191454389619707490561727674969952199348896616466820176701516608390113464476427408997437987114077783453164160370143225052489912376450450551705736911156536763333010958242881640565369032398282788974002492126517898685223341895946725965612523041853044210713211678990391788400451749542306105719160730340430160401955220275178370638876646814765325604305277177206638401679187902161552073332943826806264778474714354394803846990147973480280043191237050106782048068212381871750376468727259927094294783412441248868213619790006376237806339702431169760148287873239449261657024949703410693102017234610870968286299763574721387002738073169559168037332581011951017365125475867525959267806319683015378671552348003296210076135440498541500099170338270016244433236483575661711353759545205892696236356431908584665276056492994537401336655465667162896532017948159655953523647895281106702964772673638567080771717145176487846644901002798269109985987698745470792205861091306140533009313038228094389120974860056534532346995428406953547157331017396153257613124163425966671343845312318476233878457089030211144638746462883971878871696246918924982545271756561187015322017191396456682674623702997668009020799593760380696981201778664203987315185450008453258920357935893714451380539938192385891405936961789719557856699180908758668499328105712873773068987731315178861641994196163507391859055752554645183149036106104051281734958794453370811868073330786538525490998868632377551952532196502649565737590249124512911580589539000259631735176558020964237145149691777859476644522310322946750530605775376316646732794358678456642467397427675279143227942503914969456684977024174526595822559196285748415977550982136674135975973969037631594715504439366609804885132596437033919320713955752027908963027176540323077111649960865856650611406690598266908903305254677143648065688420023399200411377176403259017212414585052736590932047771297989840623729229298401331245373629777336090353391182917632976043978137582989956561352384446064235116149771530358861982998688182180502310872105652821674166891250780150270842451422661090297035907560216516492148061438070799217802724064394849444521550802041509210064134765531940246664925965104780685826247272275472466175053224848693423345271947062822884313285984670294458415677442646702456873637096245701880118567576676459299861247693958766918866172022616836870784833669493652024950623113193600624350470487336243329466915728747734256570907934041698062567744608813524339704215702811546683412896169868549795152686553193677584354432224177559519629336020474619094588856241634858059745240878504786196336190047369446636002255586637516252738982830737327167132941314593648243510762489562774374102219391961495068437219443358794589761097531629303634628630193039612703949180957476921113496599424669324668)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [85080409327713050205361769213288131073,2535609513438380735317409573381,169497097707537227839052557058704058955,265995560126508718927522488,295012731618618159744035574,11374757663827587932588897824515811162559818493,2535607095586705459666366147327,3377255186353266526451082472195,19473341764272217500552294321597188,2535609513881156660471224085258,305891440393341992135469842,763347065094763380490027642516308538598684722001783802,631625224633337783838457141342288332073980,27586533274253187381373096031824893,3723878398533872664346716023806,2535592586705334046724021595135]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 289027183712287758337866883253030386118463362216582593706130212433897396976057468963070360186336186933854921542661812116859073594180078170413210228326347765824726300741235827241934655805599517305551584747750018548895559854512306492369016424536401831530452335603331269221850082551116529342214006570887951748269623638394895677303165579157107296028432830721646832912946366654203002977958749403069713300415310513081242334319676246655862568878507994157468003000786920160911095983682135052911038141772223057701580216371376970149900843534114972335215052311754111259912625291752834911069848539125841473125119550383835457278173607955253569509957294704271932852080008825086709479512555011401030367028651104243601271235596165751030222045771703914658681181424330697144684632837839558824732022342063762030537825054432779258786120289147861988675824886007781296021613274439821771165122879466613478742663967981487318213681081692326024458766740046107259038052024393759486062587839595530682195494626244719704230560986551218422743683282538097471488889204826093233792615640957373884487627647784554620870228261554289944602201162986043699992579177805788446970229080139928153224853554983951635380729918462285009397855396635020285717663335716216018979519797011531707291948593409888535899559616791843899462028010573562129635115762462364143849537212606085820944861498544345132019908175278170180789112919820667966051750745914343815883224331815648121417119963665267281989338910494990076787642732130109674150682460972766043880021991135695180650275119741908881878801252750561618941053429134151725002209964194510646815332623925220850876252537697592753360682448631235054396296402291843500332866886640593055736498683349660832572660310902453646757787703854922068924961108635530779091764143563917935342139393146412172927979074152314850707363698181581826439799848022455102639185477065874293420237360017356901458386051483703557285072766549921834689611116952498998754941790044226294025173337780462578716577787826650018726142498869016711185365556522669346156943598929346036036137636543092885622634688291973148715939242144472932563193754672051473465555938024745016842598030749723248181871644226496701149507634691338888203391248436830288656978711573455021639073613322035985378158252885318438039973803536502849353827125793992260265511247007807102060596110031302510039314975529013763070585166741994079740948076418742268524456669511487503912666501812309958771827426720156131240468473336829274065114197379771047570212252327937048653135050853164366026947416989657405404945520259279738749649379599122820842787940610926149792678397044445669101042241542026282586713001874824177236249226864742637724129528539866896704954013668662059019187757320913674034885510398483647029352025038499312209166980182903057357330122121933762015820157258513794846440101980538959300460723869641)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309520579431803472500272128,37635916076618324093956,37635916048028336598023,3260969004756773897,37635663806857926159391,37635807867068273142816,11374757663827587932588897824425703985102892144,36011359356102146698361,2228553225847157128276899802234,421300393807925632531091691847070609791118565117006469572491390132,261158970827684766871891127,2228553225847193157073919126713,1225160092468410973509402073940421060766909,231612340889211071657205602231156837460604081022764433578024817826282097519845,261154690570570116933528807,252570844993723508733944868938359680234,138854074753141507656866020903814147242017778773233,1897341155363966024771412013282794036785196201161703302204765924065173487361633542,4594166460012506389,20771713103860527412232160318303513,83086567334034467470276515978724125980,20771713135295107641551540827729184,16771837385879624552580341709830894660703005985,1529994602086104729265390968916284338384167,93547479394388467022459631552115124527506373225800,85080409327709419738482046385229802825,49017127980445708872144490754531232395122774853926602871844172,14719695173834183784169249530232242006584405449,16816155845763527565027315323481456398024191438,275160580959274943604685319674408873437,22828256851946782815527547550288067397470450790105671231043860954577796542348508179946,51226667806268691787405582084147459260064233491651915793477106,421300393807925632530913264030308762001984437326616095581308104189,5069032781183353567853320637281873746017337329276041873736356886162943]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 110806266526494476191395915521179176132480699840003580161702041569279377180706087326093586688002990437396129356386971068674145963237061773247931341647605771951653796084983239978996507411978272558549447064053089804208531466526130607839344808499453435916603241860071761605843122662641623194488668884354389683547127833591378049680708081705272950822284883272061417786183334502122653805634594440731705031626911119819027321430803758568600478997716423761341982776944993441877160342679623434801309994299776303789570894295842065107944987578746864219614237742999206745692108072037615618462590572614744343965491724753632758359441763543284729860837290522217946566765205802438483646376204639462023201738477486711417807401829243925333051717966496252404704768678957455106855992675006702713540097285618146579062635287314442844243314408116792613199546505268068300383091702585543726521604794857333756159978940300859836062276249791150601323458672794956985708851250103736700898835913588084630411030899488993474249303645906668647588708829200279982800819751927874661706011120363757250087144124188028151704949591944499324535365512199139518167327026949131167133492431404994738915888489301223690701229994517301088619617538034085483090953319618995522970928989238799708755321821946868853065335652717645988740774433423007006742245198721915742547723870454386795822472592257774322130438464233076008477580755490800983414647675508129010549347780828381302712228033263185438709127019288692068613328840942260602024076886886562875535713353888502224771470817149666752385284261556070822869978245966280167434410216320279832832302595220446356036824631653757153152023003673450917493162750798001705174806253592595996070856415287971803009422830307375465341108545718837030526787301154332708868258678225126146315140576251433623887261448792320453284677943105841679559628459679989057326416677454073802564571854385935018348954379939108092595196389225323043097013284813893491238762378855167294219391211517068492749389265134670123981713344679744736874876435093127703400038167723740044388995103398423179193068613186345530883265328465404467224972649104565270403368103071143441769620978971988732269212273976969184098212934691107746328686947787799851182678415336406144872656478253920800461125538239235286070980125513983420029493626417394102006994297846941796357097702552747007313819385048375216139065102250281382574060532909702891067213881051405839549777032313423110580426124375543578208582351282241714586338861115416148391506755338607652232738264984950318333126716851835910220230665212587303312103866974912496547693008648471575771118168093258576468122450755269792138984337758320178240071050427772263172204367560407443598698783843439723341679220365716784968507615868630378045997102809704592936146023269646653698157771598391803688420719997988669902187031064972815203783836136685765082479531389845377925248)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [421300393807925632531270097731556734912310670474953344998569324142,308313129117545159704915573,20771713103860527412232169717476985,20771713129248412454085742837116539,28162468529840539347885588809065448796784732144430392636682391117837545138,2525686645587860659281306332853,2525686645587860679074663116470,28272990799936128976519798273348498681170170820395918462244038513233669830,308311358410295443220344695,27585225991437814761618774327340921,170161873994446093104884662605880504190,291385658885750723197677460,4594166460012507030,1897368296564417107248172090387835613316493170507959779145417166125561827434082303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 22423449095267161074486859580678410770964111247553692305763864913844063557342904034203485499389514694063270953266674721341785121930888127933241051881233255001846918597203569764087782542773439976557197825517075496778103076726354727640355117405367644787356087260044774488306469716044021164555609298963815700385069019668116450908921190324248339468888631111031534396523430224237771613950320623682464096341049550539971593536061855836947935309062981335036216633555156395205071829365767114281219133255051126496991076378545288063520005633075335053922016591064108135792046698440549092733822567691890142940283428553411148582538603643686968253793597825558205968955207970215647200813630055506338821731825659772021647733452222323054852940235087039785100052600148241914105071679152683665680304013317409331262041869135594796060885308050346265707209031006997458712201858194667772347075423207821708302504162513571317395190580187771201636237422810584049382122013152673438361093082185606981193459978830537244080316338802612337430098976530642931221829117613940134342033906089018414225050121868156669768943227332603291173670050368013756224363986078045502938939095844862486287303985290732981617774620586847197975049067987962908800183675298242141600204733038045500938307919042665917667296858180955477114260894776485540489003167463599858375928894408024733843917348147470028370974557292247293813834093333246418905031470757674595099330735572339006928170962590456929443307084603593817910830710230783814269013897253326436173508183070800031030757546823509275971406315425609304808889815771214171291059702362955506811715880176784292536720989817924387766186380705468105999404964837476627560149649115790459392549546007339990718219130468409875908020617559284386017504669858906319923088813546796493452994093726676194395267810667329984472423720224824024451660945482220309659237955756677445766823500799990639479910864477861430194932662613012799932695659464968370657684715941542096031991819020206781171018082549195365007665679283414151956375397419381675873718257870096586824889613955872750050718787856649204999525912326334563715651731858653250884691348937907020390660386029601276187497797607751493839879135410404064908647448209360444708459905739563890949217398752636976914298332980836296242708167623451878125059088678001960289639339030572446668460438148947394357483247147866398530933405963462001444328897972197056366164659292547704658211403440726520469253851787792006189677617556557250549873890297883087484765726032658164491604653108312116745391224899620487825575855230465708157659694967831520884489392978757681834305859107771364690988176838731647932581548731414225684115914854680659421099208669308275855668361074248601027192460897491632817328760194988269335336039945533946440403101609773064855610995795818900928136660993379574102993931172)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [35569538438201992589316,37635880019229707382808,2810521070353428505,5709671415985387214280922161650049456648630308,3333000207026237478,295011697790203145453449258,20771713126829232270789476226215983,3763492480381300689676313407539,4594197233455870043,20771713134087657903736380098130035,309522645683371894986715268,3763624253738522689202814824581,162181069709958823165982806009686143111,2416724947079145512409830961297,421300393807925632531269558724287532145784544489575173077722378387,11419370059213399892184681947863272733923815581,295011108016880720856887458,2476175089826243235139169104036,295010370147117771401081003,2535609512847940792173610348718,250569863037253999955964889059222499503,3773381483992360453135567302881,421300393807925632531270075953485251972249008818978469365403791712,4594166460012507497,3405132584229155193,421300393807925632531270114065110347117356916716934501723443474850,231612340929682258053061658281602557059196000967759099196477820661954072981953,1125515574459775812213600940895481980455807484165894603,3333061792829813196,6277865079894995139247287602764854073019141612483558126041,15543241085455704956065231442319945672953263792704877767636438999187453416212368110079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1309690467794232548877292574362307949550413784437845362837019749698394832281974972512778919942495333497657439356170892870451120902934096926070215127001740001923056021100421332140984004626633540626241693251926775426931813767666767896654375563481345098381115774915828139080643621024729694422815498513355732028020889728213365040112803566764925818434842061333450296256593610455899926077601692357211549794074039761368639024451611907840919329786336824327342448474912889254545487386815976349642009514898488750540597175511453565071521078985681505160481997333072276251556542788723406693348581132972509872293225296153734778846793691237160586831316007882090758507625586949015636459295372736724027251312657471481620938840463956164300577266429225688927168882557890184413937904610101822563812381765007505160991505513108819594255796289884686839642476734883915498337775996286318811076431121959658505719020013831783124285385888643387371024588444077032378538625130146770891077681503428727208905919222108706602676666734183034079815778437824351856808874427833435187559542047015243022208916070026324626557854398543586371164830969962745755234222454504431302324384805079345011668634485449792094407857802048973871973186268778089529282617271962032886082722980553749158911746924932400318967310501498916876993380238364615194228932800441407411613767662819439373930375022774641364293597998646822725990713424151959105185678840844639925469177577601073006632345978982001552433313827021132658628057131840133160886600679540789150189674231399639053295751610203885415089322707683442640800498109732822337703316812274669684904375222674095871929785242633400020542996302325245927517185640830072366709509190138524783301293955262650699761989564121945400199286138823680835839347894218663138239756285113870488367257345375339887279565570064744620957304493443758903301437807772999984677204754247507930865035436596689090456035176820847005932942723064757899668255604821064404940134891163575825190254097712243213947338482241804119024021969888777636646784048666373395512752992847630779806961973328678354042278865424635268227311139657974459460164310094421996371438219750750978885905535359225445816280716573294095752070668053624689210262694183217681308279008723487272530044318319955637015560933374343774644525273147632082123076994294400764519122329351562248724130500762378707732498153002740472886545349832489333124870940075314015254875645362808970834020620935153816815609364489669987114318446018047057721598897845907550816544430294233563214148456063344685467259304884098286460840171417130244113491068749277780448378085969973189959858150497907811405129330018539453073091816171360451498443803256699690875292722280664156320642301178716092593546348341153417154334464049007152360415998550902142871530333881180498989282970049704559451772747469012752060388545824687238414347032990457335435059243955836596190146528318698991002237661051032718950180)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51428270728506546939852227762768593928587870563726826322440759,37635699906023689302585,225978171401102459143261777304692011578,28883300214535773545686455465161276,1137490388571315917745805659114979001291262270352568895,275160580959274942571667651546674278977,3367337157157936372267916505668,309521760077484973330575944,6277865072220862521755482696436964256736529312258858594889,374539887879742620762053688683005110318439056097971796320641702723779740217938,673538885071468220550613410496124794393361114301117012,26505739321147592126867873604865348847884872117577695268727384041853465205,696981374021653712680776631060793294467729,149555675350167168498813302998485611158,295012141214655439283827351,2416739460829880724130621469337,2416677796463207175065404617386,252568654493521373645191966818897375923,26713858069393739002550,71516589888515712203701161196498006559465192470927030321427133,696981374021653712680776631060791145673407,1239249994932720803746507193856525703910140692605350659,696981374021574484518262312653613795390216,327693661156105,2179001774795802811204803113740,419651474213021232288528336733266878637227100719857266420850537257,308309292032646025866490681,343797080735246571212754625324793256145531504260269654064771101575216338744143,21842746550680366232404,16950417572040057576789806998971249504626455390,252571899154132694743625041960933307242,3621195402294604651,29664832630043372532590,33797804233620110848879,1239249993326865679026268544017819230538438750105088885,141579090559563139274870355720207610755,15482362219429411306768719722192734385714900264052254672385516220308846110666379408294,3083079289692061665490003034584058321457461887596591956092495935929618824962683898,30506011840789780536712618435163131,46773628245200134217296082986516510436688130094079]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 482845223298335183819541785212515479666279934041842642450535937021246002878138787461140854368525097085272961619120385998344097635282070340632999597319634583321838434145327585547317008477335001831546216442885611709266265583813828384863569407048228087566563460485720804542434653547737000746365911329278467541220706372236902741866523707320382638676845410485921542878570031996176497964304868058308838312543672369577633472324490350457770260333343434642419163944198613853769902893044261566572305441352966816885246940061014561264722117034034848392743203814827580931564413506466201260272885920200296949237012283224514957609239592040550869444137399742456591184523652670330687142840519920700626880641542409726948970477643304464165139659874152258474365687756561567298567864374699326589323800376502996079848884614886279401031656820156002812592342804207567171225849534219447938433208650163185726540940386367885121248061113912961448454362212969354089873515447931162343688920573613624176448828594631519788155154365538187673390820789509022685424883561737742492694445915103597231726097361440508206886041416423929868882414615520220917099697795118821105333251952297618956789612091182892453265031811116041474286502745865896155141423019852217937330020702147897079492099993322518151641382933195549696183760948926024960161014768179869801435959983732644458696790488844154162396631307729823239819220599403908448062121235172112800355141820014032867494415064616600877445696016055340908366031041873131354868332823502395921296140976511701222591957994390575114729302189624517459773641374572480926261706532668312687043404720952031632737138384063092415144696232092093302054158849640916180240241354074040935888883520724338217042529550272918963438273232867084418616584140031836191459399892439674016173608042281764827771279967011118481493337621518913914440761861168075624228255104319425589712658011250990414748873363112915973904354082933638311508702855012997277296781902407171970312225711605386419835588764382960942311513240406833903974340762633651785394766200920982712971273850463936839643094991380847808357512735545958981741197955207089757841552273585134804794376006655847437958424808606751608612034265560371383133043393142339666076253977875137901190346287501159505287484475109134748354302210180410234474904529852605648818387919582474973125557837036887353088873333321934470612264296085574516715577737753046781181629849598353884740248780128007415407165040241303671846642755932951805167120381948634569981930021766562737282480592059972003366255476791825908498720594467644172712873275345060487565980808118358363390775842002000191107312242022029424820221045571840597450405057141351182451589268751526826797915108985402044998452335893385934707999847759161228471467663034524263803693850297469773558535536004940456393971805698858164913813603527476911066160570735727972813060125558566373891536186247204912111759309686611249208626)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [327668424520792,261151591571659518334743648,265991279761195515935077505,265991279527001735822718082,17850105204286952136353837123187844,1889930461431921924915269656793472656809628908516573666423364336800294429369218206,169495880515330683609313323183099524260,419651474213021232288528440179106422602519993585737925678386820463,295010369138117904313529730,538787542873476,419651474213021232288528810406321632583568241737310811442200884643,126831875603866028905035823228207607821463739367387474644160830969662419327538646663738865,1719484506074592505001042809605698026274033567836180727999132249550772490465621503]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 206871626581730819309688063828581227314610060978862005994849547640203074467381821929136144103057820063305500672516483935435268385948598298709124708975041797800263523748517218674514297321847249025974410006932488505869994763822653819069639737518150759615497675950025719738131996159549992846709269536302058388194176880517018226274495399149785685964458747428964989430375486434466055715039397741629759341039397556173409857905800352660856124627495871084822761746346609015069573133782269207731935164573894953438362781369144925561913594388831250330563029133410800747379386802516830077504237637695697179335930010538420402992563632216745849511098525385142196411802717782507071439492627506777629731723449225420181353790665050127433213082550420065485144394576501800923583040826159527818101382855635247350741531194829344084871227005130863835932215214838252320583533555137659856793412433616364317317410153507394228526244980729289796558855696531432339880772655479307978334572049046308106987263795416957212659417482374484110663116618443737650814172122350442446671800148218552655762515810406003639933766330830581353944618497610620793154799504496943487015257532676836490807739011647791361144664066406312722767195476328776485855405519798082474952602586264303546667714915247664175358189704081976692352818838401679344768060341994540285048072871729340180853408208044299418192825466665106668422357017886394321986274162909619892408822303122699721529192979159253335427963650426961496336271630257798096304561457946996019725973143068514886185245247249708605028425409210593096756941509121642940869834935631664106956306152929262000998363730232534888167277704241317901529363509081086837896635749855640950529091327353911209135988886326876430446695518925211705639390314100446493989722867834545718156847188907290765396126781764582133958908067980930003848730618682656370917836647807432895370233740671194959911420865432051465324608044379011416773828901255927048533420920429506159473167907588066013149596501414911100221678883406473789456937051549988387428443684380962834138248213810839844118670263088532878916634664506171657502891617851673700043662228848445785435366742082369716630398217814591210281708797605214729886197083749284303614150343307706424525585444945646331503311949940848190279136957441627014329443125600349318037241535888401114642746924071584627625598230926008143237077429636426179202290011193128581895376627625934902349957302127339957452624303417863515219208072836601081268412530278127928943607904294011590009624465240884450586560056847649335833827879920534903453450581790910289040881478558617859002558073335075246410063871062441495141230454138078863721347994122040558405709827070182622424131590202958788361067657562372169935353160842132978700440580247554591376770395133295439109489989014515812942212)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51226986598269193394595738913060805270339279401398545102059023,220755175847961727740733964694410057280882640931036515244844469640426854725168,51226986577313816472531370562664124946052723502409360997791351,9318336232972651068844007160698746324367480808822454236822,2525685437252084528058115995294,20690543876752105810274801710053024,3050424501049752422387882276791,299847991454552811915327416,265987294813891301225674681,51226986577313816472487814419698244822729411552658094666725351,2069037098021378679838680594260784024795118,18466018935978713276849992267578224481392441337,85080734133488141592878647091749599227,152368147409306767903159833921938314739556752734207]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2105886263263968125546181451273979813432757745656826714018583719852107185300085370228678014877766819000040792906138504633606119826025258857087618814137167693960536918418776307163800847728796457996086289616757424834421343118248159633288105853848668024226735211159839001590049145262218023597541893977700200972489720652910541895324287124358155979939027583416860507021309479692940911652675015873879042669494726701883563710533545059539982039123274255999008832026720177028788183935817377122756688933869108596205457983159128690305722677672924227537029286492640351227572715725533780511717462326125595482547553089811021432794631518888639831861194232683385978982393985252791049948137453845340477929924106668666541960124224553628674932339330859671598314808278958651857598810187564626365857323948101560355504846045743688550276631354664298505358449335658516193911487544744616643933321026917156190414988852526755056484922197624426163892938397866314010563671572993462088981320226342784538310767245374445589522303425794337437640368516725537684555581898748250379262755678683656226768082949054084213412228839448386320136313596648162794479988948907159132201598909793699339824912830500785512535519536326011171723129614744999712126559285161612494350022845160528378762978808585012179235859045814393581809528008354190963985541850334002020916171339151734558846287404994687611490835681070858802017666377358317050458088060965832574239937859852793106079524495020744420186855118948789593127749369908738131535730878175922769551764480903822426087135203311912619920400524693494480541456498259227193485479517681604561260168002664442784188589993135939464790455195049799707775084088116158655496665314616739550224978020094709184093329623107161525888781287214204763421205546501771374560185890047822207771539935219049134331733138391382521516097478972000981246831635964041182848465336178450980862437563198975110388036723709128030876643484462182185711659047528252941639367664952401016631331269258456244339681872687389349069589170308638482419080932454072341676775484062512376279531662579713322375865910578194228782418400178040473877195607567377251670607217085817916085186550236279808086348869461622761586018643521844649323379472072378068209892271246246359440632518187625275427881452969064067337389130943924948463768125968099886607565494233208029921654244625163183140523281495604242655382296542821307997460625766005470566514253964732236095601249554807011085384905801766318076521131065369481283764246610379197881995912225762220027432140403637469315634649384380190764159141987007625960917957542656811234368347173662791425171098470974297618211162773529936226134800362645826530974379789942643704776928226803239491497585888159140445212909751384085589428437640031672116523680668137871563991237972714863722024179217081365499158910917)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [297428516934256610372696129,6253294259926002987305748964511423459689017145356504709326,125340634514061352133636561240756930075297311159121258825311259321068428499429048617187585,3437763482783196941642962157653887105538739624973860470377727501187427,10201053656837537999152851085941755766800501465048880167299,2047343430893508856515712272018072604031366,34831632655246777530760,3405101791461587338,18466193160548954174859596292389381954543204756,332092512811413,433248119994774,51226667803275540627497780205763630306972360898603057995495835,28162360658788279819685404472397947247128287236309548145700849773474920870,78928046945352073159043119257038557419595046599088,205914891349473030397554721244262322075178225556129379183050729648517241399965218744220159]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 70094482748698989391069601925213405185100898421502912016859760650852989151683782529081243892138577296043282644146106516089994485528897390728411721500185563023942568192243011708353840171180414115452275574539811301191767040863662332809911539324193796353012148877367841446615785133914964516936785714750977996251270256465945181710699769803064656719501817815433912621027328308710151170888963787591447126048838602299381244622338608207740457192163460555915310604663791724656396779009929594511303513741554437618050319250064208095589793391759579010903940507933895986892878419076014777693894679148445972491181401261971002344271275980905362797118680622566643212461287953671500851802823509632099721048312933338117395910210357220293402645301523536638464400397540599247528423617566000408701570248297669579581986550182492454133387619512584475561664163125348420980984596163565585731748078194946091674400919173062059241883097597460128894460376315944197896691420540410563494386026554926703234125920073815178947624469021695142970721598274195233219920862393161938589031995068950805164499277745906940979046051042701575586226960258300564353353381597201080475581695794623997510936388323353166079678559496060790346007380323696654649041050456141330017629613881107178647637314062943119017424224557308956701579321980028834247685978553399137361784625112652194791334521667688087343189592926332751850410031716566765260960042916079256456441167848017803145402917286521493483663827387088704813763004690930556039303138725543621627718223863667547839033943433093246933348091894671899505643890153822767817479897773069127940323176336462773787388873733619209355714645279285643497924839734877899683976485377128213250256104858168470152557609277710510732417334181422280299876596457318701993827716522692324301415204516858015664275039425034130693056659301532577494639935107326482618792734184232618544130247209283115754506961448835669110505347050698169428907457520523048925708744453867517435743349538792980715271247318231217009681254141380197729914866561546102822720684727569723350797811004424906826235363116435204986195803664723283663018586299037302869258070175588743195193674254187753455618629031223030964753302373966450354316098777731948614544388771430031913259401768755071157176757701217638413953916459683829587299472399218501424721037621566222495816777581472038726626191080252209164482806274722937406930208156134766256428900197848453578703912192988112457961667334666251338265299507148634196598235721850267145719839782449095967053106107980679596057194393491072242297963715589212787751328407231004319878910301843220913204373410110457240517959225629553007693706510821744853364266511280092952065620331004425793144819240679908406576176973063914207720469452416043152349092049544488116459874398903682589582571476349)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6253255347079533642682826061851831180474548051238564837941,37192617700917553019482,10385792154261403776670171677899368,19797969280835569518417393873238635,763336834181757919693273229297840634173867794824084200,295011698258590702987819753,3723878398533872701730648799993,2416724952245188607386301283108,3437789811860597550020850246670898346394015546223746815423734683712443,35569466310229545761724,51226667791301819207424465134214343348302966326362451806174204,6253255347810462997978294663579175852514720001757572152319]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 852291986969084561412551569852748415297578837826498443556976503602268221660045702445069790360554059105619558229554900569757427660614532073376898364278914268750892334839631920586820573574965330131709368507277805873460187545440076406891156691290474026357065323469909076505987597472121841745940010767219203272696077850291253391960034361694820666129006654925474855663219637994779427897362446893669319212003527768255970151586283410214858949171717659050261439211720621825421795770896733382302866556494120258949354945366890300512163016161605182615080249253176929891059173290634413405749003569229998036000959508689290313091613633575802793838071082543354320808097548505803942739427018544667784840347327517410097339873704082636245609383107177164494423805462943319136039440604827996752527668465281202278900769836845315594844043676760118741469002373600438070765881321454272408036073654243610916681537604308024907729214385801132834131060262019891488607060912310583298708856127206302220620569556882517817078995991798035355751059571955885677661671237317835096601514327813945751160315968527043188131812905530774852739620558782375177625515822933090480886555564292080431493736923362824455377108788860306961996938626370178450706100357827497441729882324769385841817428596770963091687686105354712269844869081461886777062531188580220352592376763232225747842147753551269090677871349084522578578934880471154042088904900606468729621878912749901878328543433627880273113476204901002723725660796682636954411692438326611833590744593333696858456275533755790514301071823665906974352893573771119931514359032327546413188071380826078347437882589373034775663568463109796142633183992402626856365812893199693938080884075708651175430338107992490213335568815333029814589403079405962314212488911232649928105608809525850988091242994398061489661441195144098165483476843334038193842045983076399564498097685124204840703064977651105096289155581652899432906573579486613397832503200628780201156752163855619545332164494633127333173036324494082018471327628827662611966591912384090816228097255774128593964628027894998852420891256790853479843429737239412980028853077518672080606986441481626186967508128277479489605904976650128625911352833755706606051196325482733596890456212613372159277677020170057646401438038813300410628546263095576610341685335660705168280372034403916488508171129327469218352615321831062842433474038239301607599686600769448655277116197000016179912797087122504188003805687253537287167180733895385902008561066097590156402919901030047997418447323062609512640089924745257584474792187238952897566189197105883869775434358341510583792651024363146999004964505985477735451489224519073683335559977012774161673682184663035314161681241027492226186420199844056239985112560535087156815260804629825462079169848684240690196609633033827331475820)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6253255345617897814319963137723202639055075098924908198981,51226667803275540538207687125709377494182863908507079309442130,30506893262560675186602127021325395,30506893262560675186564740404755541,1181545458683631829659652038791913268493398,35434118231,464029343235160,464016995138649,36011575443127452580956,295006827147071980487457886,3909313615108521057,3909335605877947492,3909313611885722727,295010368921859365391842410,3909388382436473965,3909388382434507888,3909388385120894067,481642735680628,3909335605878340727,4017421996933463162,2720464469087763581,543190959209599,3909313615106948225,3909335605876374660,3549128999011892358,3693384937729834119,3549129003306859657,30108635386924524420236,3549129003307252878,3693384928871464080,48598676320381411998338701348762647218820802329747,538792912632981,538787543923863,464029343169688,538793987554457,4197618765568031900,2416732202847744535641564789919,4197618765567114402,3332927621004278947,3333035391398329509,3909388381899209894,3909388382436080808,3909388378676411562,32469800785501563272363,295010370038993982719671468,295010370147111172987042989,261158675986180504375540910,309521317409705596817259695,538793986899121,3549056431244459188,4269685152475921591,538792913157305,4269863279803907259,4269929250501573821,4269685155698982080,4197601170159844547,19797929617176841428231210399317190,4197618762345888969,253900693057180352771144906,3404994012745972941,3404994012746497232,551988125056210,309521021829217316309449941,309521021829358071515528406,393660598140119,2792522055609629913,2792522055609695452,3404848873453010142,3404848875600493793,3404994012746759395,26861179837989486640359,2792563859868564712,2720464469087960298,2720363298985622765,280499716879306876570189041,297428516934245598341315826,2900529274313129205,2900384138241260792,2900529274312998139,2900659049165962492,4017487970315484415,2792522048093437186,3441091004450422019,4017551756753845508,2720464454055378183,2792359320372526346,3441027207811513611,4629977527156751630,4629977527157013776,4629977526083009811,4629977526082485526,4629977527156227353,4629977523935001883,4017487967631129885,543192569822494,543192570936607,551988661927201,543220756856098,222465965343991384744148259,261155133346521670568656164,261155133526670053709987109,295005647204031185825709350,295005647204097173703245095,27747218096864454393128,295005056800169633320156457,37783111678449780800810,309521317409705588227325227,20771604159083880686265386021043502,309517479982482315373722927,309521907705524752689806640,309521907705524744099872049,309517775202462693835423026,309517775202445088764476723,309517775130387494726548788,37783219778036588035381,309521907741557939702283574,20771663611648759644268030440979768,309521907741557948292218169,3404994008987876668,4269898481625087293,3405062204747038014,3981597727599246655,4630186451814726976,3404994011135360322,3404994011135884612,228505427822304283288059209,3404835679313476940,3404848875601018190,265987294922175630145371471,265991427100947726281358672,212794558642941571084336465,265991427100947728428842322,251482546378114711788469587,268409573888082164520533332,268409573888073368427511125,262354761052225871796813146,34831632582670418066779,19797929663126354065530604550765917,30108635455098540703071,267204780931709796950392162,267204780931648221076176229,30108635455098540309863,552017923554664,552013628587369,552013628652906,4630252431102328171,552017923620204,552017921391981,285334240503034159461449070,4269929250501967215,4269929250499738993,4269929247280348531,516831403195764,4305958048057802102,4233759698275679607,4269929244057288057,295012584026615990945004922,4269658764196855165,4630221644776750462,4269863279804300672,4269685155697147266,4269845698623716739,4269863279802072453,4269911669321383302,4269788524017237383,4269924866682535304,4269788517574786441,4269775323435253130,286549955228758911361662349,4269828108046450062,3188794838594633105,2540322667446680978,2540322671741648276,2179001769039697793960267758999,2468265085219913113,3765255598414249372,3765220414042160542,1584734938414475596268090965409,2900529274312736164,3765255604856700327,2139341748600321390945778548139,2900384138240998830,24794892297952102759856,24795396701117885103538,24795396632935279279541,223678138114639618760293816,214005550966207424289488315,223678138114762767283830206,223678138114762767284747713,281713661005989285024939460,280502669871779273676963269,251482546053851139497541062,251482546378114710714727879,280502669871783671723474376,2540322671742041545,3693261792426212810,3693261768534932940,30107626648766975491534,2540126954376936913,280502669871783687829601746,280502669691635288582143443,280501489100014571170840020,268413411711666180753931733,297427631382417280946879958,297428516934219210062249431,297428516826132819005357528,481642737188313,3981663682461056475,3981663689977642461,3981663682459221471,3981663689977249249,3981663689975414243,3945494130235162085,3945494157615644135,3945494157615578601,481642735615466,4017692487531314668,4017692479478250990,4017692476793896432,268409573888082166668017137,302259497161586142177213938,285332469507516692287602163,227304030166014491901705716,281713661005971689616752119,281713661005989285024022010,4143764709392563707,4215875087505735164,4143764709393022461,3134881389465746943]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 761027587498304308078384620776674527751179625916452811755108289199913378621966220023349277642038006202570793596453194019064718008813938972114637947964761132880119309378582813930089596095692547812907824606198582285741430292501199122301898233478756388958440448068270829723783796040845124648051282406468656631114769185182938371397812351234845990903711562449226955419089121405059411710421771038836021018899552841794226771066361976874119700455630903396140890572678272467380328669352393223396107408316506224129800009103863527742562670939928852615467381944838895929234686450207264417091926142848124209888129411001715406237686909164178356366068223810086212244634213422716138678696839149060864423724962717203166294368841923753918384849992045648018604026241972010445872006943511430162960387622123383909599391143044217623232245811430275628081199701967225043704577680313974837038698862075177587327362417875078782775174282180306401893466510399700325706372671230333358944545253783241054999297050146128399624042919132922651008227642380963521688835419849093566943645849071652947245293990023148277668668335054456960280296241321490547967965948354283507131284677748896423697835926225187389948574034720729432856142465342802028703152876960398262517214335661828358624021370677280336141794084704995738343372797205543954082375217448429693197545999554025502426833778276837944826559634414941127123785203561910379191704374073780703278272022480029074877480192405633285183839447454660536541958568054018769838776262222594028164122715651359885582681666202012391162338457923087252050098668562077839053507890037499242826254788725913397097530426734174911816763728825366761585598076332785659226681323926252896941261952220364138661059683204844210333203441337045769342830039245587734348274126874860063419291809648066241063693681825429505847399343330199290550278464094231613665093422198179382687201467237780698191125182101184039262427755719741916974452513175377475999349207588324205952324096762019625371283132211865046267401956173791236771129038582303333274472495856514153033322781391844727845151785396322465732987694797792031184658611554074869927331775644982878770628381392883162830291530034978866250295995133881136176185217479891770757802629803206027881549227249071557283061279124937885464134053554835395656325335241186580005072884355817715366521421469911006898202408330176567491256812522000830151777539688941849949601667615332284291278331500439360424385078625968284060042009374144294114890627488691567719312295212036843114081559601587193470853136190870348667548149341769516647316055411643477848653081204654320217922716431458484646973445017758090728110902692548879752949090682278706913097154142825619490329684246654308462830346121966204534138651196095870243413953685027719752286064140597544470476336651534990013242866648316756127676848861324387882478940288636519461156559558786250645052930404607909085795858262327498392754487694288715383240870692719772981584053586920728375314912852344138469338765159427908699363090638387029964613445946591924368896662547345059326354011924913095130204392540622327068833097470366214633774165458527749400279315956485583900048463409252975656365862435799859463798644546884389895750400441342947267675286589232542408287897620409893249961680467724947540447873823976204543010450511036315204561132825032453597918275245944739816561560810879843225040083124799613072710093026413598096463591223589494598961001821257548951641660152561866004606800040133105455241734977847563586432739811321813565796116252080836367617698350557998096063051397918673190441561976415986610084519887735957004063493051468556032901130359358956894623892259347723605966065966375838612142777021702415247425552126)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [288967807336567059718848000,4215751927169662465,3711403721937436163,309520136673969689182354948,309520136673916904034287109,302267762383909433500450310,3711348761386597895,4017551754606362120,3152834207538494986,3729294959841918475,3441082206209916428,4017542958513339917,146228061744377357960189449778980863503,2416686261009979831313793170961,1916593254474117787731016725012141701086739,267204780931709796948557334,228505427822304281140051483,228496573277049315358850592,194651372802356177241947685,228505427822291087000518186,30506893262559937046592414670405164,262351219097215336421572145,538793986375218,3981454772028718644,3981632903649836598,4629973128036499001,4630239236962795066,3981454775249944123,3981454775251779134,538793985326655,262354761052225875019611716,32174922995128408391239,262354760872077488655482444,538792911584846,538783247908431,4630239227298987600,4414040056906137169,327677015375443,327677014457941,327661982072407,393665163968088,340888605834841,464033908145754,3981632903651671644,267204779508510738827099744,3981632892912418402,3981646117386993251,3981659301863243364,4630186459330002533,3981632903652064871,3981632896133643881,4017696910007615082,4630190858450255467,4017696894975229548,3981632896135478894,3981659311526526575,4630186444297617008,3909309213839212147,30506893262559937262784987995094645,3909335605341077112,3909388385120829051,3909388385120435838,3909388381897637505,233961733657485314798940380381366468227,3981659314748145284,4629964329795468935,4629973125888491146,4629973128035974795,3909335605339504269,3909335602118278799,3909388385118862994,4630177648204594835,3765255604858535574,3765464512067813016,3765460114021301914,3765460118317055644,3765460114019466910,26861684241140236861089,4197726519855431331,4197862859297275557,4630212847609855654,4197862857149398696,4197862859296882346,4197726517707554476,4197726519855038126,4197832090420264623,4197792495115189936,4197814485347745457,4197726519854120627,4630212839019921076,4269924875272470197,4305962474826907318,4197788097068678839,4197788104585789112,4305953663701499577,4450068853925101242,543207871758011,543207871954620,4450033669553012413,4630243625345498814,310712384565024142766685891,310712679712929322119511752,310712679785004508343484109,310712679784986916157439698,3909531332636327635,4630177654647832276,3909531339078778581,249909873458461736281574923807824297687,3333035391397412569,3333066177723907803,3405128181887942364,265991427100934532141825757,265991426992848141084933854,285334240503047353600982751,285334240394947768404557536,2900529273776127713,2900529272702123748,2900384137167257319,4017564951967121128,3441104198589955817,3296966987800657643,2468265085220175596,2468130931916422895,3333066177722990321,3909456565845638898,3693384924576104180,393660597944053,402469310054134,3333057393710481143,402469307432696,402469307629305,309520136673969680592420602,309519841453954130643533563,4089701713528897276,508035310173949,3765460118314434303,302267467199971058545213184,37783183744840985624321,3188911412866334466,2972668238117617411,2972668251002781445,3044796222643257094,3044796213784887048,2972595670350184202,2337513710559445538330243383052,4215751927169203981,288967807336567059718389518,3333066159469379344,3333035373143801617,252695900208876776013217556,252695900208876782455668503,3044734633616621337,3044734620731457307,3188920201173810973,3188920201174728479,3765464516362780449,3765464516363566883,3765464512065978149,3765446946993749798,3765464516360945448,4305953672291434281,4305962468384456490,4630190855229030187,4017666091199184685,4017666091201019695,4017630921591045936,4017666099254083378,4017666088514830132,4017666099252248374,4017630924275400503,4017630922664787768,3585298547746291513,3441152570390691643,3441152552137080637,3729418120178450239,4161763684406017857,35274102256442300448578,3441134978204647236,3441134978205564742,3441134959951036232,4233768524702367561,4305949251964780363,4305958061211139916,4305826106662469453,3729365358919302990,4305896475406647120,2436561007091750084027724611412,33945288105411482238806,309521021829217316309974873,2139411874859382312565744090971,227302258882196275537264478,279293744088092273029693280,34388009956585591947106,20284826289905448847676945359847268,222468621639056402794037095,253896560878381844193492842,253896560878381844193558381,295012731402221048802197360,309521022027578026697703282,297429992673582371053256565,19960169120815644304629995424497529,223668986674087209810542459,2139339328387931393361793924992,24352170440183073259394,2792522048093437828,2139414284445511014554293714824,2416724939404651450613618491274,227305210361248067991781261,261149820359863701973778321,261156904197888751336832916,33945288105393228627862,2535596211121753634608466640793,89521257486978627782945050815474646603006338318235,162842437937906643575451981415041122204,295009779653006064391700382,9634608017436866636843349838511079209856057249,2188940354106518711008780500901,709458572217525611984680449975043992688471743020842919,164177588377520222639748260990042161066,6277724370165843471061116714369653680199899152738939453381,261146278386880552751480776,32470161141624292917194,295010370038774063212281805,261158969818808070590873550,170159033932141251440337205470414127057,28041321078955369512917,287757109908769475543449560,2535603468218824695829374123993,20771663611648611601989458031820763,295010368723722972020096990,170161468177813165923924059079623655394,288967954964510066754928611,15165900695090572202071140444275536405828616166,2367204931050850553443844571111,35273904049691459272680,295010370146974803480035306,20771544684763355480449786313719794,3723985993964836054261940633588,41525651433692730230734082180130184482103491278554494306756012782587101183]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 9653312805570382955326691571612293672998448564505724203508951661448687354751392601238990022991927401387283327892896394394228734942334939324547597774141587811617427366557321295136366200752707795053379690302082350871642882478995965276558453571478150788066875546113159727310560591763737449863299373019495341153198464187394310357060786023532510799425443396787452178629713077701718023293940805081368368331287149077554030228721070893947056510647349533033513868277376002387341353637848718565199547924153250268248143457440358199757293382755824845526633227544477030391887565951359694254336277663636355973297835238234595004344751199043200873776946487127085873351519210670226550846317017215889385287422059518679713749142520645828422174180519535702585940009599576789373187214806323907957868810073365657569882733772724292442679358962093274707866987604260038864525145655205654794541859509906106190835852862744303008488414676079933096126746831832640000884093428173878025302137857355669737168001927156234700872157235136640582884358078855328342927417802565577245075040520490972536752141557416387908860201941541891373441590776176512033995409219583463364394153590899288594885865522275424218166533603800179555797645872655549731927201752142417105444616850122655652381961679112929225469896860229450693939886044417601671464449048380510056455109276686524693771925001124611809646991720760091222101183649869430098801451919179654811412095026704770716030622427595939826942873617422225828932710706544146501947599656399812620053032702451675554057962391307396367183632989485491989282588446984219847434630267112372654819787036670257028969997462397674114142494875438951806155223897665379610816124700831494582905244436346593501081128516893592492717809744854402588848281638602932630649502787998843950585331514639916797219646919292646196715534006106922389997776078076718806816005764612449027479303683319250806067163189117837229117982631795667091044096844734152640949334445907153447820023376157705917636399837475954829587771783444387844439894056613989749624590732041156857153138094047800933802684178356055790231452693302615479492271055447086267374077923294637160178390648254110776567267240954171386637352587574637433914644218332118437162122405680807527939961039419439152408693794268551347746208232575644620642335868807592769526924421917296477753276595391547547904421274302993314290000443673741886955922780678724277052057336570341311215490372197784610414194406395950983373079231300638684484008583377048852873014109452242585419203567618109896259268519939846375427175491813218613418067652084630941988460457845925394409467914142335639566185587401878609467830775789785624616113268300023211169256657876526244401871074046230020960013913047129055369460230712867267735362719894274657764492433332956484745127786067952426598103267137864093660468659935189386222498197341965925712516430546456201153088901696450613579321286772516994710043652376184513781136696099385068084669990752816559656850430360463175784157659782256855103624884788292890920555188565244700932039600673409575528696963964614076453370536292933778454746959386833512011190857447115666855107764979704126967438948881848989036036654221391928985698429700297554756591161245848366691359372094479365030212770824994447743466310864204660722084637559932530273745287944844842878272330288243183674539753311714822261513481857301173741905925779807110006526348731542914655427527028673092360293703442267483470407423503965241083900757227879273667335864307120871890001166872753245141993544721998006676441510604492118439469721894309988324487941546304484881159177100896175466731001730678716909556257408730485183869390702087629009991330656886091921439396130010868197108168749842014464678186575699644300790210166)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1125555037457071106449221045326632173673062644692172811,269604626044585372315238412,2139382852079269301783479730192,126951740568793922108243468373501886484,2476109802223452991498623008791,309517774391616823043768346,2079954477524385385892320919581,421299389471635987807389858686266091526692980214675164282139099167,20771663609228546569633141534507041,34536322565486465269795,34536232504485276041253,297429992673586770173771816,34977260795473318559786,390028974789336061561261849490563551006762172309600441281945190443,34075983291013551070379012080156716,261147459050506075830665262,4522067079435599919,34684058707055683256371,309520136169463166354866228,4017487970315485238,265991427100947724402311223,2436527156282906741717714354236,2900529274312998974,4449939106989621311,265990098719082874792460356,309521021757291681923481669,2535603467923100116571523137608,2535603467923172352289665990730,35124870803259837333582,163513948826649093879038051512514003025,2436527155841175675877981110356,284125609867331494414270551,309521907543375366842171480,309517479982480116350468185,11419310151569971976482688010827401681598791772,23752211805450416477053120091589243943122266144861,4269801719767416926,1125515574058329688326262593106151469727911573586722912,35273453658931121897570,309516888839801699788669029,766326697141670804887085690588060937687608651774607464,646556636088971932679932606695682823868442570597515371,23854430621211252308024870489101953228109557998912206727930811267064184942,143571553032498994410113306711449583729,2416657242362676021826424553586,281707020430324315832631413,2069015164136825738992925721650736446193782,32617572777710674952313,19797969277208054009418049148829820,78926708726375707912177012906345878239090682806399,2416724952243531265129094725760,646567597886573246385894037506078852065923809516372125,77097958248334018903310555586730166102111486918814,340888605999263,297428516934113639766048928,383446958546452815883762660660064568848065845962803603576459804868,10385831768338971542009828029907143,35274372424055123099849,285332469507463889959436564,3723878399419406515654096601406,2297877871589615669211180843337,2079954476638653215677201793354,28558900509164714133691718383452502,2979411472317977743094457503358876531602385265450573754810493854728545,3367337155829680722555200913763,36454964027177931063654,696981374021505145368362236227499430134120,5296918240159771682471857977377329764954118129335346315625,613631927203181351738639994784250400001624926176330091,8600751939835201032889619040190831,309517479045548845933937009,3723878398829110705291095982450,309521022117588448206274931,20771663611646397596335467165925748,253228318989209752806616308317693297018,215211524946524076824805756,2179001770810855669714056528253,267203747914057069894877567,2265004514635143648297930482963120938238340,85080734153315734698247934338394603918,70910162914260943910444607880336448758692602170212892748169631,1725642299074622644688729224041792095320665347572688098449429384053213,1941288267277360361779336331743,2786590925469278326747429205367656915267554210931380038852327379576547816871051775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 8281085253961492733334750649627960539130781317987794461965161924525050548725926272571909580993725958461412262861037609253388151951801412973378643386797899843945333251148474403449961065915066561187690098684480891552443749832347418289467783197140744563857618325325581799171240732947040867133399764080669896800155241462692997960721129103424608561371701780941757552243250276075805496339785648025923269856489330414636157442234088790187971658806829115446446737939619909965818147432337539481611235720902319929990469602339626555016275767316849696475897979472953720811497994017586152454405214721994115694058569184796186243393169409529793103394967806240050548454427418306962698638213326832687663652311398752788886011655198302818588168851172719374880369476390467551771774528987561607043298842959605445538425788585833687239349820208985620851318192987078613702872989783267426058911645820587320153196011742704654289636188880963443777401634645910915409313560674766435256587707268419841339380434917602368875745996363757366664866699348204475612093768573944364435291031492580512055782529311284791147137955677925874941325999047102896810780059726626094789676411577219586167669941408745111101316473975879004442531626673303859849491857026892523941605382028716028915166097185733810114433015450377574702586289107887958958321185620091195029232991409276651501490690445107839775077958757449108224083772854646525465442986151599985378715590605882636184982749515475464510322607963876400587240217227843037806926364958723263957250407593683674521013027434143545644476651581175319711401633353928694445190388224494702984341181460231084105688548282945920711988082711028118799535686299254927072623002516302974131754784686675635090251453878038081809528601359409770536850496320367571071969136414252713879831872750292884278899365218713663957360651067314374266802279328376920972099841237215564593585595426959858441262587210007518661824324471093154996327656633363724308941987691697171433289200440445128050845966878430605922405973077189877595126519943823277055713941762783777235983605995753964738760760416485840616468446403260053876262940754490730504218086620328111854883175899760648735395611271406517287145596293826062641881509886950311790514979185240793020958468045415038712721973874220374232865486276339745997352946368429023142643282133496237452011889715405574994169023274008679602131357029435650449247189460893231333970400072666076330687391828591293120516403964500399705573584932888935464801431291330483531965319482140017289068289251132144518887891160289822065172711958377840335916448815720633242923566999083591651935841963327024749457015050880777432855107620703358281956083805327770074863638130528895550276174259676145400531764519915695696889763124139861143177712754877247196996107683587495904965764225916313213589394411274237037613849392202865681918485964837297433605604179608345364278840782129812480692338539952541482515513635335759369806341514067449747327385131775059370469673482798200721815717064022091024032299758992125872596956760430076385198517448651817483794899095671230756866169143281124532925947954859005)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [178940502614072778361291329,2476107382895786155508455391810,227304325025605710206943811,215211524946524076824609511,3763492480381300654491941323498,227304324917462142935253740,4305947072536494829,20771663611646398244932978344477446,2149291208982562845188321854216,223676071773181737152856882,302267762383909416318518067,2416686253778423729694073832245,696978714916476474264982386881187235283766,15254204377536866687000707178316603,3179184777706098137872320185148,2307770510242852293463073571699,93547078084425386124579238983620977641053162783605,5002556376946000352811540720803510617968274504895884706686,20771663611648758941677901268861823,3525789856442185996880531571610,114633655195,2436519902286258062873483035549,297427631382437072156181407,1214212565989171578701367990889923564487600,23752211805449751863055242141057811364511757026254,85080409446566175342656931329540637647,143571390723706983691033610798794294226,44394704306003234240843523208889998707784884871521488190489581,303463109778391991545775087,309521907561303985727095792,231611788776494543884692294350668986431023688274783038903842379972600090346495]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 124924824331693848512752234237998294606280697444204586606728221721212161339626417306255981744234939804893232116112016936315398360266224512684404338086063922531853812052936346162064377900466572841133934061177034642850764638272407938594746104699671705642092559293884556385325725596550013552932789654337407305874334526322849843969681638828462579099737766529216395437512711860828140556549798580206840122701565659584993595970671207209648832884686261604300683549659431233449981954612599490303321569729846148460938850787031691412816150595221848592851482692658110212692458332377699468068981587915280264237070472772437949644710934543116458264145462740790638842495582604332767040443086032801375306876635850021391105829123870053961849043131047694882036987936619488201652432624599613542756354322434958782654921891573946439569890725900646772493898628494604122726729735748313950445845984487506783162462081118601727690207475437793399550822535232320482252905646342378077410839800460277753639172584988995993237342646993102034234148248628821106375589889227693875923131647286032303023635697251650633983752610170880590229156182649551600035865509689051786046976053305307323964542502324421396928434656241260494235236262293085501925632015936183758705074987199906727150450519534801352860885606375779940052522713531694254555661013048983521297006745359898317123734473776704246803087282897170697719594910573239800966206627371140417097962615600340159157120172894797528761292780223296298820397530507601496799743525632844269196208217430323335218259118819185760777554649799675309926868006526786750223005912644182687201987434732837979761743851413526404096651754420987017363188011474677100410395705511108745367059908669577295014799459806340784866401128674106102780215310597905638483952298668025754742121947895152508008130189356889310053487298705677605342698260319457765638755462176287044895438707159330677385368178531296255779449953255080837288125033763202206147470977176072955076945407188214076922516057566025151099480099600560314124177542393317919990285579292510831295373182345865824703075144271865866031442698205326265744994464081916479895265836265576334220750820566335251624156876776432958299782255602819547288329682505242244063060994148382061830021338861964840671225034667820468135362122403779569090775381970644277640644909652283369590844823878315065284831845005955819756181340298255380395151889665548237626490479599835672620293063855056159129766004429579459667325117453579898772543575851034973384255043830555368209807520449581781131187874994808633507761727798811672823118462019415965699821972259892390109936138774145152550436249755795438760434998297450296813773299812566218811177559198656064257571250093122430485971337112085665929461050924763805285654724078711870784001173705576666190706866541622323101198840038098379302272506528891994072684309461842268820494278014635698737349455524908935451577208208452)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20365975771641299059039754670261267,2535598632218290407782499501082,3179184777706134175465432171582,309521906696472113339319545,309521907741557922520351994,302263924560206647998694652,2416724941175538743136236750090,1624356273226525499034433766667,32142022397895087176896749010561665514655930431809244436546834,1465880602580131108274844878101,85080734133473633745173506402570388760,16771336503528364846031643914741271408909501725,17526081818172608158343801437373728,377181423841181776978873595835271073927130899921945981,295009779274655323624326526,261155132914114527249057152,297427630913871382464185730,2069039090078490595482028491952406785705350,386162717848425277666434700847235289240792871668729247,3644782009966909983647474402720,27155877354625513440679,233955243335930953367348563517127804332,23752211805447093244784573932065054956092238775759,25714073974626928494960713751906086609980822890963954630575575,33913100087572523981766689873872345,85080733846266708632088552369308714466,1881862310573683169057360004580,282921554708838226303337957,80427056746302973590760540080161867244,27747218061667197404653,30506011840789780536712614140757487,309521317247553995839915505,1393963412008169172878099115097922611332597,3644784427818549221701916837366,27586226269962689858565979925825018,236621487644028318372981568469512668670,421299389471537190294074790823210097441807024216126961117244605951]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3109789825197474738682114239804350570056511430760807058500590333652761704546624260957765022306215646273681622889656954999198050487658665905342993394733023981268354748291163673802125120973950530878489219742548065276413916159256021405977957082187116107229228764449380782939311375241741761064004866496000286827233892810176848943246757399108786454879767905810558760093085065233010455598901050550927343476597010154787086700942040169648862157651945579840451133436250119137326204193097652199970617215666123519268730891716734308412863652853353761456619251975283714235417063020759920202318717782864479227105008764572718274696515932896205119935202570203384885534899259354845910333244509383222607182270505885241419212993156929272614332886755983628872542008765018444517887999360760316485867918244276487634292902119225836349193563194960837046096134544576451838618579957903146919875670274391473012028990742882718430490741887078086871552571522099699390529453253250003507604810121378520522342420267016995606974781073593667702347637084635365166996218367182584174167763373876052729887840624892354022504058499249066774930754391381340038545598986640780652400125802177629470798235695720395100542852186300573705182095545095818075701340749081535618697801838152723914417537735003629582438658216886097454696567604370029994605984597710398243309778306649972859213868848431102367122977636402692723102916721860948828359912425899282821018884123706603740750558853220672127739256347740158700540210953105326183628114500280759960726826326498747656794960340662339307983708777742670146224873832834242472717110990777411838108449842568542962280676852379626530920508670618738776874000024032925408847887703918692043055419586899974546925280870204351477078854816717386341681740062069129619417829391037977408234930007400209990721072649528297300046190236574542111865678019975327784435740292760036345192331432369317881703637727899786559385775313970381902473699781277302178719863875167000218954151571610080227622123281829360224269381424323513746106863406189924724338076186168120937191485216326493988588165010443740460674809127025891668040355479690541985268516422622238840313625900549423773656233898410348118573467515423068131332599069801366188820884061963350553046720467740031091447312418828509957411457433877098260186514102199690433265258867271553731075095396842981665856098838988430226939486663413556742982854751429480245036252931825448123030555036524306121947875413354671553311746955797444288295677079576429084217638767474252366985158293768639888539194389143627329064471754192775165343186238120488012662782381203925292413115669636856223169144802127704050074142704942935166203347451540972991465317632188608033365620351411270908059240259235262208333180714392489379369836731587984876735783770679468070931676267299408138527078510500432568326245367762860139225368638471168023354631217186104589895670333989671043987239614810034290426478920093113400038434422169358026968322517714463937047855353099461)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51428000841637745109336560097624038178534266175853194627171840,51428148128849754674569676613999099854439687480885135651816961,20771663597138697861373962836723207,34536322565486463108617,3773510849090826670666253616652,411048357058066169668945422,3050424500902124420003460171283,2535598632220308038011507197460,4215745322583246357,30830520495764186554722439661012503,268409573888082134455535128,36454765969963087644186,2476148492572930182280358282780,284130922385447976535475744,208698694233674632574857093867522311714,1257898213499503969488221259300,2535569614457565370476894111269,277816521605200270749173371189756315174,3367337155829680722554127009319,2535598632220019807639113582120,2535598623364970281461831845417,295012731672595384574821930,37782931523471180514862,19960169128078940508553665413695023,37783219707650662975029,696981374021416008849682349984063517509175,1822441188097977417226865100344,10883939757823756989874002167444514915681748542,19797771170528532677318195191367232,19797771156016109621097509833819714,18824215495042599661584784279750215,2139382853850444941256790132300,17526081856871222749514195301320269,696981374021416008845697781199944704378449,11151712112845340789462122867077162191831746132,19797771156017880778713777266509397,85080409327713050205361769213288433238,261155132445660990427252313,261158970233154638063093339,2535567196014909728527961310816,20771366353693719840076122569885292,5174360963117194696409209141979780315047675503,83085918346450797260202215567088698995,2139382853850444818098602657398,84416119897896688413538558281400731258,2535598632220019807642335725179,2139382852079053137811956057727,3763491271455481050865130686080,252563461552855428174528744739916138114,3763488851832612105955277457028,84416119897896687970060042993045980813,34977260815278487684751,3549230175824266896,5174322840856977451371709639765039052998985363,288967807336604443114194580,85080409585220295445897991634620663448,34536232504480978454170,3733749273570877078898041570971,20771366446794585816978292242794147,85080409535697858466352200908467619505,15254035992299359008612283017774770,19481311094466365245107,1465890276201089980684429838004,287123064924724095604334960205500663479,2476162995254988474420257277626,2416739460829880829690985596603,1198462580962195445604309550781,2416720115655601801582084769470,36454045292853947483839,2416720112407803767952223389379,20771534832029731627527569276618437,170161468306633891232992272972762728134,309521021829408666232440519,170158709324407545182366215014141839050,2416697142818636353835506484939,20771534851374907582130056791606990,143572607945603528713495913032230291154,696978715322243508581787191930305257686741,84415795379343029543531409423194506974,33588581498849345023593159978501857,309521022099644417903314659,17525824338742845138919611322615525,309521022099644417903707879,170160981271278016495393566037111686893,303476393019532904718550766,2060182498991701489093278451439,262354613243949748633323248,33503214829785167578865,20771663611645807696890254180501234,3367319021942404517527900800755,34536322565478410045172,4129879201086446822859093985013,11419342833299028947884925535744638070156740344,9679204061322215352506456779446945222878873353,268409573888073338362644242,5709649618637826517262840260381927740719908637,2416721324433108794108999124772,454574999820965605759797030,1181540805411843289944316802091537627268912,5321186726225932842896762755150214079305921811807243913066,213351479155282400882130539420792571765,1128513115254093617036184036216113145672915427898967930,5321198706520407859602297245290841348603085873292329666431,309521022117447692461950849,170159114338730791164109419393912260488,14442541518403454862587088683878283,14442541518403454862587088683878285,146225383990875412514168311851175069587,9858110963086220985220690860854977771563075480,1808422782816682425249016793367539425083364332846987507216026084618349834477881245,2925417518422700261453863059591561308680864189197619501005144475486191,280501931785632422989285363,93547256446837478030520227552928802510721870940157,213350911158652799815838766959650719743]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 54538026116481589973023845334987827916725966838202867142772757773692608302270449812590462387130833681125598045331719928712954377193605291736694570922275170766549640142018945561301897475220092011784690511265651927156775572207295545732951381316793505251860242307038128126429170732875699125336158496916938898201192793850661846014160595923815522198912141153309052267052537417036080018665215448890666120416856661248365875783802941109862955773980977567482133806902562434220804532209018050900710117322154246967165233731577744826173072999604855531931989872225872299683467139940544993293579760202137817580914044296830769001926409855064280393307039789988329559009921340543384506530937315435434930326049559778821900188003157670252841286672567954728226370572082389248506656153297466227837460867775811442314063432392264909817191396703556657876331238268843678671191280796309952330749316407042329529457752920162870391736922942780918910818594065963084841619960062640015209766383304270693165103855168794596210497492006768074192794073929913938368711313352340316697099118838973802413144864047546714770591291793755583262444100837287037347851892047517398168657012401323376564074698331225038982982998805108778009519553408171400160417408192453501006179455064268866181785287741999466692205987382273888693317630319420160123216387725895126880856008578788283603960470252469547617924859400154941939041354630643516398807626590202981110169055493198666588502117698860442770556925384642164146250256489110014370698051360898242426326323435265312735032584304398853696802935606573044760850570343672220831915850779256465524244506895505083979816080104845941666499085751700854289900417500802146362815096130051969899953908430407515461915582264651669926698971737465731890053840721340031031308400515709859507717320060472311900282118751785993280190873445928369375509444298237012728897699707473171672936557218528542478678107992738465037432911728924317156053133690214867264040230916334921708212916904310005512888997796680084769005139932647538014230855111146186398894683375321223856464125950809532098368389147857880801210953243566033494691886462729376821449523849992615735527291551694985200089576200873098281564566973984618893639664697049704660775344426122730802042722698361666993135235375429042407522331927595930910836172922977429334861836546903078909759926050716556944716198506944296818892788175701372788929597387745692817323948767107789664875477015646529295189358640707872958902267658258582959392476916393870821114423260552842786065344234122139730626745054540024989993554433320042624386266178262965459289268340816146700939194951666320043982072664002498898833570049585584363310428664466230368957622964712921813460707308158145257313948479420739150122442296573431083833738685015927684173754488544545478004026302442158677716615683305626349546352336827964228051756311611208269537863239524897444437369270291259107131262071952748963933485619793683462041150854334631119059864180194756929193538538758750300413155194916420236765593995855216865339941804949571155382580433425422578695467517492794824544879220599447685609892032252739262594303145023540213632055325018638937132924472225437566679925398228352518875720410735297365739208882637965210531604731580060757838262563500984415177470792)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [231611347037732192078156580352659053910834605191351070325023600425323190863949,2052709523987686738443253466806365882828883,680645159194544257772083873558729446967467,170160981429739171913475427244425791662,696978713618273499355357021874203723974858,43591161661231515122079868255958046809741383866848676877355224,5709671394050609878758137961381101594978601183,85080896432359708217188662077546973411,2367151726802740031521340147969,83085918257310651065329669654350285088,37783219778019406104936,2198733852134998954810327845229,1181543464435910727210606532463224546969992,1293136659683678087144961562232299833111827869521168786,5983239774426843619267855323379569271429461493620719667608,28640030089544830149101026846624155,233961733647573330970902385238375156136,28041825482103433349547,15745017646351803594085894222851533967240874418,43590646637968615756493462372146029611174451188103856290974180,9679204060657601156532711191741832935481199090,2535603468218554270909085993459,2535603468216824822681478056436,2979431205315999662005624847446759856977967509521104662999927131621887]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 9947893998670614271816399888915708350711898259858110860358186040722170421620789292902245292434164853631663601295066391936240124972880142952124394825262519892011928189096084857458490855698684747324728533061807784722357351937133796299653870591074686219482625680976403858178639943917138008505223844655541520096398178860155366315217286057670390431317788655147119814303807856165241407147067231099870581908113046516559403559250993043706035195202743743443517592943616554070640814395866829115936648368259471651448920440535668614441269239862132615802273205985874181729173778944621582026005157207006826906428398900867042213329231435848328688841713999843984101870193953988023238079971308202896647563490934970752435391672629612632481229332133347478272502786985034130001715981438332275544923735215105710524517961024959381786535765949800637525978963473638030882539508784433402221217024276382017336979692214549838422562699123277177380347093519388712433858466801236043004941942041565811361987453001580854963631482180066535973945364619140374935476991999842154025195120315333896423087184670119381580806685840860822309413690468422865001651039313431699212160342946549871355226915153803920585490080519912871050009364225581480544243951071012587731543996332463426463204505683511932597806335213985652022454620611252696707437943669240879878351623943990015566641033209185363551304535529868161203843865740474046076748860033845025501762183293827041933230512206847250332446748050074633130488152791374079733605150354326316552129317862336888058291475892664769164121868866309386418834424219876995169758366406639343075584713982783339415151660439861203254915822650401629019522426008502493496789031962113738654767249590460026874389534708025506549655430031536511847273555108531406489590277289564287474113125041133084114586768166661650159655476887013653379790729993130374282283695504561760761572439534718106075521544092462982635236042633537805322559092559280224924200200241070467017082981393644998189743828504390351237991808463425939763745972094704131567015195017991507455152470548023117139431118950708689097984895064887956043330886223511236029926162891370606424497073966170358174398417780829001184301154222184824097110606270445327717066050314627787946511847654253464846322346711273931048962215010306506909069290730255404314240865059450966211039540685842170146517597349747850180677657661713902200585548752831488323010640667161348872370845175620392596009010333503662773528874363984813222018177787863056666791990812033026621063664186618268593704534422658347709122684672070286020511481634637230508697196188234609033071286694020074074765830653665542815434427473003847587980002834806193987856826348834706141124108327432759390754632161221220686329743882907478107537872060522792263642990200597142629726549080749728485134886011311265395613747154590954927764345775057894106501235192)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [79292039664907733288313862540685601376182024849991,5321123857173903290584922237714091232666043782095232748207,1328605927468720335677978275793673024096944,3763491271455481086040912349876,31878207810898504993462,5709671393385995880865680024929198064838429427,265995560090341356329388846,261146278008532001342769969,2535562346734827658153605876538,309521021829217316310240059,2535562346144171509243148290879,170158708690548393374468855187337169765,2452280232051546332981390678302562829141267123968137415561,261149819783372163344780170,2297877862733449157974850948020,3065290421019314891081435413748836114379259794240970345450,309521907741557922520353771,2139339323665582940298316532717,143566684818381188509734090359981263866,421298184121028134320880415008437800718414582141484644930828127231]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1134417352073712878538177395221018392168470813758686198780978690742504434451746392147608950325163918381048414922148377787379172490283307578248671758067165919200875227929310495413593485601244717720755856183866357883774008293175697515051608859737156003445296438958559134090116717392208553740646520064192085717429477636471301525260898777121885009405357571148519768520015822956791540861485984372536079668075901137314188557471582117837292033131499347364198353805668478897741320226108017049247971775475519834147225173108909101542470892524669312337654777813604739138604141275656802761036549183643033207975974704282600011018493465446416111668395853801795509369525226725143338260402225402900077065097563277266230627462676968427410113631843598721715390823179463623034112817345567019953518589780521099319301333873577553102090949109111178394425519283928581136053237289160116078078702646932114262557856544397266411266236839478854948956290472185924077602543566973655077443831178124637157627313282659766950657307819919848676783406540318538804776629227282264614948331800036948911642207638148504329159134366505050857603982982873122124425486704675884751065962729301950261334159831685534232784569507215288091530172118353893796400653416458657478758228172407024934330148727180119092582474969078938855547154053514533315316642385102070054748510600602547189719510220151294025103163754662541318308120585327526817464462601776469029187672976724872956952612076805294903177841125281187389354206809933380493892902073994288755018993469215675310896893878988693517181160066079035343283398489618321987056540279992714008870523297573310665096825902019458161286155845999203135421025235392580126397141265504260449932066579715727498435819701341976510882772702827325276996208661263059556227367189137312416391648049104755006508651730513178731059687968675362954619152631564992665502636527652300038708674756197761405037970215519131613152348228725825309514261179196351973627329433183857405400242887529779258690501564219154643320131645031264878518116334790478164655157141892292642048799168112037318255343699399060489635080122605453377340762565086547794876150271429341282474829024965805311231035396258881270905579713349215590487111460260974099691272314097975269533974785337928188371794848914382484872729340138139762627744965331381817838379138877861351791815709831481481104358967089809944472467945829451119685391448874031828015478460817634221414628646511055336005261996442271000673659896921132468986957788520080178398815604251449518523752715004712195679013487966819269662313839401599694574667283645478328995746448595302778922307129647181122777649777673919435216208038255778615980853071606081214219668730767183256647890813270043213210388811635763003632314436357475234116078376101615683895004305205681548148721560605941500726345685796871782685738401912886991152747735229113)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [261146278368855160199466027,17525230079161642781551471453064288,318459168138197286850740068898898056476360348463693371651817181945503993678981,299339287537174364741359448217747141781549873765993641,838177044918550883725201525376507799092232600408444169,5321210680969768661717731380112367398571825314074123357474,194651224868117817472765219,93546720629981966760006938843843161086967552101721,85080409565402373894641550811883785563,24307684346004578700650722066681291240271270060621801518976451,508486019586392947531425809957709416130396506739717502934599519704,153688422320797370524570036460761269895171737261550335928824484752855559848235281576021503]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2209771533895166204666683682025530819270794398806855699612797851628878514164780892078371198509256504694818063000254796226980223378074782603231831363804772473431556950954913289719742243058120799490757705780004123840225813804457030731898004594144073197746293876308337711249918513062866034096815187758951021332803789700031021506528955825380184723956478643986635603938402031900486126181324575479709102947445875001234402879436462991065827516575352132035808404925551724417311392678747643117131146637290877694949375257063125096258054784470623058696992523436840533165102259091630048533433977465957488749212486520433200800357228767352687904670200364686173070196255479164573869661946528896541787552750354838595699380030401920258971459158636673696241063641279582657092038147933679691745530359278481252800626486397429763497607517766811209018274581708352430700253379407656035967660399517949269716187029320609167038775960909126310066083810728118782344898791686448113997648623065624257539331461872042036729637164810258736603472264421408430626851360852947410426040126575542212275501981755047448992200127440969160468163502556298887752439716037295874145629650298538830106800579459099322967822051079518037002588178651338269591834626433747972397061550105510976381739527225717243152747784371283446704697497483525406863031151059175596933615037971277018750711315419715104609662426285633004438437270883697842571079065680849007924228625308555007183612732925702977434725718816151942979230452195956486937541978057246821957827711612617617776394321283073842273987082527847655381288722290024037101931954131003198283848106769158194090610719739676451569599385943035212880293425946634927854367370835155122671773073725752328608585206853430857369713049460453826874514029020323961033784623442284286480334179554280367709193894148379708180955735667691694649133367043841048521827096212108766184446196106974712649667485096702657146980617144625569162404752209622991367905392916562450073186187600580324747023909698125982099397042824126905606768804826102085644699083878175650325982809269104254086370536344713009639836151045318608490300654695289700189264358998180628645673399087729583120346442586370293912521699993329988077850476509378677819306904501353499509946383855138646930974737163759331010591031663552418366110830998240724106708504700457349915937593184128118670609713989590405333490580371697077507134561560699201970747518585711550460499454862392726840017571762639077856192064639604173457532196329691625166997080472395084542211547142100049067874959315603767251292581148046518966427124347471777877750879582084831507982351966147360070091504039187563929166858462768560974853307355382603800198703286551414641685170262808003761376590274400399001488369927050397548150160592855142340814981714319658271400089437600971975698269223105713086489536593914791545)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [35049202243182610560976807781355017,362195549955501837447463525503209041890912220574305870,2104890337443917494606290515342996407086553420348875041650181822168901627343720027,84416119937478124540912013225721745024,27586226269960476249261733025828603,84416119808756542218413859168041193300,236630168396481928782963299904695979934,287366666124159608035434862068135351284528474373935061,170161468306616960515737064056525115352,16345034031550654470151318041478748999179464932228838967085617094116954095,11419321055228600831844480209259438942748364786,11419342834629717435670828586998769538481213431,6277850114118228908886441512628954652911337171510398767103]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 35191962706823703278482814518073876978464823347293498244643160797508077234961025372496777351506261161368341806481054926132559815174565354293924582415971190284964458863281345083433082690148072519996043082914357911365832043230679614464607559750039882731462303471920751342424813661339975177157912826098324996908030940826564399143313017924982748833720751820261261258786293712091641963852697663644985481718012980891502040516810107845938552964331827934634545263261527981322938809594992947762049783191549558824912839542831571856542601855004606639173844918718456603473730552653904280717402406518864111483082711196197060006606767116270369681534357223927228802971074936420187305248172868245515532873572384636233679605954057058309019238296850014984712328894118069843623922607695546058935754009528402967941364298579184340688450826670864862457827869985889966841314961955603972201151555526901722416306697150564124231977649335344944452757884567939446374343958618402710182964969364763093850853950336367322935392183638485571385189011190659794061851332340987225962121914758302260957056302320597927174335729615665817470211051836766604108960808777052285982196849497348244816035225523768170082930818347016122271758619983767499499226929981294006733145632746566613017801292419175522641568077053601741666103582238388547949625519205390192142497358145526618861548588379013632648108822997158766583660461914256009181946984835152207730149346703438532337692358768298884787859018920378024188621908754426528456338511502720589578083773730481820488267374575257657703489543778415257814996812582739807593591645449988436385252954556737409115052842483768714244365508566020129148903740224973915387240492003846767420706195373981619889464849215300542317139272074854133204192805147128494190322000046684471637333819873146506329467184863275707221822044695052477897524108708010158075220339309659388481533067176995491451655163483282780844182580420085714665262835458569331924364525154866956211988851254166385240051366472041486811183319664529307969140567964307364593323156001103976035143856752460600212508569060966112220523804963913701857556845888702384688242726189939560692460345699712378071025072064525911064777281954971235886318461157252529323650261827558318350924150883767302517493159693391444051386878326100986508747689524375361886813750102928429178173539130406606119063269244994737300261839508421090722246862811787599144128668912928419494680100909455470018442969941021634545956376384803775364183573322626791989367293061634496855085231078231825729694084873317654243840318801562951289258362475201383497142223930966301151910990797760887213022775375286533738344575712391266798497975102076604950264323075433597999074945534757925740873400290056171252450052326914479383953316206114263125069363730539141961062371725345365795996841445827728939325839025931670516817525288)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [9317947056635972775412903313185532657234321796496267595860,2535603468216824800692587679951,2899439917657521542609023448680312236075831504,521216030265554,4305953665045811411,47139003344156788591232622444944721356012267163860,2972677039846904021,319167042423459687065506006,31879288692395890233560,37783165745836175872217,5395012901551898231219002581296559591476084611761696067802,28927161102461859156187,27156814112127991042268,32469494366986883977437,31879504871771583697118,31878297830102413660385,34241048387993196056802,5394794401211110711909119457599329176299513971222790983907,14758908595999746707689,36012007788691680153834,34682941583427567243499,37783183533699854127340,37782895303323702415597,37783165730425295491310,3723869933544035845960016646383,3763492480381030438514298638576,3723874771755891354516119671025,454574852319145377717309682,411052636774753270959329523,265981981647278481251651833,302267466641313578116731130,297431761831604795537117435,411049685295701477432807676,265991426614281858456244477,253904972629681872006566142,253896560373899528607060223,3763488851832612105956619636992,261149819783396355015102721,3763491271455481086042254528770,309521315283707463119884547,222464193916022786269401348,222465965307826231103475973,3723985993964926137249604325638,3723985993964836027870440345863,3723985993964836091648558125320,2535603467923406563660082729225,19960030464274294592935707227738378,2297844012811094458693144170763,3723878398533908750318340198668,3723985993964836065257055867149,1267801729533547841065360969998,3525783811222792113375952392463,3367459261470054914375728943376,2139310312397661472357356458257,4278467070700948196155867681042,3367459261469784698387616649491,28884102429907475285752259675836693,28559781940611000341638938524406038,23123214749892437849155330336510231,28558890586300848794992708804432152,10385831803404314159293547470016793,30911660032861337989466492813594906,28884458940920835214720812751180059,83085918346450797260202226562204979484,26043852017422370636793523790074141,85080734133473633892225028234083619102,10304702125092351345021214721200415,2047223800130499284337253994523660445864224,80427462463834197409725178481660711201,85080734133484514815455886989712052514,80427462394501091991190860925938225443,249922448552422044208484159472370602276,2047282288028295518681825068084712668156197,212295400209466024336826053002108006770298178004891852885719437606,11419310151569972006240404144317350303599644967,32025709624505047568680,5575540235169884891209245309977396151990014251,377172654385342887590751910895560410776045734207082796,730398602525105802586836620579996211694269738391097681,9317947074175687476032769822726045221186948970849258361171,111947927892,105503969621,3891376191272145238,32468593693245193638232,32765308862096431927642,37780733498543997505884,303472260372298475667935582,285339111073832814094209376,261155133040171328833474914,222464193483615634893590884,286547592640418585009410406,3763566225299019050816625332586,44396690611808064107933989728552576850598483366662877447901548,2535582907033158461037272191342,1267796893830773849479407358320,1198462580962231474401328517490,186766919199930102154062224684907024755,615302306143272242577532168291425498747252,625321463201215416383265905981741268030701656706474456520390529398,249919852403992775761147759165726052727,9817855000187427831535869195473273,10385792160306032874743317551567227,5122692664909508210271578138128496099000965895083817093767753470759292,588077058090127572922502815432438207631742,2535598632218290407786259173759,377161326721770283329869258190223780012188969814381020,3065251509999722593122141158843849876060144474692946153955,10393154580743228766398422330470437777610134008,47378386357665455157095050408086565867300027499200466906253972381949907455]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 267865836371728143529658341771305560133002779527145817722215532133586761374196700696991275166346614071326681329478183344922637626050145842605010895555402508062566130087928756934697642935916608745843393628917700489442371864139563612320727344592811882418289930703177419425216185369617079833568972972371970517025325257088517603404986774877650118878309036372940503591875353042691924524900265314024027744170064537900329044438896345769229161034986211211888359426793317893249008094931964266299196773168726330686222596565264275400120887259502793734732595533727646046564742350222301974191067319505506423567610514445898769000012622235430233813600636697099716474571389150647460808384600927950878692085853149674358891626707447608015205077286016006549695901283282682683525659074003521603635441744927732033550414253924766804585445208578979228369666665022699360471296026584149869517155431670469817381847248318808807913960332234132495187620406850599501899228951439987941622790788246763573488436013481319760869450996926060373146699258312760959960241093989169997608129454752261507029163812675701634524248465257291626176570214553437203449381299503352494496051503612248687172035352488853036331202355826581771229666883163758694402745740030971408346276557503316527064455689082982415125203525890034460497857927605067273754433172518796339782904942136308099247111048560041365452192295130236436206161182849599377857416518768007530262235881092754767076319679226946397485025486677499661639122484647112070888608489100729475706513432324639141589242023498808491177784004415113731384622126174099558465043390601366452373998798138599056936878756314166625668925586192211643333634453602922134914096855195362937761530291057052996813790085522421020441626479161482124677134340601836636921012602840423048727637534545352083963634472211664500995005261232336094146776193073777741461336902901487110762989575334234964679174288127803178519064678823587104751140732767984353700525049182929038428777614126930171985923318014388576562519753953006137022075227319480940776831933220350705384309905544159560452511833643956774226748116866435637282871335440977708189816424866697207502589535697731301072250022208164870566869777253990283016087230659906895528591718030334158451716454520013023890842289477024288876961083394836868736837990604758903741245252971671203169538159513320463425481268639156565095066803961320996491879473130007015401951908670947274959759132070611283478927843938870214164674070051130634761963523681752762387860568465405841420749176639225371671860283379023508656581471425693016650513736688347014551420250911742451738350166576551191257205060609933760940029010813855084719434021696235199130045771608471105277473853727910185048404744295860183522788208944370113175279866832891171923762704799051219975523084093360519090719652950396077489077486251549649723193597293836871026334497947453867382965827284444576725612368373761345529159412555891517355275010776353629157073276403135788856771998637940905297718506762025732498179181696546514181179214582100494132230880854044152436499078280407988498240907398458350475559953371255517041846200433002020163202971792087315677901687836427252046345976164759798123739559646715485165646838636)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [295005056259649692946289201,27666464563740175296339029747847730,128623027654649400329207783175858785424408533029433,2060145022143088970226807100019,2436544082131896858645331497589,22717170333582096533880294559306363,28558900509164714133658722028540593,2416681417779997295628741399257,23752211805447093244794477452379356014888964510453,295010369642650810051089145,265991426019929860462760699,162183341349698050092445177477407363838,295005647204031172940550913,223678138060719571755389706,1344958095141238919487567035523473047606029,209003386071877184153489060140427487284429497952377706362840732547,209003386071877184153489060140427487284414990547376411234881950596,85080409278156758284847944674677740423,282920816586862700989272968,24307684438800067936584382365120957282359908998631357090812873,20771604154241683505321800661095374,2139407028233919880201621885903,294999743326995349807453137,22499486784225435747989248290089343679698133543762947668890606,2476167837747515523350016709615,2979284756414881531773541579061163682246410466930520759009070184584186,93547078084421390651175905150539853118648007578623]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 50551306817913211762515126395033221781498578017159706992104087019776070938721665855754714455572767247510853424162344087498800741083719032333759578357689653636681663621002602288575536439864850580163627312887685910524993571039607723965496826445591792401582825769056609525610935146927073659665802438441802136996623391884738411512989778395637807080722307103389086462972621493596893722157827289540985909119591935415580732895162189977247783808057436188345088299649955813827030555466449527706395976697499240612227607183791173806469665724038202455975459794001442349307562600442877457053554747199474420604123124469836737518062703684240159812278083785546114437395494450499756875542886556212217203291706373540296476808784625002151692888363878630219731608491116441017611338817610700644606124036274590192210627923149690497616137812090603345228314443098917204144789607835722411772419995945604021101094525549945216565740356954033450900457943511574975158073090664617659777756998390004439476742406558141621680381683395206871978928360539915756303069353270634092505888634497784510095123601862789225491898037107484267670540112466936687784731381837388637712681052969145393616223171427876494688788721853628732576922975220543465749111722975914237431904097444277604416739105814553918128258498264724694874584959627615054749752477530128883813194515114591020200356735219463618256686086794700494748922488632888362508509289011840470161260123102502591132320889908765040442326139309237719527230894684866551755430330143160467468368647550622362590330036814859915075505171684211825265376154157963573814479907397988531017610644879087108931362989586347727905951338316897072195113251485891738071257762491059652052876503052873103052644867965560972706922959874242520231450139727609740513721137950435296308579229519667993310067621601171596014184023501940050925267072678465594880834092633222604212807623981465448567305785039629726807034830299930903191600205722645707884440591377237546613151842147191500742983264126011146210499094826724419707593318457770539409769905308290216473322759207397439878201287764865592387970714159541124679032773778424786196167528687042072039047081897308707237175971589836053316184109284496227017056418025840244719449936036502535923099684797257024465710070167424978928011506895670256449268324012686292079561414125037923840677063490503931458524068430148758972425485846976528580398728139747780711371773693751450400706174897745058993489099344103117072984564784501546241293769924035992611981095603610524956023786228438975509769552618242651876694441685477829339488166576105902562965460419307215444795328667248748545958077668060872563993275775268640129720823341078070840436911844153650527069492737913738947825015972529798600534352750172936255462581188293235139919442161573552123564382739978253939115333939068633005331352233466650488551245460305368104275288301360422390138621408711587694929023548)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [14026033732976743043183667269855232912771848682544129720792849841991898212,1238086333625235969100424729830,84416120086069619604328332739973502193,33832327020620519832999479015527668,51428000650054245262719617271839553567646142347218951908808080,2416744296533159259623604245924,335264093998237054384286564163601705925245260010018274,309512755958428471849014762,11419005193429330775487575127365211289272899071]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1243051777763953750688909875467717834924338498832466508209628807756452772584517149096122058632935525876511213736488666253312226789253209052552683450223695829811411519118222646753801779917117412648130535786929426864354673949372428272085568729914170893599548769250558798092979280779996426875549095572100833279445854574766051185822276919673391257423734174532516407510285427212061107232671361898488093338115966237028192374987351364603440002156504657632082217953527315101592984726858802037279669285731715165992956909430402179579590152622385602223512227513824256981821557995891921498528241791383748648520326769641474867272070770944774633773132933900047416572926014474146323659087742050385668077299348859955201769569108420846317214481992064842173395014785477506280342008492428901626997864170450109070446216208121569669297393010787830362119429208928438916657776418121613185944602298209347721253883822661722765276539605434336224085913451774262572126838175518573261123396151428393342009886712546857264788537100982902414001318493091554264179689229176256768322726211933339998750376740112407077020584554167598836526105123358095929701197977568169834212577277370079912296439601622644069616869921097171388203671566912153506077766357348163249038733500931244907272510315133811681433445300677273194693043855671982499365228325985071024108813914268671360249615756464041163995685054672490142444338592145169971106135802997601172334594562122048806763922552094299929458209107971625522885426784021791874862562248554465356145461741175005428226248385298732122454571299797432683757045560636043684893224728081473383668064925933078394968283819663898660349841361162046338472520042889684688572611088901918109319864493015142939628864733179881027169364479235890973697104458120641524860276800242736051630601599515074662659296848175872208702608289778441702901332280861493956428819867095580479731861016351971689942126731770579589377824614636004362637208274642957363354030766625233314867791060722345973987660975384588492302457580098803414295161212494630624481652232620246099969251989640731261961549044206818595212107854146452285020304379933320345966838121297773815711421395242493381413986544318758244488122910516240104094819881584628826552959942600782124158230322092572389643041140440841388063977773733189775731162224770454038503142336519110998102903222922922863083224873110916231780482389167162763254448768637000647277197581589309368065823252887305631882575830040112886603917498993804029944348373128137854205644195880079174404864553826708762516731245878431379200853080441169053657679892448963275026459849939398402133865571349961869759611817380561095326626607975293833671708276925236661275176627985614571404735964158575694671167806378164983824782463063248198872473386564212696115522168682582535877945554873529122150241480492553561502204)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [295010370146974807775401476,9679214949694722147363090755812320948532139533,2654280067161604426718857287186,295009041476857592047621653,227296355059295987581736477,152879232176882277075528826136543385119,5122692664708346631784084896425660819727899480264226105294660112406136,251448801885115340576279364369481253247512173961729845,730410298418681158212733080619571239235108521703528262,3138838241301686559945455299823398362595114881894459037692,386158332273180962597550126776316080835894490958321663]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 352944766473133723247224138338136367563167826928937197985293164608591901621654706983775741688974348568568599299921215088153765490985664812343419698102487660343317899682960278855843297519612670335019425673077403801085787529031487125408621809563376529784329855092137718895740420487101005277679711135456317149450189283718984982922611258971991365117008949202368304413525227402497645152310858884669123533755644436488252867807598031646530064615444104074271218605954498277618076445134250792336018209466934077688958195651537776618124753485531455703252692733970653745858419186382212719421094476629625460001192619069376067347854748790548407291291329969284074952468693219828654625338866207519427898520262737744719881989325076345128901904300919990478617606890858841348074204721702499810258682786057036411951555148117079637790707297457380536458790179917602652537927574218398603210796231241980090887434554231698076826591162062858152507382473645012783801579758361094281705049274316639852038622478007561056857754333564015787951470868501531716598447659368474669582892031231062954765991920115216407289382062310096834198848658935672731905009886753452002289427310373437345513629078109433082709739662848542848550154609109332990289113562461356825595115840747041059089335045912532902220231763199433631146931235394950763567459584489266091083742046028959161479530802872404548180623267487777536910915386859766886913895548840576666426347870098669303890240416687379618491497518410044441308670206687944713602183043362797140910272763372971308849788991172201975249153049774937751608473565976110666474471709328948743129333591283520686233104877774630293956755173391738163809932330299157804033339833904450340850313401329241386143374436990638303019554805643572212958957604907229661541024315703411594269071667109671961814582892889959480962357776492648608306038801033019165798371845177254837770210938678456064366057193847436333969033772128583730245603716645060561175859161050477857111928854901250986156316623917585241783700802253645034748936747576194086935814618858629221455910584210802880788109802168347808299934577671377509666136138858294578644873844008166837615629796576680546982907012502253340962773243481357551190928776116200595048517119937459609645814240932779074410318666965852432760986757563390368676314940963345022993932159258764595028524488514314747131068763012152010886312422628540808732680444323216209596305516879602299969329803461878276346586716352806726038534339264685261281603439243033465077488799858733950637688526276453420007603368442728888919704288550843304974594909977812946444596420488390864852962913688827278888687044369036332458818350325519889662003240192218536078409525772811180588653546417811084035483554051115875621276300771090046434677893751064531877771166727904980136821369200678937793665840376131838167923491086560851641727172469717918171597164567031318487782)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [525619979147269,20771663611648759716404789316114458,4129890081419255752863257319546,34536322565475725695100,30694433823866618398151974471572008646077032355987,10304702164987346168193954175965332,3763491271455138766296455207063,28640030157249989430477396732696731,302259497341694917129951395,23123214749892438353622262155466920,3138925035864708898514706717976236210157019703749747595491,295010369642523277441128677,309521022099574049157306754,25713362815872733524202199160640808520725619867755470282742237,3367343200458796810097167817183,28271278672166384558320703755413574624026008255145521434616414960651524607]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 387467265648740297550039719741027939911870441795367283395111770518854148699318149456197097899614936404867441411243176731760340483208044492224117560017767778849912485371711743494566378461864887470214919492270943180866400823233326203787424658283961527219732320978159500780997835818258505540982100731255856371655154936640858862737206330183951771654058840599867390675027921261310529914552327898427975526663790710107724235052065418797797995948648964553619481816545723420519104590513955979693611584211052297163795314526314351356796766259193866491899526308439327672989625351673481332458849786688450355117571432610626793023126933805389438610913270938331033150674371813173698396712199883370603786007336005925361414915806069703374730790244227771346817263138041316453704125667005919748744948542340730514036379330296418358448342184421710437586002939403683957262897731583447845200286231964258367758464377419224771639805215507903225452199646562898074210045468784347813100981325745666783019981200417967085231883712300111967200589142967631858074163644590057298369394972253074465764808146751639530422946849856387150699305845242607625090841630977483720636194496718720569808144221552647253864582793892710616640341714399660891475818739020597044378843177739024529774019368332568764449715930987488650987067676487252452504084028028883054023685325199080562254894053410508385394393740458156894818230937301507758105183734630579676953695980120016002806505804187291057421945774233858995895485950896234899447900290158381296963125276959188151460032700598415503307295525990378504663241171422113095737535793216066672176428226441725889024781706425196747731671830315551091765601190950800453628709154905087806420720482389094203320650989070806144209728989174883077442835301777015555262477103674391175517742290286377515421770414830340664224457141620598978691572447361822204080716217893036146732629628074177474122650441917042503237567548719427255838992831542927269760653871090205775617398441151163188694275115326827316151493346195622550943852616872979675366250822832599329450430301471491384226797547192819632001670579708326789239061736634573817738297108669747888076815657972527163551029269285586483920715879231890642159151707689687192070249572692965173035729041216863491504813071002391871489928963039886265300120624359932464045544706795889046188888765908966563894479926399790658877225566819900704953350791789076573994789526525344046166447477319545100579990101615486249545885905793676013154976326237026555560165676372040982545326298224192954414955225542751812294646845207360727554532536580200071321288822679224963686973697770456880026056395706481818844450160879397828683127046681387110753308148413999071302824759394200319758844621365431523074082806625508292558898776144848185391267762054344605159481483789594595018921474079924950908041485180367672063702422982451185)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [23752211805447093244744959850807940803892999543767,85080733895791564791943529023392472025,377172654296139906796629418329417537685452288183163866,227305209928726561501764572,51426627534060957000661257306441996665346463405270487492123615,2139382853850444941245515848672,2198811229291168968606778940385,10304702164988674459927425531796453,227305210361142496621648870,36012007784290412420072,36962542216697501044472937444279522431416400395949852460506108,19797771156016109693227671639186430,1725642299074500113896802489065271150442747753983881650213270350912511]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1554208539075651073072545319796137356663340073030961790844079290268455430397706997299801986925122862594004002075226352153781224872878018759257441860806484048252725516819392026516040513695370525747509988013701109635710042687947640438305946754302921866080285896027348419154315842938824551247260414511526688460206331689682519272067520106596565744941456686595634916344541713708872304817549374326849520007516059246156963305087551349943242002815352162287504382375655543113906124915005608333563034206415909236223432542075523420488415123075730036622292888484591037689819195296707964842340959612801341736114733511402413337404839534285836495342387561014837339129414852413640357481114091434844222735172998360889943559461400410072005359220466036303476130387634724843648229221897534161705477692142249307356692840083171141155312749950014357448181720038368190099340134500012895749066274120694367167768774967124388471606174244692180976795575422258582514309332539291562528536178116104481812604781044941345342967971855492174037920140514668807323825626745303823156725162673499774797950777418635221236820932274222054613987999433320820976953701856525389280126152264350225685178482481273318367741188964116969742407922709006470530581288380181747216156362919807906842359302800420884858976798390096493053680700801309051376249942735074548093392585678001686062651948117793858671070669486516181115798316037349124086208370148208038192247112109480713640705317977390470864509515299172597598109265126327201580611898842374976427048340625449717492858574581815384765306228082791929642172898314870809144248237492941025108246955316957001617135531001740176831883242023466657942336187797366514211579704083997824918699361449433353797902984015996816464618779714245672507478216511196636588608703563388407941982503345242371989782670424448629334726895478105116172940090152980340330728438066938394504193154185547487687895518818038222925204509135418893590870929888824881629197758114135862144943652684624107095173802481723329607613839483486020755914298725580092225626108789761560603043810208871862960501391185333434634535207550077825226557143745470569074411634606259043990508558226621679945129023260683073668021949901318144993839220132674971843586230395052463187741112318306912684670156684857950377069323098837066287555904501998617662234555035767515065970292128410406477032989579896715177941954977058052917189655988031169297602271637935744350116061392936957424722946004190570897176124258889807810200085436457296936724228892921035856424587361704949788204860232454602012897116622632799741050759996285992921047596877046133451864167977225696567567614648510611325056756163123951804459390371322082211005866156215587399547272182227832221761355283912506156494147122057599713083749269829578105110862251891462550575566363831983344193526020832123112839073184973163349659045173596293714110325)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [205712376981766681382794604680796392712530578919532043420580633602,3065353288974861403471922252522314263962294372707294698501,2297877871588480788506247715847,261158969836807070031830025,162180744805114668380779995450946640930,2436534405707068896059181259841,295012731402225464567684200,231611788641658605631856870760985287437316361562124901531707046747916215475329,19797771156017879625717491373464710,2198845085706867772596064836846,253896265442083553451728120,295010368489570968790260985,4512029074801354319263946264813520136509834364524519939387,2198847497065253061516075752764,16345020544996508506678759015822901360959768413110273088433697593206693184,11171294812183555675472016475686352859154318280013091346279028370381301153272812723534,27156273680172707110301,1267796895159029499184875363745,23964561991822204810685738856243970841160183282059852727410351107496926663,2925457010531683615622548872259932830480284760064032824529994209746431]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2222969466888509719575054855522332897070108282923824039627118497061064113612931915048724482636903666751462869218653812932073437080283335930608043100010784358480357263408737141558900958003398706771215621381682270946845888745554340174526472173303131861480219718919131155539627147115811266217259510585676576835830304325249444109743998870817341090759011400887195143920130053558142883214748460519346626453896545297505657346397916564305193363349002140828476354879789032977721769512044775504954246210288893115683762479023085041955925784292377553306876301592024234406445251565289236315877455090764159398766550609462136330160149169942521286781245718626075149017730734244573717692719611407084714990485618292424928159478095737939872056791258916211253441643122553496144009287144417546200254479735266450888714441519084274592144824798686638580145271253782811223887993257556793113770549944377131284953814778891356667985780780084242936226679663338288587457629752101998773743535961428189642646827312915703637785386876435245633254211870551599441219209168085595803900985804453752459038209274515638567608487718927432262727134622969415506774249994112663177814371886958826356228834641305632454392858418086939428141361459538453666851509649652037599667096677691378868723248096204002285853324809170490985481708448173294834477731546930661068617377262729803599598015697377060624541116246139616244328828119296684741447890329201019465349162314861759478782228356489990745763703152326612748170626686363518488405702036806794297997013361784622931519933351608650352890626736669097751582105401584102677455688987399793160450141211062184593176965121285974357153027849277302582794413763853473431043059971994280432211969383383244273154839348875449561668925483948215043270626932840578227556480927305449790425667620247428746916130386312818073596903154161464131127032352821167724646582497330291185962233530481567171366673291931528874971852817938811867411397845228558763681681754646902431234457706080708512353130286867195824868972949590026325922367108387543406892527048669306941722392334775460262630116858208237290976868296477769526807199251014156052916609974570558927256258205860648750737145394784690071673131841642115279801372651734940253371001830212173966042859869538917188564077588793768218444745226793252641729950974283171131344594219882162040009486010157163724678662567949938565928959074807103221176629362342108309973844916090678225183728510417943747866645159046698497564193455248253982267025308161040921665729950354690445646143579869433420285414289937592200779073308483229616871423212478124508159181590873691047560590618787035473557507057663868948380256283338444104940405517298944138938208331936753467905263309720441108985526121239924340388296989616877400925556458694520667738035786200409202826203424628547560857294647421665629262505704637970669360962621504193984158320610480619660596190530507372)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2139382852078620761446905830924,1725642294052671597028030344658752642903718949742735193215649595186729,1822429098544362923278727667363,7359970121472647527230670983669873502926069471,3302799179102812532900241556164191196412808550069412114232865670487780,85080734133484514815473901388221538023,4511861450428510072606951203916270174292445378368737042155,19797771156013747356886596829601554,550784798322647985942922498950988262212407673796091718,12008543421196725100011542805438348,1725635712034123493267523670202563040440282422341523246748257908875161,1725642299074034166401036901147924808408435486166870136638938913628059,2416724938961929592845931700125,199031789851831198705729107675310052966348083384440497927520493011331805798309,178940502578043981342203851,124961874145287195848029119738310057933,23964588951767063788166948513436050226596806825870086164403026721000316925,2476175084216919693097187041279]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1363805832609861291447237416906403195992719485462575478635196392380452709879380104818629673294704607463545823279109308070440103959867170814853482474529746359837162332767891032162715549999893783123809625668684935603816424205588885421748365374967824277717675480712194553983055908013601443353066184168691812600375104994223376048638207023374123992590494536179320438322152205778462860966231260932155114581910579459954006284411897854649452193887349689237071576021080331696194410857823178877289396110867040606396819915418940593569841530215777929212537149260587080395429912295090450010840260492626522933747817617846373571109895164441471193119802690695893614367987973643962638690313898464393224935889502644756021148498263996090696511959187206946019632113912125771610926678560669152473086902546795893924542545988672705333048933819987099162888805125413292705752381173137608837849815404906503312836249364939620264886979760494786320549961581406776983735630882667566372565666935674002635514730504824515837937534002027104576545424848744104625814419747591730751401149149297274701087539976552488507207306522963097122932780847124687684463373603342573044942565368764043922447402725514600213674637544667853690248491782968068658272487050178390311844475820003152523523418732304809002054240310382995735119372156017074363509699135392417905134357033147088111191290512378021115060413714630165053550217692654206040272759096151931105655876352710557270460411798127401365696797379619091781201124817125459850482987397264404822861209865275695402793019986819414730751893444100341733454219926388770559196290658333050387191164880730516620108187202706970729493523982741763752353557750221850231679919653838870709113054634250696540176195229724380633743144512610608021861034912492241809155642942722616197805388101211807434340551827795533523240403806361495108539174757561988386940791465450940665486754951983815903208670214141835727901704880003513784605193957100923139554561087228748067695081033889036721723250542006850855425976053178512949935492117674767815817067231822187619730772974971661802787777973947047139556065526826848384639227095226251861378331878189357729228186816114659611510106510571213855435550858369468374317995108953734792272164846619542282472142664919239358976737110850537614458592065827705347189713602909040055031252388677115029130991560043686012068693369474651420491101840199159505105208941539115375037469802108281703932734216729891008240587353587784939159889274561111581562861501916174169646512610094705858661748715675068524011605712433819778997495586102078699578351228674437857721986289745399424803638410276752626106624860146301182470932444547153404492601430675317842412961784840070184158754243638640410756990580483231236554076630710572422050598535164600727147288873966350036242944003604789590831515277422270777924106809862343011709741408631680872980715087044934389113574)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [49013989061373500300773641453595478461813928522241658644258879,148226447592084869775325148184008679563,17039175239502735727575826860630175,49013989061368385045042983293381765564899421531672862880358582,2476175084216883637907594043660,2198842661361938574202359800204,44213323969177470391536068845899349423301761360371,43391250635026156000225714437880259438762499774645777889419767,421299389520744704865417549882644390322015637597031168431113396735]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 50833541241252513683200829492243834446871684357360846423331534132665866284160936981820981027250482935261097696003685141015908933245440396317291526989699112650467389031305871076073806452946992260076069049503085077539149875587299811809657519995435743233379190766972206251573044994232910049533882987891696951628956212629162385499712926968156559370908406436913078114055044861031311454545760105806915471264115070961364590074025374065636676835441142289287842611482889369641271634307468618145236740081213215551959485127934309439568661645563616302234376961343772083025131626631535115842191603174928469905210257718702401675537304373099552492259464281738343650227853088659686716963931564317638320770950802451242554729918493921763417365263468085833240468358047258159275645182144478844289689163627543611055329957433576428324392018686368812552570671727653717548477356200043755760984192676506635986952088421413296570411173159277472282504283467861165473357448273974864216261487882779710009658004678985803989447787653056246994232194156397131458008193097611376418702223753536150727364977746036001938264968737642611925796237409398980747837201433462006281675291708457007352148155466335764537564837022245796147128499442047670566047861078279986785739277437062863509089024859342470457160105669933858290542822014908932712809595214887272168853415025840916674333930261685891071921984591124162872710466705973821834040910900084176260660554600814172909956912562950143079987992965270294993228695505809128708661048764882493343627631278890322639389430567260530013967159162030846684893845630429111595644356121509604295429481993213142521551240242787369806267450353215585604289374120757481970859611100436286717867592743253134032183211472209741007353720081569006533587541500625001879328087596756976875363278121031255569615591203464196742408022972465691776393585210165089768604904233309458955397442233034798581167929787090149997752436486377420096505202336638785510332201569818261583493857372077098002544653605584557374741768583385772979938694214902102593361874449469969533831965996066351859748948799378672913653775920889069192094852271594791608295005877827169375813394321785228107898189297674867679985901734690249185848099594069335652189347404204957979327243951133414422291350372993688183350451799133333051206340788698877106310087239046547933598528931017875493195959466882646867147139794617452562684081429375268296445065012655139056677946238312093097722904720750479547212950343135546150835798400727173742187929572921199794457981944780869533649856874973574183471211714950278585159794338929526329137515219881296672150895241836097946735238839831816312096288278205624967486636851695375289652917321798520476462325038384563119687981568724100524519481815225345513931932217750153593533343886059724480244804804417201056270458841154944425672404134604212865789337921033588758896957721817830303253631751015688592422673140)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [76332622458579782772143194955087104706682942644326106707452646,170161143768246595071960188640453223151,287369589216675367577563159441536275881701015980270360,20771604043019327310904456863998747,766336932425644076751192572701981812299770163114959660,287366666124159610694053122827988326461421779490890563,6277389110091153169861527200080004866885227714275778683873,20284727295819214663316008589943795,5983149966244902509056724570867145503630429802816527066111]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 50845309784754327760017252046087487401920876019709747701605244244226825910316156158750775660311630660622795134987191985005939647846354560561102716267444193564248463320395442142463515578487923583435083410531416807144230444538198380810772674840933424040612551435457166864993384225009621974493200799573815109994478308591400568321721258343091020691152067018669382712733491438253151100647824271582295759840312061349063671159425909061707735572221501478539273411114705618832265236317904530337675926008718969561351521196686062014939455975490309956196656752456864173684628323046413016465130872190422160594422960594173465524499449970498026983622865099892722391264725827705945120267389072309039228853242063996599676438431198977439320054432417100817636826222656227193415265682568040229412349973282841031516381444322320839764666654636896271516964684723799467460933569712335000059318038452135009236450256848433393621468191283427252344484295017585095297409248217439223977857639549445064097603821059846103992570922220900223855520220666790899492957474349586359162077881421120798082534239865661257444371102820537428106261443199476716435838589929735489112318637301297640350218529315299866390379296257093970052403285352251711657974987372292913502847288760485533658290741832613915905061488051940339441527863701781283217833216564757618129439919449032405999175948711874875067951084793153424885621205419498274862857907721595504231898411230298228052811327967318057900200500984648265442244570893220860793327251392271420206847415700908649036495185201746925721494629261785451922602377764742214164527571461112074067813897765074628261155910626272975659966384241375205273512269831862018379744349987205105694448020540396775507348700672910039659105424496123689750133280451173936758564815741533615742030540339493839634073250347065644067539077574544471236447190539620835609189611751630336930044137108331076095017678553125741849169657044838459285510396260229849769496709779188384978021926456862984287443450004657822209013378366433959350179721953145130595127479644383970322052613482808495924185880365421053049950939626271457020253858788608994832068650749177602887614186319451769609423682818599573040855681347597921533138464118079429360313968437052651576604907163278202050441324139008009392940434705923264776812007719858996596170316016366884868688345611052079064035256181973740248937971885745298306459090735056086260509706531171839698216988929029366023279206664917218606378144710025106996096046320209750972621592987056750391329609960954970138149480204730182431652698470864435064462532577004699474453275167621799180773266480918580164714700159205054865742911117704711647899760316249616765707281936445834626317952764232249409448468168623392892849812687451470088785984788967966376099631793545390978652394171672350533517175618930982630763778090088471505)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [35078938735859327152763038641422580550452182967368,383166273804451405027224727446235853621009623535969398,1393962748367885430362649093452349230245011,37163507527999612795182436953912283998504025446188636514477325,23752211832674999672721884214170309116856099071282,559489227892136301294507938982754812476375233266007720841173198133,44397009370880561759723662737677166346332245984990508056241556,19797771187438735099141446534194582,2519856610794521952880690717669523516251031015907460716819085130923108968578868633,6277832097083434715859646409767540503133617506053284881918,17039175239505097126990043797022207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 815995941281408846741735061609380734386125949957900682617156532521187170749605315628669525222984829781942338649451027221649580414047148901242219234478089183244748694558716251283104913717602209855512366290178921949303887845240388854138079613786521108827868609531393436353595251109565078796214217391789979771546871752777377823308142107997020039062311577347338408850254779877489631242654920890811756764374597366632266838156662318543432588955793263585066082760996114613295278130958739921009969035749985450403647454633839109221559923046305108740409553230829651933016950035457557545235438895374955530008457653965019330782093924871364412005162593430049618224585812083009526371709419258960588486339861812521061260209272505675904575992851081950520541504599170599411643941184058266156456411969437377513934198105335354799214830471655899744957404346250782999254154799090263996283981322852083492122360710198998088549992081256044785148725123782929087824250824592902670556279462671520848050600970936207499048209472949143106880732427823000071122433211971527160073185804000628280127521059910035181364241948890327452860066855453259752531437970164385180267343999540131984725206672572283381281467916498179103266435369271796174177425994678636152735049904322404730472229813392484004092075814377231547991223851512316171030755814268615344899571858637673843066469402473186644808974524320854363845675225990869564842297196037563077599800814226207191592977919014762174391652803063586418707764013031309554432126503623658101949357223597110268440307297473477976305053209693275005916947509986694381125303072305203823872907429612783420101759970624498047865544630837287824687936268023059809408851089582734788360686221319297070235872112091649995227525317747502590850604649735628361151745896126358450149760001531264895904374883263339552199192456672415620983981226953523126225224170991542256379608777922007907551433824071268800532889127977196266267027521812261277640975579314302948618363020975539882390857071594247956810688659142247700067618537548263821135614045509845020377269931491545566248414334216796834213184437979922493818971051164846196182821488723965057358714113908885528484229400204401126591221461225762780026773811786760643701453706788324016273218989844536859978934729702002993964157615348953403268970950759033069807130679097034596584837230426266804447742167382244021271582260415433603314676364483535678713528218073965622962242795059674879262634501149190899799002296087591368306424300348306507055465683418816002897440644820039542283490929686686300771512871406158228602188487670176379704227686203637403096269084268267192183640484172446395103270029171224892046329661810074899378100576172650214678486471217925146192012496791067699278655646453555005284649833583187442471419536223799581485130218216476953809875540449566)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [261155133310233358740514327,28382461500447428778191036667508184138201635159642351280886566931325707833,28383270394294340970013981311800326723816693223549807203171365428094494359,31790560051864795586804747767810943756226334746421,3746879128889968066180660946236815261045286710,24990275915937265271761032919574328,2535598631334360073257547163451,162180744597126237475716571027415820099,3065329343732213779920098648335147328045978931462394013520,374179863470856339113025631125546352942364291305498521,1393330746615699760845100034754647376455140383151204364935811183409962506911147971,3289324143488799303742391510214837068162227790636195555773503494350830,1852894182641555811317633653461641695091120158444461670787375072259865893722286079]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 33364224148059524895116119214061586027824814553599738748480076144882909135930959894056679223756396950976152549322645696248444443903489884824789179912534439460495011437584531535846943359739460998252032439021649741130743603356213282775775627387085294809672615804464893244491394479516170131553931422071307505057283149722196397999183190884467285752172881336637169558356731831841434650929644965343617716793821807590568033405942988374462010403813983385467728666522769774314249123156397078380806647041873361217649944991171895451886649627540454787684774076016459832741698897310574031413659329047097851136869964795693951654069010802182849301861338444756652977854742260122345137960567698170260885971525101801619584132119778772993315712342397094808388511173376378116239979901430206423698499565885083935923000561144716508489812863701951009602853605826187929249617956424631843889708344078079566824898211998739285019526536732549293762332002284973638725367489326887264573002757223606704763836313664389680252502648611771946954948098127926338944457533832445141436520934036023812093649495817135579344672110530908582661373089131957619906026916247312816831840427527958496311630989573631744522418771897540250821540244946409597244524098826757215669290932818517214394211797452246511041898015423802322956976065558110214925747627121450281053656898643475003344003565927110655009289374222483051196849977638670054578445702083424677144920429633768699587080475436617821496999460304742807102756735485263707194589558597151203582686670683135770161596520555804381013936524933294513732724553720773288620804105221841783049866355151844900215693347051990304128935835986066426731371517308500367831397237096357565729881380496438177626902229187766303543804928199474854555690618081293750240884021187429208039501700742708547956273502988205881098667796944152927806879654781494821250259891553051592552123949588157755386145115502333429837746040630257925951262341410809278517772118528983746593920253282009197907199247077482888330753416651006602718285151603523345196758352724955898235050215994678185636909385308902889358644507692952060193737055269658171681008611145099957119321485579929914181773337154824395420373547959677223487298768069709355830115848241615680951598923579344908706596953314515055701165713060301447768662465402616114772306341803891160213694850400477794783841021633238639606080652347661083449954019237242590726543051227461059382044300109263206782229115925325980939185458118593783855790673212583056656962426422588870577720245987393217521393524420050697826961314047206879762366793223008908965315661138372468632585793924161734421426792883490794077649191378053813607517413503108490020681693519063594946550648932498165601052366917641787379330948610373909761861214959211257449977065256199753668987119205907528100290501213754012762548707044417075296524600953)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2416724943979443842336330508373,170161468306621801532326334147916163346,35444314145192052882313950177899910445560303642997,3065350284126379964868288268938226812541632838267325311453,3114405127306591431175965964471741595584847623589997242853,1725643945383213090066820802080902207834958952056209839679263671249391,38482815602846527826836684490153853376497468280029601535764256243309645408242420571361163118207154592790010587647]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 41319833301556268283720744589597911274655690194636719121841605593633488310738000582864918212367431668455486379673691398972696641656983035443190099892546390852538817974016559630530207537397866925623391596261680597194529343395067003410816141085279831136566618168719045940934977536715614973768939028365993396535079224860268735079083021316344354346698168159545141044901466469450649759604928847885974875245811170670308270790095662180513117524087347839355869313498791248811514536552728509888356412200961667930854984945607667410967015754649163947919560589473711739809728111175475833730336589445234138149269789053912190142188422840965497217865635325864629644370892487720748045976878313622811497587093302271419935082167386926795514409659465201237239773957755126378731926243755458155944860668028998120761381770426823993108796228325723488695326066632307556075136069334835103981431678425088517120078021148786742103892411572446900329028105708389149961767104402295635179634453343920157570021216321220360130186133292602518305265923930060995434447631575253117948195541857543760424520252964465416695283747943096040789807624994064433978426152323000140331044139935937188920991059704976574223353304393136322077014099599937876943005357002257549269687850295176760557318820907762319205288356482831343047178105165001304953121233186173575542520241496317837202227547867428798243460592701804905202447014994189202079906010801037527042421609830079085701516712142635207457690824120743956928737763123413398194998875906942284716648568056593973256424646622966298978133406065135463792936056370266213222127803553068917611256605184859362999981655390700025976832001361988277275155556863666458109348220181652636464747489910838718324156073543834904721984979148550530340989664066891523365032351994777363515820924220862664124902644781571288926098830136867085019975490618313031959524666575034686519295346924006360416046337695976558834090600550790319886296612437055212444359429023010770329925780678650740759780764163184456402352410101899680488162921929425391333801829958600298856987298903943262643612069652370241999729907073281477950457929590315144092497003173307309085698854663851070540133209762560333775194345413107885147239921490782034596500248931618618000159204298250495771133708184175070429193397010226186266907244097776691339729007844014878352023528833387392700630755112030828947495327763386531149635683556151305291756578000564170791381033795239118583814354366994728112180356771529438567405009410417569566236882156732539961352533779076633984734453422480212630545500028853857061975235067340087687266487728732964896369495573323618632541409053262832399044443022408168824285473872507177506073065334813338612898638275786090736040587734097446802051018890661982460786543908240852893209524857303791247393155530074601240928325052678959991540112294478018789)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2925359925763218527206823800532896598818886761592731426558166033689197,2178967915869959563756218247873,2899439917657115874592984530047218903939476208,658562871192206088920123686008770672685306504387422964,1881862310573575060661037984588,45676252865094767958133011612005170036908092746652,45677278699373900366797522255045711861537367845810,44214394415840688549959062207796524643468064517047,921934235249058782857042012994377144137056596896705465,2139353838155034785222486682554,45674825606508373715407760045832524691877130595311,45674825606509703186792460205525473586304426372092,147562076963274022203500987425938271231]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 31575922514091767929507115642709125222531522595688722588921253822745230384794396815549260185127059486896257351923311422808479866757478235525225864458672176222599134493770001812554847825578067587372443628350610358282466693716964855433757077008477701623685933771849591300827714019483479610796257322744519980244983614596708297394943449120138988368542180101832693984715588225701705720737254916817314952576600727273852669139637191634204068940583486055000310343023643026013824782755648037178451700564741164992490236301706378895938515268623941643192129669225131915804504166042579656340766381592636350792347377664435760836708699256713792491853469045023003051195716530775030124063201094432417368185578615841535448561715583651619807793272145928643053624770630768405421061713747710219388173135706635602857731594682651322951182256683448907193272407156014282913360469430790434723052199873360833891050830333504636277662250294632854404838869786764966471930674182813421979678718089778241798668003292037632159297691100941979284830685733494744217307793941224074982584461584281187168366637518280223937935466332484759188586858813245725279359764093330596710279288833849250540687319980728865283053058100117622220315006191129714700405727014194994997701598420340309092661930570313563942994692832239004087320366044885848197842648265161673720999224149827856675591894939447230553923681105095877589467721408159436101946296498665098563579019144907859636013967838636741491513632695424949194608582882910171514056462250581963370674394605058492309764248579485390716524221376428200450590608992490666657326011600211776163595572196986353029074889077746446394058448121260935204500452144110936457935299014797569551942201734184535535819608931351878929403529732266584514441923996109394690862182374681339576048634420524010843232171234793157617778750622477276314321229572971827492299274904044799240934315249860905663508710751645948177432058664642377902751483352820566435504156862324270960114937968118321387360311250844900512397375183560314027060989958748429773625404208798199613524362467382146490681622030781290725314061088242549311340643652937876240262844263907792358808927206847596480247566861705246257845356170040590247881795187932570238299345543720150845140414631750632919741265949975153033619400761353238527508989274239231392197378072254756676670728267034880326970345371400929740023872652057445923780862011554148007427428664618862185386812943552929534335395735736698671109676524450564986098811180001374128132177598538020186663772293404196007512380391565116965916949659848764975333866588976326329821089906221841425927137927567272679626982800385264385498945420810161334247176160299791649210118510203924512267140450867003732066679014473411663373311683181034429334381666876494989401041976080685751427615035733028329010857915415160255741492541107879748)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5575540235169479163786589844593980904535682079,5352532783184172932371232661867497289475878244,422058657020586515330226716979736153558517590226562423,5664743215963601656352732717684574350559604161,383155675776524079385579229541712323740689926317338059,47136327243839276633611444878548807711533063138781,166173459562939437397009596729281539554,560003450914339536517104081452247010280254356649203052514461449980115058387414436849729178827225693613567]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1721669772072741780299137899618002364115853542885571354315007932477688660024981802049978680749933087564975658574644733704037046476859453022070846785234838854106440755805612538238166537170185745215250211002733691403742938851115332935961317379238086931743516268610585436805321419068802591061335868632400647639874334776712954271707638961439548711627238573172056838743437708978104323193012820324539154720102660245448280779134369013925753173357282373046602067275767704409833423494210674154129276522757851243060154001475211097447222096498798904017093195004510812621831986639319255477551943056824749211775955614258648594006909989560723753568427445035490947229289490613599516044912342485479005362255995671537546957111357564482299379725935927717290410933452215588296997364224792962050579277243640483278699868743732871289142723095611527063822148847701982694258556931113146986791015996882634788567486965644606548388023885007786998444697763531751014747694741797591234703520486467710901228717707676516421311556428170321107906025342290864415866176167557626539712623777256523274587742652385791417064541223939503238127534990550616153096591543601342749049054009240584586683575712136764065274881916243433359653943171743524232448952524092417589278590849134729073172384198956053955161174710800934961300541477659196182670318355959190381511479889356184611422873040617028701858766977517076316893544427498734067049991969285649470858855868761360607012700675803707898807755352687243923265439172070453223072622425516752173074141489376825684816971257407354804967153798783688336603158400159159155717329052965477719378853288956445734762010357332869838890859443093045043411885742689776986512115081447644280890830222975608313432771707901511577020571509178411117690558131338625137296884176180101835980860596675160946003241807512459277121245161445404987018196454741452567352373044741366613452767628407244562411356583513649033635531957882249364742617301207407642421715498622816480016791050250496459046779595121101664717782776062921392403512675440369983996755083736938447765095724740194248488060784334397214287302994912685049710727040674414506693161005445216261065039190269727842973183261468581550520090263511521843901558454939315475260784423800296675495455657789956931968330513003417998016796522103476880301853826181376045759635277898683960162334936174356970756417948131714943026497392648841138520593769128994558615175781947863771315791652949994349807313749137410354455334145912319889421056099410305482099454759737706719845468695288858147141587626174206453336166891044220166140827405845478507313217903896421845708850570159861102806109432708530481997302525701975605805492791647422447832647607186960337756441404702928882856053244444951313722124617085641803219060697664092099217166145290957637891228554082322964116351264302200897360087158672263071989909)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [353935536823378402661457059544440517357424]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 369 s47 28160 (Replay.Compact.unpack 369 28160 71971122576391053849983029293809286849835526124923621555167124116225639865360946590865304850195729603360214337479456923010916377287289916959856169256230899576986881304864068433541702938605225463422433380763235260439411746830691592104633016699520367937675670760558098791578851858716941253119142888217615032432948489673718612460929868335662498172098051079188165661070328462006930504031172775322933674126700835975161046416045517618924715047843412151780495541406623111637098940874489876489300423326439984699753304724314772993184042951699014591981850707571931889166744715502099531870679887810146706638566238836165625227569256054576875668952320832719598921032135855363083952472134329061053066697409035406381535438678884021684935737604110855560845015144170696240633456727928719969036043718639402519122075762038702469157735805969365830481837529958562726303015794138710742873892699180800447203035930839973300502852551883221276843793307834248810583335249332378258211428652635601840240254035764282469594902111360638592149355461951336137946906371985181974060651331966537061003581069430685263548282147819852659723922206115030494482349795856546900268277369190474948077534408642515835337186386726552896305633474613529392241012648241588519416084242365714473682634987532173033127934058154879900501839477395746373244892153620272885111216596329161270760184542546157621552868135161756631721404856334580252301325207875081201791911983842350033117385700228491819272313579445157567958447244149523646278899210236768871180280527600091956320316313519549982033375516366854104843004514682038281378633467476942441818365258241632844693576337566485910988855254158346021380114415728883655169891328253031063279216912590070908414958479231125436652260438574367166299617284217580749958589413007190031032395708178997400742691597088398023303902247184224728145427576298722305955182806184411843192240049918106869304522529780550711945293821511688832334701861834178988699091857835710843886618975086358868493396361698626420631372806654430474370100249276714754253678098119246503266734172589371100)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 46189270726913564672 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28528
  rw [show get s48 28528 = 46189270726913564672 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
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
  have bit6 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (46189270726913564672 : Nat).testBit i → i=13 ∨ i=19 ∨ i=30 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=63 ∨ i=65 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (46189270726913564672 : Nat) < 2^k := lt_of_lt_of_le (show (46189270726913564672 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (46189270726913564672 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=30 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
