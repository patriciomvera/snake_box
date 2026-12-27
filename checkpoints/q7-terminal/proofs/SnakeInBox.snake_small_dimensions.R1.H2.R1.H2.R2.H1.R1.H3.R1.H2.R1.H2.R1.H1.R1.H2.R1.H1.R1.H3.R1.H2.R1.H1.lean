import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,393666775060505,464035519238170,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,278079800105610851337310241,389272487235618,406864673280035,371679226531876,512417789546533,406866820894758,389272486318119,512419937161256,406864672362537,512422084644906,512417788629035,244104736247852,138551082061869,244108494344238,244104198328367,389274098044976,420060960624689,389274097127474,525614076891187,420060423622708,384874976874549,525613539889206,420060422705207,525617834987576,406868431835193,420063108370490,406868430917691,543208410681404,402469310664765,420062570451006,28725121087,3268289863133344099724308058176,55572860993,58794086466,63089053763,58794152004,63089119301,63089512518,282920816622902522117689415,178141555494984,204529834561609,459650896138314,486040249208907,521224621297740,459650894303309,486039175204942,521223547293775,450852653797456,521227842523217,486039173369938,521223545458771,178142092431444,208928955142229,244113327231062,244112790098007,244117085327448,459651433074777,490438295785562,525622667874395,459651431239772,490437758652509,525622130741342,455251237245023,525626425970784,490437756817505,525622128906338,490441517404259,486042933760100,486042931925093,490440978436198,230925093015655,512434434576488,525629111111785,543221297156202,512434433658987,525628574109804,508035313406061,525628573192302,543220759236719,525630184984688,521231601340529,521231599505522,525629647851635,525629646016628,516831405510773,31947657334,33021399159,31409672312,33021464697,31947067514,31946543227,31945494652,33020809341,33020285054,33019236479,26577834112,22281818241,3664450022650534889795930886274,66311590019,67385331844,65774129285,65773604998,65772556423,67385397384,66311000201,66310475914,66309427339,67384742028,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,266113222611094,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,556419732115613,547622564827294,547622564303007,547622563254432,556418657849505,556418657325218,556418656276643,538822176313508,538822175264933,538817880297638,279308438048935,266113760596136,279307900129449,560817778692266,547623101763755,547623101239468,547623100190893,560817241297070,560817240772783,560817239724208,543220759761073,543216463745202,279309511921843,274910928015540,274910927491253,274910926442678,279308974526647,279308974002360,279308972953785,560818852565178,556420268658875,556420268134588,556420267086013,560818315169982,560818314645695,560818313597120,552017925607617,552013630640322,3723878398533908750322635641028,295011697808224143180173517,398064284766419,398065358508249,19797929666750622442888318721102045,468440545136867,30506893365331175986269552153202919,454574999821002989960433897,468433028944111,3723878398533656513547049144560,27585315141255268490995351576252657,36011917996005155180789,28883389355891336869634975299932406,345287726633212,336490555904253,111413072126,102286266623,36750057930947762262275,102285611269,468434102685963,111950074124,102285480205,111412809998,236619865813851644096680911161841193234,32470161148251430588692,17282603826867026243898903331508514,295005647095979992025796899,9501211932944443765789407658273370800297382192,236971304111765484544889137,3723878398533872666546276143410,3723878398533872686337485443379,3724023470665244109966185074996,249909873983393047769216939650610630965,19797820673622551787526058064613686,2416739461273719718727813075255,33207976841616005435718,16771336546733791791863159814881778714424381775,10151837178515426547203820084023100074241556477472681922908,2828570663971066206,43392550526511827632377478227595519529448819937198184817398141,112486027646,101211738495,3733781915305948501027127824768,11151728447728343269381988608708802159084147085,28558900489821163059899554081837455,3477198968457204112,20284875877634163164006128634532246,3763492480381300689685441286551,2069153403848387370242970064074012760347032,110875087257,94768959898,696976719776319439693567222224401157886366,3723986006510153318635075801504,27747505070471363116819264557584802,27747901236672704834013159349850531,177068444054409096345698414838479767071443070385319789236267696704785924497654801941434805,146230739131404318277010443529099055546,355471774035901289119953180817583971895295927299210902356776063441,1018641836589184593681726574045263913426421058126130171078337328485173747598850264798684254719]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2495012488114361900016855714269428515922935590637212430449911525115475050886245448900019923096661417808867586805729911155662283194751436991356557801973597026898611758882489689948218857753410671544287815959631429950992160554111080237498377525707890349528024840744484191191967530970118097289143372766347409541780366983681614012420057311749564177819140148869574498762455830933501753451535441514560617177806755845972721053752417815145508646325239698589698194478616251151467572385358062324644477265582916082838393263145326557077329516010089649386074470565297573969640689458125533155106504931813275963502034412065271012722559486592854998894332191256237167244793883181215359942653560350187366891261210662626974797379854537848958816942644547133608975401166639161135687401489947138457474872732714203626560294089917205992772849971952514634936965721201124348207797841137891216477016102976938926857920505060522228351401449484063757843831708464689353686660580816936446482175305543083004318749255572720756210643225746735852936565829561947249883258202910409898858594152777685839421467674057384410588832169542392227539960580163674978360765994421013850873135116948515123910714016309005335794214788291957859047845689828354296401833905093524083150541441119471241860023396480225315155820326729198090671768309083730182364820183480570791722744857258453186740053956946747397912471311538705004721749803567947001455811121158633671112172907991129462108191611415059405877094925393208683097456531220400633392569015909060147994437444536372665008876214406196135591032876783145484375535767021551814582352747823050385310090800055180372801028409230915165182610706416110917019531636755545788873118551555199717520360293018155214590248966775900097451696760000266908839786871817076087713097953279991960351766903770516731094574932783367578033156623732392919147134393154544517374167776052139844241469363677463874564458859705940552601396196920295698584190615572513328935200326901635572682275579945350562738636739488284500760072380004006477857753446608912014947066609664795791359036648801143542212033856767941421232496230794576550814622630860637556976737004660887253445790812316415808643377650065866430428713249012008079312893467384938485162045825579111846076386959039532995880568250215751392595047775842677003821506420237428094841855187820943695813160715354250498210708022467417945975586778010901814044040002774587723806669294146938718743344824838049060141163362208986538959114375282468136953786758173564683342242623639440902024073401065682568891857131798231099051235638230459127673615884520995319103160970145396783477503230462885840178850403117125295563455864876523853979951488248356031030219820733237964201589558796919792643215158072765379945273611766029560322342278761767358521142309434884346831788762727404637783558418861414263035929905078307209966059867278566958230100560752833549727470324707319126262420999929465844052525355269505461573706055453493960980463649449058059547566733906357849359938506739559771492564724326534945952926200228927567525796259842059032257829474223168194826796212265024610582414875675241935581149059379924954101133379898750201140358138124978870629058331365351453848954694757643051556666616015784391942032356020442860698894537266540524825799713974595834413647290433376329417824424552734145720415849029927508890743289126819275622108681325850129326609409786684568864789362505359193014693228354498034160388448914505779208174339974454764355690545011829301372062223879857232321286226760392287055480046202172145508598783763769683426277039347685152134154301640650386923872342244080239292983692336491328844883036304198476670470883046192197311865736868501079576968937619704324298248604929881606214188806166291329449647478978593396174013373381886276186357273541669289986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77833928154670248612776262283261557657700192490095,32470107067667943395953,3909597323735077490,3723985993964926163634930586228,23171650879269461594744,111412286073,3773395996563080669823899800186,11151728447728343269381986394721140575955849854,1911606726309908463647973577344,3763492480381300689683561157263,162183665868291610893845926274540933843,77833704945771102089349276555761063574478351504152,10705577402895226992347561985749063910454367002,637615174067818147227969140177505551970582534284120913,2179001770811017834515887461202,2228558062140731386156382589779,82218968284568326028752923623701548168118575010661,309521907741522755330184038,44196019560628196143535364682539037988733154617621387670426528,85080571636512317136627024050283910050,2466237714718169757560147809187,2972668251002508197,350532648966992148468143343865449881335753072601049638195470242772,257530126738967899341624278,76338581181424193217985042725941725599387664465057040610005995,16771510771305655312356452324756922656230216685,25136006153732624558853352523010398076528342013175973021035916820322040857839737148415]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2619423055672559138621386301693943356913658263808756211151417116350153952086861472700601090858510089884167480692067336840182865272340700332290799103318494873548500278177908303798543696145860483908730676308042579047685898038306130139819518372527272476311153184231823323563937538753284475611264224734811223772696804558015423046935961888703348896968805109159714120001626933264885791062923116617973591276993464021199219064443919424733047816181981088369305353366423536386004295776083772582049442278637533129622341485017333916521739415232179341449456840029341565618835962822511353419928320463462137640936813742241934463246792675108159486420269270675454200465228466875779714519408219169071761617852670217074315134510723260567622701511072459983565268721803111677407603944796720493341861263223122689792317150579399429457714346213800013042650029581810839558777871452946947605323971321986937435674857693115347236201954751182371007194221079093368569457346066234818045446432200869672101598765125351937606748094061616642299652566058821126658077600042281181764000750028126990116066776165996649798382790799241080289853567403735440952278980236942569460560913495767053754464764174384741960974231411826586055365258811400119492406994285979206392422214798732592171386314508180429385701402965763338985132240454907724877384064566762582276469974020860483245003248808180339054460704412724233461650695772908136630018794095857075329014109849514269057397253796530826510818504097945447524364726645558515111406361847933133242687278173147191789409571318394767396677842406904567697157621327360797704994564465940167073495602594852554838385981466176197237782280511893475306438188165322589993633900088908030320166935478516388321026019784427727531813917786557618383378856495017329847936629598690764586609863978725903642705160217539186251152457132527350835250271002280339781993556998498072534506001892817420286045351447517692370510287294394299972257545087871514588639098550016308349891896397816878712451095223497067341328164408486553304868367067344891468088051235428813685059742413516693590066719503044250729070668586829574938265579082834528015415903788402549789000488314185677818448641222876148973932940142128262707515820258657040674632399072679070520700979214467452352980271224312159908097563139574492562459997635520655431592686312925334606272608089870194428566619922286213831986156228427656365323974125282691120113879764950369514280370048862338606892601504783836645585595208101535252684276564702981312970775948450859606856803801677929077570866989251933129508028125240658680563286144861230625387612561420353365002281343535146064894858343568249904340169133558878212429408559689709889631680269612211654011359480908186660773897835032171155907291617676705512628770201721273036514110806780679601238124358571935116936921449760755331708487008397258048568344070203566080472568954693894724)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2468265072335000613,3855294611787322406,28558900489820572764194748761084967,301055737060873274921718825,3098725050708694058,2828570663970149419,2179001770663443881926211048559,295012731510465797989471344,2179001770368223919152820294770,1159812583548944505057041451935964855276731,3603145811899356348,295005647204097169408267453,168166895819336577707059487094364443881,33207976830610420045036,30992789678531565498054730271528175,567352831907059,39195907319,319167042423459685991585016,24795162540335207421177,29517817253581004346618,29517817271173190391035,29517817271175069603068,30108185121534821668093,30108185147923100734718,39846372388271364216064,3134852824983639298,3711348761659151620,3711348765417248006,336094070185633119124133127,26861305980577678693640,31583672463447323907337,31584104822205959607562,31584104822205691008267,340930363831955191593768204,32173968282603196323085,32174472690159508329742,353021097515452191935173903,26566410312165588342032,33650104160455031428369,33649960036470056162578,33650104151658132018451,33650104160454225040660,4143711926126646550,3351060798986622232,4215751927441757466,4215778316257695004,129756600833309,369939861064218611104159006,402469848454431,411265941476640,398071264023841,411266478347554,402469310534947,411265403557156,27452034198080779261221,391706724319651455163307302,33650680691584670012711,33650536567599693698344,33650680691583862576425,48110946184425621394731,4143764709665117485,4143782301851161903,4143782303461774641,48701314078768254817587,4215848693592888629,191337842971958,200133935994167,472847183615288,481643276637497,468448598136122,472846644647227,481642737669436,32174977212080062010685,235322603574590,52243088967314674128192,508035851195713,516831944217922,516832481088835,4215875087778288965,2047375332365407694500056957029581749097799,4486062474086585672,30992789678531565876379095108883785,38223563444901229499724,295012731618618168333964621,2476177509891185314930331718998,2535609505025602480425011156312,2386981745581888718978416481629,27747505070471363116819277444060512,101211411820,104429884802,101557443197612856434627973,19798018802064361204413032713819536,37635699906033354151314,92082574740,89161101061869510963810177900751131330526265218479,20203696715578226576073574854596017,2416692306082340262381890442677,89161413364885015033551555561100745791989414368720,2466271564641497293737410827730,2466271564641623431916009690579,2466271564641497324523736405460,1916635794394976446887844935023269713548760,28558900489821458297997672529565151,3242866625989744096,28272909951365736065110213360956455038875986396418394887997186131924882943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6233572368066520926290964809506480149243603053557058401588149395456026596663573966632063156638234241229950547747016909336622620716739934770007685848789915679180725383077211675125891152977065782323599762790513271670926070586863625793965084778571773589704417179325324399078458822576631929237113445401162327297952488865021965865420550018986059153697769538513065117839335385216336344723850532676425189967734219293623823127040562830371261056435319686004927144783253573249761310091382466487378944296610520839901096195968368439489356671458423883036791203167929909824642041357764983126080528612357892740821287709059377191158350039241251591709871022799701152830532464554844914240076018374777426127975881789452878963091384486686461430510328898530561995471402378676366898057599979572117394190455597514379510577270061896882038945855037755556501390830386154701128486356865356424621218516532905943523201336298452265881746748602049655555408064458772673416304484897718285842841587858884673152264791752568970047018589847489668893768853576000975938970118899866929938456083075448197194354448828386168057653050816052450618342662544536268298289674835742171985650897438416927742245825207814330693457313119105344307436434185386815946091791870763344189385518648182014747756427517362019644456466628994821074124192467252716403336840405100511954661919441025971673151706943056741657187150857971988665611314638257758078079024863953927013368795017973004233777669127231664095854519302963059317049711479927589939179626851708561112832975914933349470078865474572783397109702491672586424689290466993935155157475516467788148954287530769499312159742010728785668778330551371994326664003054689120375724923835394300288195538273689824994603736896921545883369830110334082838620104257148314487800220058482833442251604363628849980155744473244929169286014673288961253478781548920898207322873174272411978347044532132970445142697749069360460316065830952792260918365855884113239823334035229015888668579879331447567146501425738971579637725776210112537894950787663848704107515028024263947691419748895896231466134767997879007980623823301532924466807137012980041187250208558837015301400905486971255260450317659873385977561959291662084078049287943816948477661096993844913160841778048030554789858331455963121253228196246533996868566686202463168826025985721986492641475180075504055646490934403990845745072568833609091415844162826106569030091334783222149506634817927263047975371532641186094149616859816699981895178415048862767686857139938801364991475198830238023845764407920226492877115263377807346563950417172913349780016217883982110780363475345156042787017427767422255258006175119343214329729931985261976185643705426852675278004819977634664831040495928493830879090889789859411819937040960896296028598680372270698401117562921181057892913832382807739633054154136501242665521326227260689292679423192226840583846258153795906853894064719375805716045000701203616169926998550327256054325805184330706012847238962415937326276518859416149913751737355940651378591892146124750775484748039102280292965438665563559714001713617271223876138388874389834492194095128014564386145784629313683982060115834448575201712437138492376500135527076482126316)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [301058541002038669656856075,2466271562427293443953771582993,2525699947904613748608421697056,11374692338253528000999674354067571808320525865,10385851615283155049269660640613934,393640733709872,3224852227480262194,10883923469466493037574479884568714329816307289,2416750341606096250388237948507,30506893365320402961618717065877084,36011990053599193241196,547623098324589,3981650504696469105,295005647258146966304593532,295005647150023187554440829,2476113429001218344078231377542,251482546378110312668206727,28558900526089675608296515823441544,272039746142385536235869847,113023686296,3496097431305398786334775842457,26615735857470217368373908220725567459778474271611784911420824641648694939,468448596137628,2416686261453242209024809801462,36749967902938632197898,278080538119499985328543499,3496097431895766654292889310989,2846466286233032462,89162349996183354617906659472949419061379637188522,94766929835,3289475540153602622677772299110798315190411214560875536283117023958973,8608964318364792093695503382267157236914362302,2178983636923723615076922333125,22717170354137377332263135847421894,562770576952741699465128384028367423519485891932100561,1388496958548881500465190639003944322734037,20771653702083816029053481523877846,6253330185464240817371232083086678315715722604836874557408,184031212197725071468675341895680193354504210434531721057039065431853410171513873360885750,37769793814263585336555623807387124909851048361772435374028057194341046271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 110759470972654859571827235806523409300158998137123483947519138457097139975983246875757567124661920827255986660862868631385467199375911616427379588893325215826422202183319155161450315956088587433282446635373721053356840849137547735784248618201977880274416375656097059855950868434012113378737624900796726658181458198771206632791730472520378464183574969055578168370905776158208565898053446460059227040785045449419509185795571984770619664001744065904193988412514666666243717159438147405530129272982460497851405403931837437921733444264947741780116454725690773784474673329882309766561353857391568291982291037302849309816180028276235932310935585647892125728575671313991846768757893752947290008983366716430172962440698885703210259785405473679981412703162942354596699860851173658094275701554784363398315830998035569559683090529772917383974381986425595811960133254194804264136926648962433939501593863108161461436495392880974656306526090802959477163617259039474315138774625840077404700389260040759399518234982721714710776277509896653794343491144818307256209688157578512554137251212047155847365786538617682048289557986285093950471475876175844637238159083154260665688174158523204739647692695981912769613229769194529687128623693395270992278974481771711480849215049867462776899218719186738074711283267013170381076146520215778956892980446378475231237064846300580215244830250771238111151418892284958766236499646719020586175175849924683418625111002842065408578060419998199823146609719889453167050444139957446020470432742856465431447537357354785777777181050524413116838884361905614981948095906650323580694002031433156391207604458111810198746773458540206254576934695879315239841642531637760297541751729326351878618896022180833399074449450813401674854668779007916003349100264920615303413609988271776040320361229170382629006320198964838519777822689194601366633558063692232182820728267750819073252088788595817751301918638924303306870138355427888088730419584692477468088164745762450900221001660583752379514544045664098593152002571865025492564973677963744494129973545112871800544960584529344193777639703209640173299213536916966469954842983237510502211730727711495179456773844054183368201038801790639223535119406895479942128550832098021379012300588520883490279005921646379094374520948783275696576865285737776201123496688563129175607885564557895838210016433649773054134261230187548404559407998459437407890343691578005622740965891855654597491490190390463896841565357008644857529495334464994562501840625637954226932534443435984458289537361846695207928954355412893936218810861983153931167162035165926272699894717142093191708672260155821219749672847621181594231850062165239942618443214583253977163527655655300119607829622588757792858114699668462465491669073190848326959666531413042672871717711300249411568288518465464026620800808528555172821661425538019818287660847291788538799062412239988486146068806112766)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36159455726247523817585,20284846161028591721209543445682315,4219006047621419924979259283636,4248716608564269051576838265013,3405101791461775542,22717170371062338806881139237853367,4233764126655846601,4630230433353636042,88066000787961100660617647260485692011685762963666,9501184684432953385364418693643595241304431010,297428516934245611226208675,49217700820213589117943274948918305747040751228525178482399675,3733781915305984529824146790846,5395021914635752038869026042962958704871384330700856039895,309521907705489559727774168,110339332589,5909961377589262350048887472152908730993534103561842530798,80392091041881450108127475263185435795619104496115,721430832225322541081988180095624238760575781148924415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2543206076330908397383737171676411869886975708373603961279904028169255671180287525767436696727458957653508560862979611948384166309806428957952707248464750454618652911903899696433473524328105018496820913101423701192030442775194379632309031720873304993366624936642379562662111454348655385575493093066658157788799482758424617283932160512385291115779045998222963802455206272260768798445673209225376251719051080711366268192434929612072435546965055943547042966779163173208622984516963206183179392304318279947652807507806560723619772855753699505308814213070083490568024125944917100411977147221158626698886347708695723891555768570090355562612379675610618287434479278433582900143523756898435017598177733257289036125940254355724989133900218228714962333020990963155696642101835955870310919237802248142907306241624931603572396858188542703298106667467270143875033173516880982571148621281510265118754946827249307754778014652421035098500260076577385959747754805361858873180361100394044831619041816123801851914584414229472393697965325540683416004680205600891635755009113569042732963901206195127319270357099130491008883329240782525828781796326057770887376418485518843101860467869147911251242916673534159779981450418200074151137142542627657930832282265755465718440200937176758153672705571727125721219687868999032154082024298085317594852715435412052911928364632363129645240747497474500545430025358496773600709536656917447125809235633528636851151834158381958034638116420532246302129689439860099288412908990509072535358824276824153912418891922790436464729401832899960545646337759094454144207242403431206106792742117630070129777371334378300294351900356842304528607238204191789812124938276566700779208616709009387659623947480729511962899147570373818159868781648398300867093427942926000597341058699544214360713947726719424567682619164381657602740261587592859762004797399851315585073022692596217655299993476341968782446666428768873557860625471176950179661491903636021474489192086263269457821147882254890955800376806297643821698248914391116518351722137877141839910135300227804587467884656834550571276141620631753517223834359825642888647305766972505400491707953900160349493584456516913869790835656096706676497675786526187479585548796755261859295157312284423495650419885615780002207467778710965816795597644342008154671040976388640750689522660151039820696143170851743954041275666293097985093009088875570857100391219152743994216190782866812948301850576160864267984448315841812034585649484953006208455240431455659685453103359181173548884913577117897607692250945663473003070275276589614933633091017875100445326262249065482001868299322745345685115724276266800653890337133910441080886313225924994750327746238300253059744795446677492162170400661016880212396824005271359344001884917841628316871611283089276740)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2337513710559841927693408279051,114634299918,309522350427347328759077453,112487013026,115168025251,101209381540,309517775202462680950512349,37783526058004213341003,114095856460,85080409446555293239122726224929233743,85080409416844732296273599627350252368,112486947671,3486308759976618446889656785756,88064974708647422748252021035327839994620538330039,169494257635361510844028435956245076920,82218968268214168490137590012742582294162635824067,6277859084083145168747978995664613333698520567568302414792,26612432974071876165585884099517391,5394962040201647791558752890484051636570626099080156290005,101211872214,3535711512562530955135843834839,2416692303573204730794384956377,51427927356705882385046604425087786298951405030528115104357373,696982703249649502434123934951224082832383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9773501964124269700372955405190197685560672560572536356198013971226108114204283939913926196415082358363287470292143239978454362895630010944954104643660553908148832135216765624082928846588670791076252749766738869327822068536414237711777892553142373194404085516664389216663822222910162470920553696275549867992499598585135044850017687269205631147181094650171867530805590797641121479518033042712726550959613993508432572957505429938437882849395743251697860329762197066752597235984996544050733092369127704723264619270589856668632156096508006271984525090830224537329473095366582321060732336342826082460980178696866277821864243990615542492758361077932209889685636241728375050123918981385869429744722443542942547525945326880690526770666645351173972759996416699031783582227666367905705311838780996327838220629264659489220136834165952519667684357754580557211175155712293066271289578253827457128913882746142201592123431385447279659651168434506204455965969750365437262624897780021069650880455902552818871588806184629783185518336222853462870770831794665377572490434129328937400978496885906677893424101763086595575816900258555510647491018227837726037870096720887392830893128561497345742708774244810553345724124773471184055501396104775601402909422304924324219436178800642022141623668086101268858397315210470438887580538730273316687148273238007906577275684596235532861383526500010348272562081213079225541503924001040600157243553859064157908175636036398899620045034976027201104901453019470250114136982922480798153527726302192794682253380790289290721330416119518963494605012625357286425070451274679457856087755178904108389918727292534035827480349107105018263916715352903711839476293697008268749790227383870087823683742377147794175081974995548718217437981246471108597085333236153671481983030376502789084836837115600070503222847948415620358767251170277449271700109196933808797063701511463241222018537510105342253516594058545205843930000688468572475132715873028082486868315699512399254630792478156776208096526955802872621359642238129849884587860210715893848324381327768855100563688989114908164116759860611896765937074173801776176253327658980230108301360984896318053594687138702088581953607642919863427113665341206770887150003485258281672307656440360275218516037617652454262716609418379734163506206943501454811558015838863764755783596552758283731374456681029016611980032323893662647857319840839540384989496079894593008462271529174051748548802135594249800819684415333641081346437976248347702250332826373235480342918193110093031339477933163124298401353672873140834204345197045644315378882165152393742100073801108868041019247513972128127160722182429691357519224855893857105816858232336250705013358304621888221084214542571012950128672008483278445610628467475573578412443150863837848651067599993844840833408578144465365483395292194553976466831439696652237)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20771693319789193640304440762833992,261155133526665655663467610,309522350427347328489659492,3783299521305122741461758975077,111949290607,10750118972354470776552480954805124926592851096,696978713942792046971073328147257774087321,167502200840368185860295686196086316433,2900663432448318867,167502200840368185860079440819627007383,233964330687431858985564340726730333668,9813487674016184604607980787353893743341673978,2254171977249703566162127338427868806782463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1421198068359433155654228431210115594966148536107478896399076942779811572324328505473556876062756525433984283087439242703567068191894246583171449818663884244187468382511290814140224705203617750693954889080299723939154344189768967794416565610296441172970923450977719086026884148594442926616591026970902282102463043622866199757024652609738954499669828347029956841889379599683573755122481694384429212467570607649614610024934945029510867723619156810330062231951466905936049807356775733485243418622841698628639381131581321372355334587906558581828690713673180140569134120683426927766961104971412178692541839380838196513099837390089776058961860778697190760467988928562566700973549062079493074933143908342710598172272279684746683248335569871082983225292937179423879302841462990473305485581873810966343051186201789296545439207769920124362008477468328914100522119340105742241677625307870715926321496504587161501925437540834334828394017500519891718524095957338824435861290535599389623708340987685976671415479415227974042658415399292640807683401464883678570003430036226865011850936797422653224303696081845323502292802608362533676636754409621073050409896922365888031512312046313448777078883751613829195562120467855500145148862585154812889022905937720864438059499112726065251519244915867649501887195389348942985947801016461732720260934111749861582041140668854314819667103039040243354761374153692249170124947070557779529745621174415773378720380290848787459757218800050216569174166322290020017653083494892369989487040409529874198809412130338714275950712673898841916332131609478670824643278832184509419785178105634930854156732372188530541616710169679861626417100774365342092235169650336850031653445344008281348138904497265013949213713446557606245799784968397191778050426349379437841882107542469144356413635352214017986288191113096339830235569429325735850442269767473980262303328168419311405305206095131197017987080335295989131217174349660970361034935775382556366794911390469391428831309057237425405833673979460347725100950397761341315410026723495531997850420907563537572787796713845094641306243868543338341620695788141258588071121193565304315144992997341100387058148538549086440837111386015073213554898157888832685426485213036913647088856256596094300840460361308158596283901512857402342472838816680393490859536672695063505314973521181576428362225354666968154527468346088367701782785299467876567852497187340678184109712787294393867477842145151409419467104293369918704750121842801182204105613669751891729678048505986095235439506837184938167133301017895926447303197750055078020442081967738181587847342104024569470127882697715966273143161199499838452095973283610191268367841724276263313106058867994056495575392011373484018256867090043629204053983781226296779138737235814960239872419728466641348)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1159786662710422332264747388614680710290978,298635670749404501880970799,83566197852299384379300882350525104501342407352206627929923184,20771653708129330552812377542401649,2594321892443201154,302259202013680962824380040,684574292732440867625741016977058823129931356506340638006843088651,308312096280054001072414480,93181613401333134115239829275640202555552254435093,147559967137095173201442305608042389271,5983515176145553587961698303743831407216922363413180423969,3350953018120904482,1911588588438081488895001272100,401548914943958206461443411312745354401557123321946797390915247914,2828579462211575595,2060145019929785945975986462508,684580519813557718308131685446057707545035038048767645225283297252,2139403405146746744934171713510,49017201555197448271644636947508617178043814573551364025688047,49017201555197447870149550951813508396281830750338565873934322,378161372546389419718987266700224269681628568025609787828577803549356189687807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 53960686150828182586175430924299720067613412066993813311058603051453004338477479673490271819205929127223086779631489253815428655089076348631208143862971774781465714964419213335839253581552400816933798838168403832953442084030130794408663360231520806840934056607953788363919385661863047708687299081375081888541324346914374155228277875792712956840942367583473628352365109593733831883616053486358256710989085542214304979829034069006591318426493504207181823219973827928023534350448579055480083666258332725617489393030449547735198735493956604092533217583403592518757924139703968232710368557058514074103122553954574590573715450869351906735612340817380151492861308587239595406482405128347053301838927960072929471291489295119092955761710202245479558118888767971813510281075718313896125052276820886578167198985844024459330149596271036173815739457440162756096550854980710446169221439915235945050278643854214766067863181138039744082843138581849423075729503928221536973068458981333636617928280571364010381120476517563523295554877419554979434332670194326427668432771561289830159679361023333230124618733014449367327759777288202845954609459221149398868622494611573701586443597796936638125830775073069455658503773847565498512631965650451689225804199526528775415054328040437627592950735274316920343026725526550186829547560504384342116109055076539271812970669640537874754048746436224895463543105939203075682071930524135926320356881036284368747468022136770579334406549886637494952954135948269652818686515354762656403313541024987777739683011058459466629884431148369652353922401863475487926002470337501088670957132049670738841009386239494676761526254912116216749184940502504082912204432945226405491920420948616907286271238209399616024629107784598111307642347722707510625483034490661605322069809721405558506134844334872895282768011616295120029203891508234153154525648762179954039925770754524794409538403870998617473355465123559875921669513338696444113535798871028544931459101682383613515185952939305754341425233343822330324895610294527780135546930753384961293470413568267798270319211497903281913182996701936717129602464310581419887144563831027937443541224084124833214032085478141541072065174115704463490993266539831576594750532459620149159630565174512204254677308105809204192881244407073147301370497864405557741351940251565598122916818467484572168981498981371353784635727022068860233412619852065541517394267011691791865333927540484060754092654836553476718138095114532470565168787902063330477764288223584556505073558398828368774133925370513269861148704428000345783387303653108565621588132610758332938238279455602054904176305775917318720461838385492694207945634400359295600887796570840861787139155970459148059819154443618757300274143663212812957022261886447142621685422667215967750888241580497488208202381332210606589491372557958878466963559589991614797855568661058899427932)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [83566957985053432410660590846213020575882573365877721193324631,301051014243997462827769944,30993433484732839216586597277999198,36750112053307322605673,295011697808224134318661738,8656304126262166553449275062318221505101878979251977068683,2179001774795568617424694124684,4610306365441427290454059345075301179315603428455091871890,3763492480381408787072151330964,301051014243997454774673557,421299188653480190467499449499923730697194185827223605507365871773,110876401822,92084543648,1911591006289756746950906421409,110338547874,3397062224620361095051585003683,3909566521305735332,3441099793833664677,3909566521306521766,94768898215,309522350517476503427227818,3477185772704637099,3333000191993847980,4558164037853520045,115169992879,631622565933907760608991022519300987166898,111948767411,101211349172,265987294976232021961908419,309521021829358088429117636,261157642067684695001964748,2149306924869202491183758713050,301056917958749768822235355,20528264756611389824956225522442464,279293744178296237845061858,2505885650621626557101383459044,111947718885,3441099793833468135,543216461881576,268413411801764561581711593,305890702523649436389351658,413470488450011326327759085,8252261282887261020347174727851981734891462898,3783299521305050677269577539827,538817878434036,265995560126506505676398837,261159414072083252744462582,538809288499447,301056917436268435808067833,114634432762,3367343204000553657863777165564,1225158100005898456216515513644431410602242,2179007815440115920856705540356,4053725690921361669,2228519372382433058706796978438,18255753396360871402773919924134152,696978715159825763332973810843096483242251,85080409377229438571186626491193106700,3923658566281550892597317580972216658683540697970408825110,1225163413347533729662726032347648592847134,2139419128709628192471013138721,3733769825604958437173826887970,696978713618332922894504009465717722849576,1355828522015276652745439192563917984014646,3367337156567550485514051789112,2505891693922505007149987012922,2466237717226872897385677889854,642530211840993306454961979872010243285313,143573906237714960561152654918059434307,78930054121324919837621354413115837227751898227014,696978715159825769381883039969684073619784,152878096391655033524834200723002761546,2828601454055203147,2079929089491877701312470163790,3723878398533872666545202405711,2047364698541441415170121905175157940035920,25070326067006705085971742876901719,13738402495404286789200062148796603257789751640,106350978452206496189985822177393942876,278081423725371495029711199,393664624468320,411048357058066173695500642,2047372673909416101696358834950747172675941,3477168178373075302,3477168178370847079,4630195248981483880,30736368480894544868115145050422930381693004943229217155621357,27585225974511820179247453560250862,81849265937146176121046244071154081282937022194166,1050914915055570513117286236304709528461823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 43433100908899057746011967168331904697630123660413126985322211545714260372292455492394489578668144623119067317902219958185561479812465140512873116562470054038164153217155975856523464451122619285196238012823257985445192159216505687042405886005097035006127541390045963403326965714813470729118283954757065621905604998623390091482572072676884719026457052410127104593769278062815113785970327302563076523551307432712333481084841757451074003412123432819530249246646097224449147916433434436868811427182406169128064785247844648655794249672963512643344358435793895423808362621120917240937773512852926367628152024937748192137806518439576332114999963541812000742494000452484778856993049153432028418482637062974981526296875894289242097716783964634260190726702334743050758848280521099594051559615055116880398589968791029974084946720801976985442807052555685165536081299668618396281324378370910160836874592923678210970941490321629371784769950831184069347188141719909228772430384042570820711571663019269401296818126351367001226624217050144661187514914273799032301782763959901353326277942200031466965375168060607010833367388102498181846460370963765891355869023028899942776149410406613786531918253106454948404608708283400628894740535689227558374028922902836222154141816433298237568502472654660878779061252772860177552144167047950380858076498699939509658844938553697305176406608636211751600937239239096129368029891068571186248524197801745410135095990637743849455782062467466762708121614413256035770702668225429028981383611996778598152352521349486474840080274584827279641298103730168612988674719835921526066303413311953760441710920805706292532744982949445954800137129756036433711640419989137948033895128098076861906199425624481773189335707689554213958916535472393954763244748662311214367507998788939572444441865366224599110733947030591850988128983653834707273197056636153189169002188749059885733901905562566519770272795445611826532929355553080744923746967830623973182930207354824861165487326528995698332148773709125002005152626235172546306167000839088897680870537865386728921247150063872471066121297463689725814782137516147574670101918231862025642658277569333041958299252891643556657076514618944664272925394391840805453269472957138737051728722449745698716745068997285667688942986541001605268988856879803371733686321912148471192961032700238660910897466919773679304046488987528849377265220214328463760451396551263491730053851335251021309691355766223781109882737265237012245529681730179325181269387013365835397203860714370046274843357845955081150033185834815489274979351737992273293337163658328260684262545225591661115512139286284979538473885669463250110823150937374565706497360580540368174042799306165220838046595813181631573725013996953842948243356258999707493097843804279639398878288986379342923361400333546885133189458217437612431886575255601307843442011138421883110400618043839264871084108336577734286711310734871842592817665313765585839898557607324911933738183566757573892560934017671870770849416844115744438726431418040911280815610348)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [18255753396360871402765121683366401,9220516915197674778903077953459662522977748595598535467531,115170386476,3981650504697389614,17282197735385591222415653621637681,141578441156060633921844136513476665907,17282197735385591222424451862405685,4053699299419365942,110873256503,78929162156855182936389748307086878670844729107008,305885389230775280165593666,297872083170281622079989796128226350893573331706167011730140734046,3733781915305984538622387298911,5296942208059664631142525230886770250450520512213317296749,18376511022304555741844574881851185563831673456,833096309763650192844902348486955881374364,2386991418316611182935186612910,4110115687248740142191721063096,33588541916203553834712629387076288,9655298583894582734454872869577411,547622561391300,696978713618243768242084889407971471794908,305894982708713084797330141,85078462236202976420017857306657694430,15700595839005427744202406401037645546200769258,4053730104537195250,305886274800611404637086451,82219102192493999659364072259911539739536486703873,18554916967939630531829125529330108263934960389,16771336546734197440055232848290257659450106633,2912024774710031152149139443429107735849884042897069545624066513838863,16309028360062847708611617916986128,1377619223435895677189892305288946981675800,2525703575124884535462131934064,36601799413621196596082,295009779743183624014013303,102285091704,309522645737434879845344121,309521021829358072054555515,30993433484724132335303426693505916,4269795122701575038,3477132993998234495,308309292032646041167405953,393664624665474,305885979526585640750293891,4053593746301657988,1393962083753946938481796895512651570553733,2139417920078073660926666220423,658573838520969412510801847421646871991635285418484627,1600904358339723187241097374660704194722695972297150231227002583428747465626788847,5149786700367834708945755204477231484751505361659878679545,143573906237682314693037578225465336828,1053669614934975360579103634234223916166667176430806015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 338208188385385595624171286644603105533144652179411668927939737460292925385512283543442073968457738299093028306245644281435903889989900978704150993834553484323682255848518908693861688323083117930904237686703780731215790181140610360297145962719353244978339936087965874816961308655782019611691693463815866690310646109447322089313415930920902379206371820825069991037768744515160066986149917973454553116038975150975511883253395347158593001181185619425224565531848279723348133412203438561052041606155867260900016173884887053202033103566436127556598097180191965587724999267946341700649157387437022434028177791073624257561288502510686169896589949928461103099843694572991312392156013963238257770759444956731887760084057523999035375906174057100913799628667036948354617021896250542470440523587195693966320798678863474716146359813748657646470492384443027796574077788553335383597106147976902153448237529400322139934983549534020775822610875936211609627372099290759256235769271701720153609610868754152535168553386147429704797998724551043587314618728872678798501305025911531992930811228470255906877174127883045080278323361812034090046634110533354151024595408706202870304346409315340744531693544916389306296014711014417197636706341906465107554112073978377747543752598938824881295300538376962436703491758259449354153568252211748518166978374542058987628287818481631304040857267397550115236537019208891429694459080779756677472620213595071516211706471464591486272931178684025988522887718385003441664221138922805773716039844968459301742625515603801235175326809306163209379244835132634596073275654351967691474601650058162750815264443876579352845165652957917258911395537430826442805796339274993699280125365342026237894641884001716410944428664058665867042393190610850773574709634224532652152731923207504240171692878465457417678260122768381467567807154740865794599447099613215789899391934478904709150625403864764318887200198298847005747531516426341554232734230116440259418753761265767446608050152104091771783796917455106692728620844604807578952432062670670209241941192874644607262652637318974954610361564711726699913394624509779364627723943532064053783188235771985772044488022086506906691592558517469358232778016912027317296147139127632976098543363006063455021571690935690261145286730532449454012386005155222091970180869838152177421925118060739260033679086918805493154948563052019795030889244944394788786393120003137221811442353550635113482665511325938774945050217695760113804474763084244742742247170995212406140145827304444289261922423135883288050660598357439392135725101779007708243623384788611047186849917194558312935770526625416369512181401451523456875628842995887156473581382019153155235983740318325555004752495953431210793265359206276019227141552801232795287483686894710511951464828521337411238051807924043672080535873429211369804192281138194582120792270009443800548025850197946255215346493038275707980195906874307898036041614362694825660829484962640004447182282589210)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [23744164490358671595307146256851891604370809019234369342829833412684686446,516230216621349077870453900,696978714916476474264982386933970236351631,4110115690790947402684741461137,268405146561409287078225098,327668424647884,308313424607732700926584021,85080409288095339661941498308821919015,9590137198124319396006957517606125678578804076,5517624555811862370764076325980261898219812436501646845336,3377255187534002279944459920793,10385792148216774822712206363862429,15255065550300759433314986623613685945437201827,305885979526554850129716644,2535602258555117275268959970725,3723878398533872664338930378151,7552811543808651118059153160727599987350610653869620471209,276871759909884336913655210,10385792148216774822712206363862448,2228535087975149991943422387635,2228535086202532927889262028214,15700595844987602821762966568130478438345385402,309522350427347330101257659,3050424504443899282153278154172,658851136975565636971691910924628455466440,116242687433,113020544458,9991588739280841828402494807862776913222837707,2060165571225781357523743843791,15659604967093457588579049094686161,301058836167914263832045010,3350812277410801107,225273113344239659195677427547145316397452841827561619517084503312513985291749,301051014117890070554486246,301051014117843888650167783,301051013685478532941751784,27499469450631614208308369930693313512737253015747504366358574762513999352,123845203773646146915908659845521083107620907373020522652396841028780952616037132190492159]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 395433315551816707353634784624111213785579068410878527782713759596672380039543781865895899693596529976544686475018470546590732846869291315411751946791645944074757742766218591422663141768448578283185564377666953931956726783094297196774493628547633756917226369775554736555185541705678253712023027853015923045207250856905144448403776364379631707496806770760910603416320561122513826731037260862450482531988401073501988676519592244376065800278092714499250522979794340962112591784294448405836255773134686626517708961341918574083820540482547306474502803126054578807553982128120214695794955139343730833488795052213659498483318709699225167843342947996934852619346479236796439749071598412944171678379133817264431563067187087220172738253562872584174187602258674837076885491144022539011142642038944524507839770538413929307986557176405102076744024547476710248090390622416022391536003716052199333178057743494735875585353022091544899484056711509708303476264336916111158030584413029320901209198638330345444548997966349435459894791423490496074435939589441237629510919763788345991794155216735420519730569247608700107943363757173390113860139358384787928614789530641990945018930083339897282576590447080779591483605697296192410906883142990407874924386257987603686061286799092091090362703168889480094589978545150805749578944489453296170939266048752578457658311688330374412450681087561416668172056812451034866838404817912039903186227647363163292016835116239321643190617347290543357382574735501000915717122541908391423473800014532815439862708059525878346605574767975677094496929286031076780167980861303768806198484817373318253149852782037162507513646215986962323334200120673648504865786416589186559256921175770437380202463490864719465336726518510815006526278682563615106810280373028533650213463812635192707163000724652314984143061569750867520831702397588589161119300013912226885201418961084861621143513732407523957475560368713219337305083439243716902688161441215165837368989859601106210798041659124678307000747024015797461714921068403551941502861166441276019979448852507389601870292569904027057824738409179959493766218906960028072298033896518183381953964970466086562061582081444676766275164967229084509500591705202939540361474826489723800477194489846861571743351594425203500192970987890321189859426099336818567352650605370936496523858199143174430554342557569411998432406023301146442699138470210869291807739912650916830607186039536301528573982497085999498102653306797869760053782420694555813376500352132290505232495538109004753246971170503738405156945686575105194823564352650099543260084749840368646954358904011237270806860031164262255277996728671022134940839155386828318875779978503492164447248481675683122617513025772624363969044207427163970890987155866872940235397263409882865905002266692889708331447670087035442345974617958345628006311636322857857816291086779489688372219975175760)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1014551350237457970098312213408127058825281535196051427286017112669849171000966116756758799876,229719520333741153487627816,2505856629907692962595205686825,2178993308330280545306609067562,19989614474413997514808298575411230672679159441663008800265788295110698551,7003277990314707720658174286684023948355184202,3496049064678757844438171133515,64474616915991932551652431732943758938,628619994813569410913279474578122854447455074192598620,27499159338842138901093925690469802267877091334657422350043482034568570461,27499159338841335358503028940074164231021835877063260268848046196404823677,142042800628172650025182608551258383260373668470237291399072991927826100397702,696978715159706898119611463301403809293966,165506411576917374084186690055894607506,3188933404172625555,2466273990020489103136084240021,4238861454876626951274250380950,308313423688925805147924121,3733733552221550857218802984603,696978715159736631650144885105955707692700,3138913082609709203313799842619621534688623656188282119855,408130330277129522549246171200316501121395634683487061043688646374,5296942204769813923716389674213213649960035224065244014314,696978713618332922894503631139159767918336,27389014549143529478963116692637975134742248361974413624676149182501005081,93547211785441432194737451414709401635160091404070,295010370147111160102135591,2228535087975149991943422388010,6106108826890461265988757123567874761146933386197116528450,409771013824158522389740740624069627846198608521631979437466199892,12533890028790420907279570223557358110561150811,1355848462382493110697730643467762588067680,2505891698350282099383929153377,27499469450631614281862171042337490264653081592133531205764203781596784526,414711545331751089474603158066681009551003853310335342594090411927,35569466286038946719641,2188929472002876404135522215835,15117993209320175345188424487247885507882051773326288969442528327073588471775552415660,61250230069154525034158044909434023965570472201873754102355148163754500318485423928142484390707439611,83364643871127541737835695500934220774861853963787903211186175]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3753137318504527125832846412699114160769048618137507476381786011682548616344857115323224271200356074489630234387173286869088642864171553801718306263908544414855777198573698481988318267560731998020138479616530703161206483494563890291829151132407578998720244366507812444509081094837839703658616011898828690103903303784838255773466709224849467224454266933288823671632645327315883155629560822140572333664299710025108599400852510943559452996494206437341025406935022085287998664541110657653680837475579011508040983542983610777763400078342051570534989333839485560664496585058481360457249412759281063081017485100126125247200324079305723426012432136657298735420016994464027079179427375031799448877493496166965158683481275839663576611071164409246646693045448810472633060274900935394525373224096259394062080821091726891466496753425286780814052273115132239157026177457807525463231319085033678695094695463461690013847785475126244578724565076660981766659987575962036393085827022728777296477791075124884093736223783296327785189760250586393297138752671965692760114272490782787810160625179076411807462129219178143574746962407847173142837989757046446868694555039524496561428706489802756175951176231410836518619841501772498414197332108393990179393801933687009910843199688486174655389701620122408400322027872157007495745652547732550819284921798336177015265397256938088471683894864389291387012223785519246139573961285602556309445224747849118749825082834440146950231654606897485594134363139882075630453374186003312726250310626595281946696816260981958351582253709139906216252921920721701458951927490422338050713936606112570631581102863390956968867998817776548155533295110221696499648402012678926023693666375969722773616448790070221556282722845425085025695756849363558863193734643132598546095115936832639038553432100200246050125151593403206909000300787739244598738686234103391691494687525007424027676868618783965492376537866105095959839475479940590678158668236663642491616506514245987092885617827167565491623383409132963338138289240920509676062158000879223758639473293179734577089825535413454519717459072275921689829412069816267114429617604107838982035639792807356672220991588758582998675461046348287378986917368975883118377868096310151658961068934128272466611392638790472158580936413524071129427370105520842914842562618206835609364522004713761334337614406620793480247374871013395406741672628651247724836041705359795269306316449290116329091742224837053983423803365853601655171478675114043503678227974905160551179306464841051781852100775909157135145597755714958286960846353145175375610555059076025464727406981077739810592919025990368385967822888908184593269359009627490460656858189385097701746862578428691209478197622170061696994169773998048916128145836730372265815808403929573560415651424238532688721617457372217013971154607840240953668794222705444460895799683236240950053409720376698307359560920)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5709322923636314059937588830050141467943545037,658849143133859179823835915022408790714577,28558900526089675608296515823446226,15254194488525728526929091183093972,37783417958417406109910,696978715159825771800767841024046118480087,146890079326416481350818090228814719193,1148890979368570627246405889747279896258817,3224900607066155269,2079925462714418857428167600442,1845458155434591715297044245854846720687206192817309715938180888653812768141093202,301054408534926234663266669,50021243560770665339327199755855700593182809529524606902872435,3356868831231688735238457480320697163241145911187006631604207821138303,308313423688906007493028224,2149306924870283436467314895245,95714800894413458753195361938914322919,2466248598445738116050577992169,4630248034129553898,2466248599036051936410014198251,3855518929074498030,1176158104351267937225403544191090550909426,4035434196688153075,646592080760070627974146581560373596789932665507981819,5296933217996781351791397896699899725439949407891862727166,3367337155091774904431989631487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 329534348240850569940835205950096183726059438969343939035050356520850470393695690336870492871101530921444245821943701528715301310253617124113563212487148984491684310582854008033668151891034791777489606322002108672954594964648900065408483248834565590639652825633490831358370047913355408634081018313777319414850007743568645343617336467855905290409880708172872626474276226697556601577544675569275256039477984674783178860066717026888233188322870427035488744737628664557530443390377696491771400345753567178564075623169708534539226780309888437902661252539962338697331096524497836651623094289269515954552299355968109058176824137796590796323050947163347038443619778633668949749504635633059802177989892228003876871928230851112614832508960582249628593511587929084721669404691473543051881813809720305105857110263771419061225936843513159947001178952267756204714137494935190465205716914175274565168910546712146497475480420488477880604683771728245740191873929250487799651460574410188420505643056222758932802680939986966111290831675016241812098287234192839871020498921664385134159614759712259119491635920491565053526295122019225649896015690521792497098075281189786846035313981802959365580546453250358441270289971388468551773000826578950485729682857350086968814713223237906965837498060295329593126828327907678517851591822059310559905712209809499648343278153005506852607108057724792998334136946644981424696106666669103475269232224739474913178668746902272238896896747662738341161694368830268201173964691261279824005411718730782596323510050506524031608528539071493799203010531350658386156048576202137171308464989245026519057032961058131098167225003811621712453008649102657058112026994117051801107994347747313008047995098331533267108237037382139203282522343378087478250256589167365286238458674690824692253166040224475917148452395716095389347914995499841669381096680616612971881380912955269313752654355488441787671640740115805352205759424738629477383427204863310061450234923970248974942054506908369688426862141223437898806991125959457165707144684240438071268597808455949890673930970012455932418057143206371861792286635174279204562618669746854676909050905963830957299902171579381883345195087036167734730742322619650304315420905011382462798841743951370376342748891494381723687686025825578997453394304318817627495501990449337391173755493716188796978524136575423216985945605138318444646701738276126294288839866862221375983229405762220705449509881336767148542150159706462310101856741321924522690649224872674887799206666212102893792471424204436439105513474246705430402906791024586554877714989081857684010483209994515606361794460643997866800618570911450668884096470177812258039927755942626074172524384925479429220136453369919942501952097144104814632928553939775488351870053641408122652354162939884170937525312647555743004754553476669)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [140245480879952466342168472090707634688,4125695326173932033,3367302095947641991225313733122,45200429442978473074996440791615534023268098480599338008062488,3723878398533872664338930379297,22717170371062338806881139238251042,4017683700299803171,2139420337929748923379275770406,3260977809439730217,78433863750121253229365445259921336874,80427868003075456252084547428352141867,165508845783009060923389862553092303411,309521760131561166825892405,1911591006289756746950906522166,2505891698054629703074910251579,261158970269176840963729980,170161387157154585189711884206973069885,2476164204180790063686679865918,2060181287704392399250813889091,22717170371062338806881139238251116,4152200422752682845506874014850033521041560946785718337918528175876725,1377629192727122456702325971856698851011193,355469362427217700754945285365882466444484890628857464379479993152,2535573240645719407059767667521,305894982168248144163711810,229723652836803212342012739,2228553230421985696149980949325,3033349472230217272505867149249751787168182259138774562211687507307470,15165862569506312342908983744811828898358242258,2466248598445701970702373596115,1862055270388235373560259292116,203564637182889454498461724973096872656668560157706197991589150770065360694263,3033349470823141172692580486238777109955987708303924953161873035504639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 33897392033553819937173794880315733427134484709402846129419940426698195041073775988878957160381067903757459930188669407425243517690734170921117919447388585952956000030059900530555418372545616071671538125916224173146209692147277973768956731171160659912889398916714480255607483663499777030071578194269112394132177162445943754086156051557853759671729239029497547983791828834104107711672421585776911370396120756558692424473444127119446557706573646483794899190319231455552078407061096734833585168074728224910088700980225293823587099042585195014802330536972472539920260259754153341443022901156477968463957845212641588146248203491169939005174254812957034872189956827409671837619949170033754168862102641854089245676588745303446231939836274142653528788771813679081317229337252597573110173353678778180533923805239825199702234020502087827884195694129944411571064213279221407815161437474860905572981697830487343284991165000593382794763324963203608453207558482777399861920520964009861494562243139076879779593434095280545288704428566914930830167278435273680613803139295169145443846894121937897122311888373851225129799164433179999480775148448908918389223417853235970444605791572792946827261798793424762583279316525602421941243100108000895459427188414832924889594160364354073769247285582171168093541133155976607595456018363276980849292260492868642609105270619059935253233515893148777297901938668489461175530903289109888620137440451566900759183258576879853484874231800515499464984827591758936933390651125881627310357323698661158621358740777107607227197110150024273706147570112120086038242281755037860119662151410720757562644626761139070309970802466683332869368280844217313353862201053830208093594463914012549051861400267144115349078069387171186646944868169022220582472546951017694327586107355930432685641780455610866193537917069931549722376234284546742055651218921858937378265456422873657950506194071561865903685147153324615699066136481627736258567927468087659148496355650468577416801252695225647950109073769480620333727192896066029013721577075758758380064949598004253749471087815872600934668326040256767931183463979253796910662774941725731622287707679870030055608066670383328317124819652979108043618493511497729309449990816115475221064710990999851698879446663228456746066287008469448049352697209553238155056978626723439742691639093884967105511472834702211600785220164589025949346912542963775466906551628078488662942066185715304788886034753789590582580101814895001850126049312767350256192951881172908144688624746255599995311647227954746675775604107068231753676332995966733536094812379179533579473848035592435199718058807020416583973632059906571929734718637699631248223101712545518557584147322363450159678183323011730509097461752249134567129721116918472604609285715764459382781532895914578836230401205520164991765463270611054526040228397751694112433824572308983414808126035471318468730983930946823174)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3033349469416874182623422670506354879649086270260324464457088760065110,757352350530844814419894590827556395105180134502706276,2505848169197843091267099700326,538817876077671,202660011499202894854202440703318886678981509355510498292401985522250778357022,414715362005813538909303301321654456836311496240181855115186613535,165506167999798970024128829944368114981,628620725876609398846064300808863455747628643235015987,12982297185222831286818415899749697,4630261234711539010,3405119383649791299,14686049306118177408229581032959301,7476834731704337930661910329948927729676298995648720325414574522101063283070666575543929040842163,1014555329734138366688320319847294878048253738122983919279331443598167273424030123237971668457,20577848690110776760173973148804644978135390709410328018942867735183830271641673502249458831214019661290753466528204528758271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 86768027505189210457295343516670045930020477584729238889621017423926279748039952525141965121936286449876154868061161642568003230456005881857383627807135921132723472303797243834510174004523707622963743207916413418579227945015463319472219862111453721712653921934171394541962390104330086271265129240156611793947671508165027175155009666757830175649358775208883779858642527349214798199823638004530320576909191275850687085518449377913144353660789027788394370742300370203457862526738629169363566314845458178025907794634138359000479748535141719625048190895509951965455099546940811329689599264022988045423394134552413160708755863803953591459382706440117163786038945006207538154381698198980468953530883803365229443910615189075431209280019842563779616334858292359714889921244341508274408048692951314900509922741566099745504045937451570794323656213983591153855934448627949704382348079345484782748318221821452550823799510826605589866147190516258832337504496589556317756937701557866451972222457729652728226331845517872912294742373938437085931744492197358108208228524692544925606271419600567979612270504326178326547401969089996832502282870105261942818779088370791208404348149482412396828081636282117464300257345938561304899613908730530463270576040686915125258062538954515649242902504888202482599859713560571140186365981528992441853187848584512952244200946789488899167740675452899887791603152032460688218125405062217099769654361238931024780587040452153096793869310725539702186459671239477066922194745835674289451013549877213999843005390451808018159027392105244874314175998188297114497968835399658895655925704081487868304545249475321816912167088148161414473466085063956399489730166065626374015714218355090125072285639716039914807067253807050418626506260498814369687314257746744372068214341558297413457381466461804898027846622976059197269462886809191820967026187449077609367568148930920697428796803517910290052963337820815098724533025442272857310679454542491293611444102190545515329105201414755969798133869022153904132763462590105295002677120618209636163330086002512017885565782244265846271547132379530414469465547094235891168972705780314725824555958637050440024847436217895141344237429311724146446053800268574714198344883615073126012398322383513058480023881123343827767589479567254150074196358325730581054874430983608940288753333435339402345442732394324718809409074845354396443588723687231474452413302605605646768622684999051013337412741890024349386275663203642281941459574910863860451304181212171276810813431479306752896072435519951258442259519796554178332975632486581585524150105552170727002689969778364604220209436306666178857865682205695522411074637391212492056715426951041293331348382914049596920257813723216164624515132882333633822305344890556388799721046304361173318508294688798277298188430848230835225104)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [9634618864598680895637075018983072899132468873,15659604969511309263837105000001164,696978712888096815043700384670390925536909,85080409377229438570808282338099342991,2228554437281211332432121966235,13738309939930279880175191698543634748652793507,3387150241382492785279350124196,297872083170281622079989796140857343188532625511522018085738688174,4486062470865825455,551988664086193,2925484998372229111197088262305853704062485779916558846484185967013727,196325974903282118334657927590577741337593087292128536792935472019845111492489,4550803016282434737578389195464839587456908373197884133889282907762533095194584452391934636511848924321198000,58789372754989518239330589949207238754773999920969828926922893180800585239998858025416223148556824575]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5914363282351072138661727475085034372142357416981645993164330431199708876157189262301530965744697021919792456015452245974399738712658721079600955509802236215025298308212455661721666127339727043918617540973770303143998820232672996964822813593928175025044355550565522526655630300050463294132011787910523835464577119661054474028462933711993105477310451872013999471054549149234155419211477429019905709319386260545349011820202614249053719048467860354549027568729328309639001784938528287483993729564294181226584442091178337160715253302381894889460767158264563908268309717853302729248988363923519886581017616444225291456329598002005309033791181162562045073380571985784714707588572476733314920471849328995495959279222172366124098986264084432998566238033970956905095511938156580006105991582694334883399936018168659405639220629553709435880434494171423625921594796744989541923063147939289761475541940776646220342538632380096803448254920654307808628693674580249952243845428785348236575501172883183296299165387897870955995841475322508098875963608750398148242203401582649883830789955309701360232633433987146217757962873211680479685765232559647896728507212298846787213898856102514329287324360011674607482586609622139816115395117462644334515018007911574856520076204209858601801920525596892196179848991812892994966143057092323973169616891599858904040096248589716803766911336684167557516634951203554242641892210492233538732704539179555432798825927628802920898073707953883746417615437711061537720765821306091225634650843569769019786364642560877411814205037396830551845522323782422818751190492518392529482838172651993680053542898514770681518777926317909324401615017162710139632269753694458134950921820464035828981895291995640258933944579998169136480212771684126039114444590667905918899340223629178795599985426516363102249321357778320669580821497266428852000082086056222035802299883338784207427021756856537733222467369359088228755992344030255651591292322449514352788384946002311963083136472594151045234327686650311244601827363474254904358149071423070519604770117090505221344540684989206995863419186501377028600396549218395872497876910352121026678409415787091171937563552384363841038351175849159936501557637190657298065754562083296522472699113697939658020347768710773764605546615779527555633259984457450724985816794133971590008822510603909682783960558842758275606500650449254178834864634011219684225561777843748839954231331857339339924604934010042744660172464946030989701598373391683042029535088152653332470532501934991237151990682245990042596801721537558904750839455793200990643062509289084823299715574859371663777358942840458539321031345624137873086708739853776892556099042423191462802843544537416929976368681175871079593519732594387619290545779451114131613031016085295145548245016156)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [305886717450398385488670794,149551131822981004829032311655056978075,3405132584231776467,696938833451698493644725198980728548929932,272040189260608449105834381,4630248025539621262,2047364698541441415170712255066095569482128,205376111140952779020607747143664021910,336490555912599,35274390528624593088920,4323721752277725593,5296882324124595397490831333634910431083771060893163631013,85080409565408419409273415886410101158,9635081741674768867442528298055698328178274734,3723878398533872664343494799791,3723869935315049426208776008113,2525669720331436369244125245874,85080409565408419114035370538346459571,111411507636,10036511496777868567400359551052592476600807872,2535592584787124932802786144705,276875892503038181134447042,31878640050896728404426,16815404409903687393688016553646282997443998161,646592081830539064611084479598836902317950801797591551]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12400714031432767246233281539892813300947871243582790326239281878257262413418690254036280203082742296672519814618717776646635150207273351270518822476292652361342715958405274469220364107259282525757669653648167326157366494357088444235525325730244930163744780300923467528445290113173184872289623838498415693885573567549135747981354612553819108420933146822578509778911509714202418606457536561251183638815795921104359302787942327533560066965873652958572990188193711818388327854614688741269834100657436608402207279337049189789854458441860732538965355903801503546877133693544216975789199456189365624037194877801086183743831213096262903476690223900495445350341932112223486061725815911173016591844817951734466189921389328214741308519177088884517288443425124622245479569353721620296130388972993955994984242717651034835150618900971174046194457597076650224314431589252071067823247553905326051826820912527623366474864918963158385081905050991971608101406225114784673630051598196697949388123937651685185332823762011037200794766782161825518723292887238850429076497514964549726779378222965721572593154621403053338899544258669592411608239840930796475120201727015938839366621872662981256002025845808664979103036595467912467295488660014871501036663374674885851924195139852544579523088153741598921877542032511977856141769330920005638791675882098476059305986721693134305417022781529046289509656630693879659419080206713362317660638957078956450925625632876944948349717182662201148257852480701628449617022267128604623273060375291404447640728432077340503439234425842961680155613953718393182788460916275327556460273321003046140733352124113321067055928857079056898109646436256479360334069224566936389950642057290447321234187243613250858853470545080587679181638297819041575426773541566049120639932012419362295689298428600015489185697786022945765515227932840535051947893891621650111028926164128351037158101048376634916322570363887278145615327604930786681780385165069468317521609198208271127098643150351212748326605534449629625258899533626120141572517300279564367013066577924708150787392394477038066958004065226362453254308196601500889316434172862183227931806003682380708949288228537890480352632335283097290879728291669332888326638110536400576438158715119210769037361272418994055066246688937513219071271908680725358105808632859536742970763583196443888304400328029131820837665996109863275455596031294225347752762757498935342012063983546728090850631815953769078249076626962469653780384424489473613755736402785376985015726092168665961149410435601135311189912027979726902899572320873417764508894555255777516091436188556705012852717485117405976617902126900765818003738550402184588660278206833186920274724473532231948214251696758014167332000865310568087195701799424728383374877729261570880665645869973897837887329734957380412065552159955891292602089115316606489836)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080409377237906365162722457415201562,464033369699109,10385792148216774912810595511841576,3367343204000643734258934494084,355459720627249781201717232162963095748447224353992660634201928671,2139403404556396886981081969632,3367308140872104142332653876194,1355834505488537331599494210474516155347949,2466237714718043645774659859438,301058541290275644221699056,2139382852817427402888607314930,3356868829423491041757189892134610899607052789466644106968691655717887]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 689281473849958589014048609033353466267421928560364241904608444416001132801349805620157515909164843791193764336898556718968209539799142694232483445168396177485873302180280538079011930228232950388646590086752100860719388441709030960997153608521607116949666053866834025779653191501442215024707404603496671670974987761268387480346764489923401555347362531878919155687662190091246080491471740445413411708570140710164417216253291822768282753120477162239205620499410337190537792085997940817975596730303856832674075344829063590403784270204817680675716186598258823791606285128376043335068373938319603987884209491345642276684012687833799036146847519891072150321636222764938583696335981011553535901378966950664966008455559818538351293424053859985034262684705383306687975662548070032607394515429676532002654599020621432266283060804364460661937899564961453763544786712779829230151233929433611913925863279557058223614534567928345193985292264132142223119672252999728028186916622062532324333370900328296738676265782858060267370389310358125405100644542204192065688444279272041205078877305285793726260543833355359869272598711925967479864081136292049666273986035365998621432517103651183206388763282780447848703807435633541706568959273485458909619437422070744080671128339278445894748515568697390670367565094047692072228443366543504521599293984312663140872823246113913412350447795453160939644495671728752367821040775372702525001290077707806387997085691352359666350354040905583957958023403067121095556281634114060969724251667947749069966750193316837101293679300262302837430628772852482249227623599968090633043200011550956630473253380832100222044162111907911034175923653487544006520380050882130873309925451913211800630768732821787420680294801345528915183713581839228474899756537085367774414655259566434478387245983234944095830970166148191739028822081637737783240421217910162950488432219437600018918320193712924170134478771972111970860650239097916701393698436159520941732524182524470952264013274102286867572350916272076169695239533009896337493660584671568841312841102025767495360948559108548925519676053477890115588619913734381717771252340918254321750781191830286052434297226292643436204315704088669493328952758011169184927528053013256743065941336479354819802696810575543558003341379664577129410642750044840936551104017512989747991308193784355564746596810421611057101785829914428743148965220629212107754094170916357008637093830815667470553448993568096495436545556157527506965235773124341300276220783852327221206300674328186015716918731528051858537631392712673167672250678990751498559754937663820607950717840870500256911767763448334152106596146767219784433882920871888988423942020857836839417943963823076523740389626274347115333397838641361274927669096722457833220589924446332183641072509811477777994935859823568345610972961490917932208752930432646578431597053)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [461828554846755164491035664,305894982708768070848754714,253902021312825652406760481,464033369764898,261150115777978264850510884,227301668694507496554771602,43391079178131074130733597001279150495022592021682629279659289,336490555913498,11641860220849195981655619964415341975393285424,3343388854482192965024728902811643033085843783772412397828644444222843,168831915574386437210405419417130972542,305890112173789270858413439,253902021276796855387796864,210648890408522026562346312423948489964137096729479605617229477254,17525487604544901889968532032992653,123349276778621458937199654322281219278931305198098302387328108662567616460609771947603455]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1760814914409135545365469796691962064205794661713998483601755731647275147251118919196121470939136509110828455852096130544146888623584790957720344671976326878789504810267627772862090653415684809173001073212873655919072152007308751998645215164198908172117372259170550439108085143310623004141752278519051212556382466704883496558344922928315849494463593902244869069002051474716479977797283265912452564157750273496364039088301145656894380534286324942508732493452467950750862860473944631985124595560328234063252015057905493809014224234896256522994014127814486224700531928962093578812836074854675236956705518096838840064437132420855806202543925445287936494771052279550814136156258656710158038355595641077424759512788658501040873362883298761082154757001660157839039321409663775365763668842673002679958128854153469283196444952429035725557520683116580034135097136801368025395958387331233908873355995689571468929514192681063345254564291625642337020261734508088012596503276143203234947606025269581153188507726879326156390582705460800885499460187083780390797905604108707815417316074672973441215117365728935056763335940474494729049792249808251241397505018136864747911912417551015886563305544163888995012775890634078771703930537201593992278543310078108043332114622279444837428725463006244503666170173495847095276774680867321569278056379310477731483150858565168506799406384778012057810301432324572473115511555121816605799510015075070784769829386911096370454872332855296657912815483113326015658449116452132697289436255375604689820513513264509994528743894611660057651108629411861043035100014737537738151976081520262139494296429345810899390491628567220543703543533165221849352628007224820781722247644499422722564063871209643136870918276471610501934556786939595738673217589018924299069770173871927729346398061810103199612506030977731706567589800992018994478773988412760773352488370348024325365227226635639897131840899976492775475212996439215103749310896855672439787916967945258015934879600233416153433310541093241934871791874187196168191083914287830764907383203907198674805110550211527700664848127179572706282142246022405970766106851003108691416462428344711017289010182336015911644810818063927122114747690336286645811197018101374570158969797467994202929662971902521526010349104762268612800633546412810367189331418764825195733308087365036712520971365027134326653983767295565681260437726435707975236615000343200859551251137690677092135941747583426085517186399284816793139660270222462817703882913035396910221460047435580861402148606264549160421261579004368309580060337559428927341028157805346803050036867911386328509936714615053206197636427200211365369280735128560942384520286729329842129938401949818617553382969583300220091184471604689609015203961628068598462685332689251809592544359515333446791603298333800075802346492869164282199085214370052624257)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2228553227175755047148752352807,261159413819881673613489709,2047288275071379202564536148503400390866492,49820376134617470874900183996296340715992072679891760475977548,4630248007016658765,336490555914062,4485992089236027215,165507141783267514213567019254441719638,165506411458017094789034281427580106585,24849198851818533279154966472288376092814131344941218920010993073205196643,23855131686788822987397561996915003992714329020914151872052681712655841143,301050276302176912354686841,1355828522745453271770377024060182271014802,1867720092640386303359290432062352545230819523745685023896761489371335179595495316,20203191567125899737033670284457882,4107469795660838811,1355828522015276618891826768423376452761505,409774027029255709722628820559083781246040507854710742276028676065,195421349206166598007140605113763336258910350101174035978141518030810787264511]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 24419230442673817023709991475031066738100198563880347017325083384844405294022572208685053507437936970972764171008897355939460238066131417079667437438277549574457927108855641307146781469662216468247298298755128789552124525530520982849787144650160322777143847481688124419444441492550928181047610475489767551485303056342590517546946811546443357463735423450413846526414059661444692582184989630288396099738148373010056920567371287007312473517794655678708166782694750508894498311176138235379814390318137024729314323309561068207404858611387219521432639995645060890681576308706366219810430775024447511849053275029298182561157564452761718689098060810717464912712095279798476890773769986020574314924772123913245503981577711488677139145058406186785538215020408096101926335566013495933115308170297633777012882496290795544864036058839179725536124828577803248821746136528426313721673409974879922759322487826851653608216794885196892908200943197311250075438834999603230730486783980129811110772894436043138954540136257439270356552881340540849519149120058300157552365287129519815557034554177321247750520407786578568272307458443784257259592319369255186055208192027731481363441594597176140361575046037456901762972529067566457164708870131673213288485057862710363882325423982214592561518226515831510678609038400975426864275647071518084957309704348182484446503766146976667142690958164444226143131018222237750457159472243361110961623817634043409201301432905441230417044701797440167568073100922564465405983251529192279855645207468544030518314558666316445815082180199421120644208183958988869739505608627230863340729025449546346541268602751309459532233625198068159301392088824788298331922905059764678270033652534118567804585259887361412784544619412506862023364052082422336904817984980801318277357075850632651195005240036483061227150417095474315813045762312218084034258241191021888751939679152601655848651170215132477153519413697914664811110671973453720833232863000975102035950570793388707895570139290669958451261393523596804742030194940865630759596511104688430184429431161700651869333968880812893291882317429065136174140980802518517362328309980935533531633788478923556173465063196083047041473126087304607469190504974068577949840599692307237064350497963813982384331949895899041295724593644851013159148529010577951709334693050945350108095106571681304791443256913666771294858990797007059951532072161481574252117060503049013158618492806585037279383598083165675753721693425351551438392625305239559674165929732478508895898526350975108977470804514599376047040189624656731899491727902832458485507489915301583811413218643215511014433858167479870484541185285173009438478852832314954790306832093553039271919614725263200423905936253972394894342389225871902447642786015068709240834743498094305136528876236188648356902744582733174525)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [5296762588772333099359133720300037803779872625182581635203,2525669720921750189614031714436,1377625204962054981138424988636404317829259,3981527350535796876,17930917886525449203481005000505491,102823147699,168167706273830821572112055185643944121,6081588883620296737658713866735393153807626055157442329031,301045110565243137191197148,8411463519215085865428784363983840758043453168181371923409086062383565956927259602452294444595711]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 81069567882757673463536167639180893314570121524744903358415215144188529342471165893725921670175455336900855450869662732337267771427295487677650316471020946415148777637492633947818038309910815594897998245067828070985045687251153418316188928340735495778539374425297664921572389161632408236669397258047303673821365187115272019759040343027534952090257880986373653695820112719348973245329256052343556603707941093375013017084106299911622310583833760594631371499801156802197208774912673990783104943817551501179749173393744631449992059938647428939556301903605345066920668454928651881550105343966394679216166153406124137479096729178110345750306888297380863088048486390120906379508303929450346455670448991520047536193395253452703716220771034519441617037532007379036794694220533686649245244289337680019275433231646117287964850316763331055123991793842440947786600165730566721062190537287032731067330904774185525714489059999147774469849826204832765564102786316996569824280044037668194136054549115703955930126285184574979279103020048368151157606294117177529926317793235459049414369180033574300502141281783913418873812503512803360904838209177325898315885165847663834298987737531939653093243152267613547821482687623301913899180295181798110504625070610270848964969388176023165731321367335810213796456015799255904376036370900168738515883639838341533475314292127202522974901992180337727031203720554915277236418655558603702974268928457020699364598733116695605815359862618796307585271509335797928752313615335759759845038923882362619248731318082247540595739886237525073942583990005480387212502984121403236038113674238978765279882652342866283645969691391792429987432606620295490434791150127111632417326980751152355597504777705130656730612069829223963692359264025072626746245465426028382388037239503229359054270866509689098720460838165404764965522290343572394053121131937625768829977232765266212446762306254504717133250826623834101826508181291032223398111403245471107672195505277119322021650743033711924381438325366654669690387366430465018459206317402747823321093072496431749091983620459068590800216151441481990904450415008938048557861020086708989659760889429660193701683997101223202704641132896368710069453624882407645509118835898034437490829077245402800078723159745408364150608020484487600116809366328997660181302933849944644879902653085818873312748157905626102103408557861758523343204361737085523723935784606637862652621089787439749563307966936307298520762729784780751058277773670127302291132037286949012612413781040820567425384044624910107754945036289029522141300210533636092785263244113139764944328272437274145385728754957306431113573586327586662924208585046196075386612855961821073023170006724017487933356771245343757143080504709252216026350438444456641635913061900029)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [646577464449747692792863002966313208469218332908894741,295012731600610368238533143,305894244658814945802500633,276875892503018377040214555,838130270888821537814503314128540595303321639936244253,3723878398533908695342758246942,308313424697861878548544031,309521317409670403855235616,3369037809536088609,2179001774795568617424693639714,9817686608908242480069699531586087,295011108088938316237158953,309518217924320462598322731,170161711527160271948743985524848081454,3909592909584808495,37340479921228655147570,32470161148255189776948,37783490024808610937398,4053593749522496055,4053593714894322232,272032070855428483448715833,2535607091159018465829089360445,4486128434318424639,295011108088938300935813701,10884026937243248534600095947478644943449504331,30992789678531565876357098164435532,30992789678531565876357094137903693,2387020436816935488611519838799,257530865419563517665393244,1393964077190173596047091837218573157546591,291385068013400438760290912,2535609509748473419240485960290,3367337155829698741366789126755,37635573774458804386405,251480184870609704674933355,37635663831053085719148,20771713134087215055784415351224943,227318677565578017557153854616320653938,302259497341747723753044595,3098698659208018549,37340551996411657501304,301058541002001273374521999,35274444571820121537168,4558128829587929746,305890847160848200053209747,696962762476675890709109678735491164945095,3723878398533818651938318465750,93182014847413144921500175189365324505122515860329,305890848944425402276658029,102822361966,128159419940173977735019398,15165884363526664913933218418854405305583418250,3367308141019678125708655868811,51026487192557941535210083146446569252206167860166967830559653,573444107652868056178697080201661124952168131313999025941727226463561647654450972295555527151974452181974,8444842393210708182760152971991781165753927272047358257881205295926386231447464155435170754345983]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 236083758724944007491245853824030961171480125693692635928665296652515843191377666523541591058798453077664218992083748245525005738024567672184310397252060010130976549332318974302947105002711234674709621052158842979089712828166569572116186546104903319817843433825832156335626398464519278145059124018784894091624361248567787406149283891568325488085219983119353793853616563249297581962357561478840435861026024136135040355846745259824646186270879081300869407560310208037929572610765171177387875446455960670795965459603882401627449157862219586944811273838441028426823871684629501627228879901343882448656044846342456229076598181956464416855746472243800454907769651873757425876539167435197497836799933706923425140580839225043220612119450346521741061806989192244503869833613764421192930836300446846964339144994737801825466323643965407828978800876224364321365711111882079675814856544795753347567302253643422748186922933561147485964965870885821201581924604809539135510202009646747931569724119173878715395346221888232739300399988560655271217071212812546083337820879711349838762225023450428979474488603180116300125974981661830144828939390907790961428976148122316964740093177544163395302595738469481364833218137782186990771273286407539263981651216925475639020423226983935363232500994569031446067625223285647798525968047455936959714365169063403216493355511996986345071978923277392624674855227481218236126824919960016211628373795769958494641385794728461138105320424781952008458899163582702760564479622468209132810370808891336839053231437562839264550242561266804958533099620414894814760489498096342300590182551579944114179286061042966570940970861034465745197054340521781516734815685567772617936131637322650725914953769900468503993146318681414098500581937379834897744819947403852981324567981215997139667806350103863839852787549876085462875800187702164678624910683582759840158606852870344225564475483293580019823104098120797463977316463673727722332651072536874307217386524486478763439010854655389887157366264154860347699411164777877080714212933001230245228869557515262545545216473778797668263748919566017010596204700519148511010019040908913795388578532692936978504119835822567452004643498693002358581510965809917112206810049006815865401950143076643789774085352213197791988983511150947343391249826590936682730614774471269140072601040998615182906314406698834664285242896062520362838993972972698515880234423336324377755947315544110806171784183083936133272400189801376565974197391848390547224682737704138030585847729991335382408388671957326665043626382139341472435511269608704965404719781327543970869233984929976101026348659445811038502177121362770927373512670046140934469644367142052091338233549635362415511977704376565840165983625549591070785428653942255348442707495159422719922992757336484029893695105731482979785532825884370323564730702896835467068495826458997803929854543924696431362727542820005677323785573038377585103377877464702411252001621153916874584461366616792061)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [114096782375,30993433484724132335303425351335018,233954513109755637540777629268199652459,28189489368145849662574,6204251408000324397819434540059156148310872668591121579182,20528145920411066880804085843934386,864220971416756,582745994706101,6204251407998584809020867955828499186794593517883680701659,3729330174547213532,6204251408000368999309831601305439219747417965314133540124,472846642593053,4269801720039980319,1916598574063458259509621684160089956564261,4558164054496525606,20771653705711036570010122649648426,4486062439458422059,6204251407998584809004914299162576041539964861919898713419,50825227534337195965299476849246403482129952888303588337073617,309513495017344058839842258,2476109802223759482598521224660,6204251407999566172482684498872343933889602624299918245362,82966832827034244462735994087987905205006792140616318031904255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1740697762631115313003920944195502216803836932295150330522718081495506835754359066600212824724067729825675377987805730948834631000421020857946026504649227684967325818762188627067254313948061745021686647141744621792936909302133191941954510438952998396136757478450609272489511377664803825720652461963669715196478827445799724506211871245563251457894166380197154397207352211597331498740560482550198046854691625730922843250432893633091158319211026096515044237475827470881811298204469040104673728029612745809778740597545274490832268557150443254891768820513347821211616855116762483849366813339267345418709804993272846532104891053896142470649618704104157834827339643538902265602391608001106135417475092859638481088104801626721496921150411036522044698900611984029474794483891496277053133466869403726215207207615791632522229746658922550526006557684574054489344660270066104150517384278290034901173121957004473366668619274518476124397447475954293506981704208212905541867491043938751965691369158612000634555075687457934739459540260982395566381836590217045847515779604492370070139806217908730074866374242448487331986338300577850185182479941147620535557861124731298919249205545673771428345935790536436900843300029158149734512161646480500337953993137397393423718960537914256718919896540432083796572876418580950059598564847966860434361590183823592860826454621514754183874490788568186034919956715748304441203156326298601595090168434239353755979656925322223476377591258622158897316146679664764785718836233458984667960224121469908861048833521430060108813394558157461521263985808057702225046279427046425381642250956571935343304658435592656993136780381618645420862074839166624178486571659329343931902815665260148092554262659595281868113246770083324861423851176758094680298582542607828257332405063067280449101701112538808383812445056829380737641398853074202910960491560015284890998585284049630556706582690697258475816595141286691180692329259969202953703216936208466899288266151241978900274340987048574417844533602782915208257427453789810689298090485847136582013452217155653501529850092493782699569048451192720818127930058448929594644347036364817641620421139221220473458327893278582330819072060404002726650918673731787344991441728550672521128968578189377457955535408656036331148151102577833005451112785734149268580697279652013082353707800901446465651720788666543546025953810185944169863352771356358510822006107825687111265448006940905639742257510274194061141969370364700811158093987157042894385732593231008256696125856220356594176660820587700359138673322591621101614807177032398585291529774967405443436303129492132746783797548048968056233949541201478790877746520621284270963638752035675417082676930206824862018901530742074563896452654059598650197116820930597221421266434921682085079373179581667928663535496584562875184094122668557106979421976)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20771653708129330787032541903142452,301058983327531287866424886,1393964741804221002479084519859043618012731,3387157494051966750919270121020,3152895787706760766,302259497341747719458078271,757354908202952247190061986030339365948825460158316098,58441194949686898081347,512428528090694,163513948826715592325604758328233836107,2535609513438380744113234329167,30992789678531565876357098969742930,85080409446566175637804836508893462099,4594223630059454037,4269832506096926294,421299992220591011485236829257127164869234905313034971403470323287,28559821554692257059485352786378329,27747218134252147850843,3387150244924393752633693912669,265991427100954327112662623,2047288275395967057894539212131096501960300,646568327076187290804706700425650893910363550515379821,3723995678507222218809292897907,2079954478262363281442927656564,3723878399419406515649801633397,261155133526670056931212918,85080409416835059856608916077070040695,3477168185889275512,2179007819424666690570567663233,89527011781667729873738814457915297703764242808453,85080409278156758284847949072724278919,85080409446555289696609179166680170120,2864621454982069897,1388501613280131897312077593726989168688781,10928590305374087466814026470831381800913813139,313126546044700558807416470,120903798879048162997321367,2535609513438380735317409578732,265995560126508718927527664,295012731618618159744040693,3525801946881099906468214357756,3377255186353266526451082477376,2535609513881156660471224090436,35274444560822589341510,3723878398533872664346716028743,309520579431803472500277065,37635916076618324098893,3260969004756778830,37635663806857926164304,37635807867068273147729,6277865081356184566142751337950961747344009166211897376603,93182014782075605454915664057435591969241129631590,20771713134083672740419935598296936,1393966071762383533127007692584784856629100,295005055845188785660641140,2228553225847157128276899807093,1388501613280131897320932553352704697352060,730412125296081734778650591150683765774259438425292675,169494825839859850747184156176257073033,6253312218858122509519902190615874594667813630004104347532,20771713103860527412232169717481361,20771713129248412454085742837120915,763346699719392200600572847692344043783642551604035499,28162468529840539347885588809065448796789843291837426566929385754121027516,2525686645587860659281306337215,2525686645587860679074663120832,3451292826074526796670710773864310424627646078724188507032872118992875,308311358410295443220348908,27585225991437814779633172836827117,27585225991437814761618774327345134,170161873994446093104884662605880508403,51227256296529008556716494580190475324598303431186691234807799,291385658885750723197681656,26611551472499923318391359467470841,11419370059878419617507041820381860471964090363,763346334343944694435534586195818785567940017824284671]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6725043274452060282645050890273613196450177622871470019321479174369253488852940151713034420391616338417537258998066287884192142873594604157950887713949630495047958847951865788135876480364077190867883670667292624407202823468314050467852472418477292411027190754071590328161911930548039283963714240164449093652572095391224345802600332032432395687637692277344966087844885012960027263348532275818788545134392721675747332913061699344916098889334637924318254331745223136520969012856666523745557766596772470663153955754032166473966844184156603538845567856949057417709717377985700489875225614377934470728445678461106967766933315769828307489984368533171337223014135349197101234485529024225543635801477467417116040280768033240835949096096985582855803680437468130007821951677742870966837881469633426565498493367888936829053474251498948870410056027742200000485188946588162411395862302628976420153846251029111902830518989982619045850101027364562001956499002820136992317510532748060646534301974306331803155553433831647814685094812722303432495235192364722056233020450922946489963382394992604488964213159919712056024762400322619486793049379529836420995212445207638187504322059884638307542986582444635186402377814798655049127681389167125351086761808015755971343623991101198207296710227693384042748896136709083065117778267152414526265617259495616828265975664039919007410309390197329258805196255799313783716215287426639733406082531907471114074984130713002983972245259670913197207557410021823960596759297700822197947631663753069229756380064456727830255439471971037432044843695947151835849997341459557049377054754615444525018522185708141594749992772814609561458862006215960493828925944109086138674859037024338202223131146124244564023467202579799764104519196226382960715124502294971512339668819357439772375118782247696730305927418355191225478468291507107473558647481508477190416086280240794610369199388700058618890301166101181896041108669955851550626418707553104088822257991267205471982636670121851921051182661263259014752797724102942684622958306982513721641722761572956766466777703400764777417681815688256078238780030601443719276013785186844924277258291270743533317827596192365509468936602314742046839409642259415911731578742946104672173243467275506944611008461557778425395361121146717513771528893172082311274225758413617313155678626851095506397596787198659810255218380099481141943931335627639998894200818818469273409929247557557878959715894068529871958912976174666131087921639567715628585036696134388920023286269289735942884375092598046504146062409354824309392249610814653523742310020496415399161462230662699683436801670516974871670107228652218782089094488422288875885029665610674794978442256502039356009205225294096701236784367767366209403696648362570497649888795455526615865331305888527770560703053946344149524114423229580064773172394997088683527752989518646837583164176807652915874935943822543663380277993944716607063500884658520114161230487994212077826056282302915181047452657236020557318672369764552678436368757505744459186633551475181784329912108477337401928848573)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [35569538438201992593475,37635880019229707386949,3333000207026241611,295011697790203145453453390,4594197233455874170,162181069709958823165982806009686147394,19797810766472360037661335134028107,295010370147117771401085349,2535609512847940792173610353064,170161873717110042143558576968635269553,170161873717110042143486514976281903547,3333061792829817276,6277865079163396843243685257969751205788296760720271950273,11240882415898658344062689096262040657180115407,37635699906023689306577,1897368297227267875473989212410805862146220388614133014189193341885356256833126911]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4045154600500169700331275962972306570197790271757691251454965308689113689884935059193656305019988675919306573984099582783893865130658994138685371488236144885678110181417182227420832196211713676505876613724803298087815327046451282238448526465534755211567252111157520852641416445136412376705437365449579960930991357961918010592065745299824438139604906860650082327242369428321293511955716830135897371834830938999248857943117731631205237981547247853119497729364572261073329746023677203619775503304602960285022416199686068094203638495923144397335050091631435063003108112493649068531453912730746811886583039855972793866230757461143077037137591113254706890991908293723381919614465903922814240166310030055189072517709076853568275257427183718208192450768859685451012573013299240106643495213813353421300129826957106823005722176190223388256127457420780751828678878823228939927226597367411906501224666258351937762579571740271854610007232344547162106187492165412310506263527866102448912451027237982554206568124020197838192125771553064851681190910288086146427401649851218479116001860328365600583445792341804933444298348290162795020321476300891924700793550583510893737503316425712024411400555026513175930486965479152381762922211520572380818640695958461751756759750668137955818408231601904700798111033075282395356146693474488103003660160186582894439835596752784642953736758005053468403403314149986292056032766245943417693609237755582537368541701690814421573900321746539086271758017173247515777510799561871535695708908970781614831088162926202119015976640492861990764870334635145331147117051809516622805766870381573213879517774136346886271188677339095983977014759845522375784685857873120064977299240223107923080356781155204113488535201082258482341446978503034240037351897186632670184466012710116170154992577972376062367978496780112003020965955934265874127725768666049492652910773643812329500622180423252073461374345031195021073525338587760500730658983050066658217507427422112044296669083474535380444764382022491440329763085179289390055138506616413557257823730375197702761144701181949371803314443723753526278456199019616158574053991857222086754404062217214523088525601083661870660831104891487958904752054416548721761713881322698741069013220757248633787876721254099420919749356063440455084417649144296782130633162906250376718023124696181685974927682991331869224902787470193643826189290382244027843471466986256285704354254949631502522709204252643236894504054857920428268778588624277412664410867002962732455677053763941865873296805120548606312116890329256563190288148605502832029502323579755890985437866708848434845473898054504631100710323832397442133041060367986615638534010464285492347282021716800659442856591245480931134540668817752024452333344461227649871132513456684872106277081095645510124660792621212209754274055406564054266104976777880924508842033133)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [225978171401102459143261777304692015686,6277865072220862521832583193668513600220224554216949629517,120899075936034172304507472,22717160465124173262914251029004882,28883300214535773545686455465165395,3367337157157936372267916509780,766340951198835757055340968755482603343875659899945561,370282721490433684027652940672787633542547687309696125549784154721,51226667812255005660961789900535652962271325408836757144093354,294999742732520198994543278,82219102181575715627579714165692706407892426244784,295012141214655439283831474,2416677796463207175065404621492,26713858069393739006647,2254113484646190218856530814700524784468696,308309292032646025866494722,138857820750152151669062098935572475941899816846117,16949813230556406049503447807950565761862222639,3621195402294608688,327668424524714,261151591571659518334747563,265991279761195515935081388,265991279527001735822721965,2416724943979461872136324268999,538787542877129,6253294262484032396801242771433155910591935534850120434680,169495880515330683609313323178800858105,2545513030062342026879061345279]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 56079563590793517578492417780357792285416607127110506774056914887900520101810536412620084583086989854493818411107796081184399843702668330423745511451225979466189699422528621548983869877183321088896992721776210384696179531990004716099442514568528940556148602985722972812997739475422294800032129987013033032907967235247456769520238773868772213427982279181653659101572023571547103900277711513375271813818577682083341676175086173448090784093581053645959100834760100337435636543990293287274282620175284458161357241388806467371021751426465760862348486835335538775521410595032706664006462572004211035649111592191727522899034518757257560152802914652012890444771171968567143195673814201284976788295232462638392592377725363157325676723105758901345068674663105060592951471993525412795063841686989056333864121615000192587650271492502234771706935982439169034606519630022936331110630133775513169673219713760719311522168936247015821576674795380174481275412306458461670693692849569903141133623648298764533608541142903174635587661023440361609892594719385606158997188325271527879911453009094546295613950253334638605161770758254104482892920942057133351065119622215688408179039972902289944954487213200217724140151133293089826399710009715811634852038067492895279765872134695777320126015052225172711269745865821486004741824789456460444299017700470530712964747265831133483124683515039348718703056070866804983652532645502244013264854624305174570605626619068197444651929794552157499123015198002960079666464149317405052848635156254445898422339097113517892049410792355775174452001498367730493833745238199458667950997197537916305056132827587817976444938676827358097584766109456438972301777824425993506811273648936565444593025635340636426459672145334480820573082768187684249110317617253171265321286471481765161459270299798591081588891656418964866997260399260263374977837378133503770390478227869249366116896285968610799213811206881054468508743114626638896459906824386071265287825937371975748628238989930801939625597841414152023261566779205460388070512330326066952249411601103646411064498654272073073040660770483515848336408574952476449986261287293395973729536186090724998210956318473937248847912410352818571199584729170446595502373096274956984390818938348653211071532556955675289627927857346833707319283486654880809415889548471577408969384776340823678715165727009865549456645670842379863474816981080361946307644579896297464048793688327813490060335781427117369613343591436315882421740593561668771328163791501001313958369779106543293010273665017480278530524715136569932604020495677127999977045612659320442954221585725183630350976650680782902667797472363227645435859490884947714792204692185898805708005737521884104290866798060273303833815486470641747214020086281768878095955561789688495197476736903622761001881076687042613165624679031016955642335259739516548356907032133739404021339613315596)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [36602664210315654481037,265987294813891301225678028,15254164748946138554231537517643005,34831632655246777533761,332092512814403,763336834181757961563792837247070490673961436180792650,3437789811860597550017562046572576363326905845574399652634015855691095,35569466310229545764184,30506893262560675186602127021327705,30506893262560675186564740404757851,464029343237468,464016995140957,36011575443127452583264,295006827147071980487460194,3909313615108523365,3909335605877949800,3909313611885725035,3909388382436476270,3909388382434510193,3909388385120896372,3909335605878343031,4017487970317321593,4017421996933465468,2720464469087765887,543190959211905,3909313615106950531,3909335605876376966,3549129003306861960,30108635386924524422539,83566197795398374330358142514172952928057131227946108452423054,3693384928871466384,327677014590866,724205954214981094139137405130322035164565,538792912635287,538787543926169,464029343171994,309521022117658833593451931,538793987556764,4197618765568034207,4197618765567116706,3332927621004281251,3333035391398331813,3909388381899212198,3909388382436083112,3909388378676413866,32469800785501563274667,295010370038993982719673772,261158675986180504375543213,309521317409705596817261998,538793986901424,3549056431244461491,4269685152475923894,538792913159608,4269863279803909562,4269929250501576124,4269685155698984383,4197601170159846850,19797929617176841428231210399319493,4197618762345891272,253900693057180352771147209,3404994012745975244,3404994012746499535,551988125058513,309521021829217316309452244,309521021829358071515530709,20284846005062992234076530401068504,393660598142425,2792522055609632219,3404848873453012445,3404862071351166432,3404994012746761698,26861179837974454257125,26861179837989486642665,26861179837989486839276,340889142707693,2792563859868567022,464034445018607,3296967015183107569,2720464469087962611,2720363298985625078,297428516934245598341318135,3188794843964261881,3404994014356588028,4629973125887444479]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 775087079380197017625865837228672658773654348151982856780103440314492243512445801227154610256284930347470828929902711983175901479344779257835367299577189242139821566340963918460015664131786503261333523111199284385134750026927869527394440419929531779809871183543869755411820715708092137924411639666296722864581093110427656057801985570291834287931660224350040166603463793878384176291376459028215502912629668884293171904044514814113171684351060891443808024402881242679648755778952861171363118285502646706962149757995527590922629689712802875425752695518379129427422302857349140612280445230939795588422801971381625282997641558967156839423433272480228424501733996430770088213458941780511973122701774302126068501310484961501365607811178245901184720321198727432180616665387764542035174705449938709958987626461204753755069374119136425305568918865571564614711746363386658365408875412556221246166295573662163560666894913070080081037448157378012895723287167479694496033443278479888317030441601973871838157543923511707628001891559502074552927896883640313797304138328822296574047933088299226314887905959114158846183955333876766428467730450569131223340381434686114499048269724529967423064327253517302049561314477794406024338349259082673006388918053363118277550081510335635764819750482215293297513082501816308624510730297350683168076175468289130883907392253789049261955706950599396296972059084843387757066187658645320571724670548107421293595685728040082562204487847431320316046876082579737008226652518190032736498021652356493618625363211190062016868410731691480658083043195729981048481962810848654190539340934506704439612631077491613629174304433836921026557086602061906820041957715014950679416453522064567001818739508305134432376901376897331990070334433446381694562955070575128140780566766063546283095980898361146086743848203846952379046291382068968952748924104823324994075735019728815383693097164569698286396935815133636364614815751190654459804811970973011499965032928090256468843258377443725584280846548161084080482391883313581660822535966983663484652168937746010192856988108429133855800869934808305564189847737692238183149457743312444236928364187317557153713027963105186437230441085042321979923249855214589810810386483612060712267221395153143070298495930225502766928834981858424369131741280685450644580677339135220304578713568400877890109736448498908644208384195918504799795611199161676876698189090604949507205734593999341863335695549560857861645958799533443174079868609264898456162581582728053214185864278839868459788352892458376351728780908929445519482150565254175643138665253413025499667690348761523482669485435416811141738090513687148702627834201156695535319592915211365806177728108871184637806062040610596726742024600574672860865994530406901138235819754202209772376840227195473955320077893815552143152252541484313805896147581786972495102361785679800244404525499973378014738901229969401354651645967139087172622868315376224230300205683661088532056374444405546703459073652576994831464028906486207807979893486061064423186355903639290848697531212556310052152109393693832797299267334619030076852581)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3404994014357374466,4629964329794422277,4629973128034928135,227298716170479831587112459,2900529283439937038,2900529283439543825,2900529283440002580,4630107279459370517,2900458905568953880,1584749446703605406305039697436,2900458905031951903,3332927624225506849,3332804475701970466,3404862067592545828,3188689285478368806,3404862069740029481,3333066162691524139,2416674169685748197033971172910,3333066177724302896,3333066162690606642,3332927624226424373,401540879395344821735218873760667014635855021220977148958498965051,26612115992504192394536138495116861,3441027209422128702,4629977526081439297,20284846014734398791044142944175684,3404862071350642247,3404994014357571146,3404862071351428685,2900529274313131600,2900384138241263187,4017487970315486806,2792522048093439577,3441091004450424410,4017551756753847899,2720464454055380574,3296967015181272672,2792359320372528739,1862040760768021310176846825063,3441027207811516008,3440890868369671787,4629977527156754030,4629977527157016176,4629977527155181171,4629977527156229750,4629977523933955704,4017487967631132282,543192569824891,543192570939004,551988661929598,543220756858495,3441027209423046274,222465965343991384744150659,295005647204031185825711748,295005647204097173703247493,27747218096864454395526,37783111678449780803207,309521317409705588227327624,229723652944902799149254281,20771604159083880686265386021045900,309517479982482315373725325,309521907705524752689809038,309521907705524744099874447,309517775202445088764479120,309517775130387494726551185,37783219778036588037778,309521317301597208548689555,309521907741557939702285972,309521907741557948292220565,309513052259448690256660118,309513052259448694551627415,309513052259431098070615704,309512757039468324679861913,3404994008987879068,3404994011135362718,3405128185109563039,3404835679313479330,265987294922175630145373859,265991427100947726281361060,212794558642941571084338853,265991427100947728428844710,251482546378114711788471975,268409573888082164520535720,268409573888073368427513513,262354761052225871796815534,34831632582670418069167,30108635455098540705457,267204780931709796950394548,30108635455098540312246,552017923557047,552013628589752,552013626427065,4630252431102330554,4522135253719860923,552017923622588,552017921394365,285334240503034159461451454,4269929250501969599,4269929247278515905,4269929250499741379,516831403198148,4305958048057804486,4233759698275681991,4269929244057290441,295012584026615990945007306,4269658764196857549,4630221644776752846,4269863279804303056,4269685155697149650,4269845698623719123,4269863276582684373,4269863279802074839,4269863276580849369,4269911669321385690,4269788524017239771,286545526587043738820200159,4269924866682537696,286549955228785302863791843,4630252435397297892,4269788517574788837,4269775323435255526,286549955228785302861956841,286549955228758911361664748,4269801711714322157,4305962459794523886,3188794838594635505,2540322667446683378,3188794843963344628,2179001769039697793960267761399,2468265085219915513,3765255598414251772,3765220414042162942,2900529273775867648,3765255604856702723,2139341748600321390945778550535,3693261764239574793,2900384138241001228,2900458905031689999,24794892168196845520658,24794892297952102762260,24794892297939217598230,24795396701117885368088,24795396701117885105946,24795396632935279281949,223678138114762767283832608,223678138114762767284750115,281713661005989285024941862,280502669871779273676965671,309520136601859309996361512,251482546378114710714730281,280502669871783671723476778,2540322671742043947,3693261792425690924,3693261768534935342,3981522957050464047,3981536151189997360,3981509762910930737,2540126954376939316,30107626648766975100726,2900659046481545015,135596509685301224903184765609305327419,223678138114762764062607166,26861179736819384502081,27303361114260523239237,280502669871783687829604166,280502669691635288582145863,280501489100014571170842440,268413411711666180753934153,297427631382417280946882378,297428516934219210062251851,297428516826132819005359948,481642737190733,3981663689977644879,3981663682459223889,3981663679237998419,3981663689975416661,3945494130235164503,3945494157615581017,3945494137751357275,4017692479480088413,4017692487533479775,4017692479478253409,4017692487533152099,4017692476793898853,268409573888082166668019558,285334240503047360043435879,227304030166014491901708136,281713661005971689616754539,281713661005989285024024430,4143749286165006192,4143764709392566129,4215875087505737586,34386910944130993801078,214005550966207424288573305,214005550966207418919864188,33945342142012089976702,3134881389465749376,230931693140413786476234627,230931693140550125918078854,230931693140550127528691593,3711348761387059082,288967807336567059718850443,4215751927169664908,269622632606906276981491599,269622632606972250363512722,269622632606972247679158165,309520136673969689182357398,309520136673916904034289559,302267762383909433500452760,3134819809297483674,3711348761386600347,3441091002302941084,3152834207538497438,3729294959841920927,2416686261009979831313793173409,3188924607005869986,86238320838236439354591455693865199818165680752550,1916593254474117787731016725012141701089192,22286062947366245025708,262354761052225875018041265,262351219097215336421574582,538793986377655,3981454772028721081,3981632903649839035,4629973128036501438,4630239236962797503,3981454775249946560,3981454775251781571,538793985329092,262354761052225875019614153,262354761052221473750304718,262354760872077488655484883,538792911587285,538783247910870,4630239227298990039,4413934498418935768,327677015377882,327677014460380,327661982074846,327661982074847,340888605837280,3981393199377565666,3981632892912420836,3981659301863245797,4630186457182521318,3981641709677201383,4630186459330004968,3981632896133646314,4017696910007617515,4630190858450257900,4017696894975231981,4630186444297619438,3909309213839214577,3909335605341079540,3909562118963480565,3909388385120831480,3909388385120438267,3909388381897639934,464035518760959]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 583835803413641099811900048495547509596218162381580260709390100097770472559348101360865538990018655843339328215620191607607733850488270220506846073467383842297141424795853834169217511845620664375309586599032643040474320123674216839456806583635939327603214745847066017094310893112956474428868096388191150868649669994632785132853493595149351016421723493116451293302277293934317881095106298828742341597393534363986530363752000025388154128675046254731793529037906301184818861483481928277948820636164318016950292357034214819174087043442590100899900165615295339632330697231537085762570996507659954325554298643967631862494660914993943526054751786578244137712926438181224291982044925125587112317136529494095547021357250963285381754826086155674491654408228185086506169584843834228603896195314143349748872794197335660163642295175209127162395984175260302378952673036974145853146894525064331386874580049223753771104224106021919674209372424398118406254141180321366575251400518947534685569786596801484237350599177949541678072976588335133259049414731149900889122213373536867541260323280732761647971958127098991094551395977495536231104940268079568771375755700867858112447171766811173510873085072454939326340787947202566566536572081644008782603561876354878629214041078285329114030563350394940128361323941430812574390603772762385877243529743942686991232327927414783436069584615968606347135779595422125575366823163068250928823652656861687930859835749361758407700174446490920897769659249712651542889804008308835898127645910611333524886274950628987715883284341301893442505942324786518523873301246465589733679632092101639899931637726712518387835661202539315806066069427974527335186443870864188518790729614677832500544875149170484229686109325106406296448962545877847639392394956841815284238516772385263277403905581038717734577088570934531727283318996184947752468396648793042343134599042668827247551038615708386716441436177029957252925234706342703002627130411221460349117371790203188915701242195144481459318307221540337884481383657051359297864745136107531340498973115565535550933258566890518287290057418170091443828321678859472001288133308908960191624463321503850566412239042059427205468143960999128681484595075246665642640171430773214019357181445517691386195312791372134826652160399612200491955424662012972266027097338297896740720273511548343576585054673669714402512881899609810432718403894115091112385338510419513666372372290426892496668131626950053284459098163175095331636703210550302803340342803602770499080444758483422952777793374462953613952330786991083216875868066938822299054443678707637388918845903348279370734539760908584999805112867255838179846631784233243984810525716139373809674118196941296941296146562260627514341211263850885471883651751948773501789789764016622099319723328882286789257254678948323204986110959298197795629264547723314951781526922868317843780643160151026166778202163527110552684044175444917758895538288536658926653723483851608068824661093109287017193431757066011365456825372082907311944795223861561339759879804096175425702681075174339406813437678068133313094205051574619222496413447328531133257187955119586862191262421309917018093523303631864334888200423403089794302825171555709462850617209182986220609820946355587706709798912886707180063451886061240113468576395722223118266345341782196538480500775569774697933964943506974711147245143280087651515732603465928997008730742129583790566095141271736434325300807019373475508911169658953306411189919239097993062136475656870951550937469331810992701123357155356492266080841290641555462596723777989273992151843461773208646381401840656763450884304823989667394893034998289536016385180022369093199575352725230199029858177347252405565328443242531581017015052674789849311742157041812282823033674248770806063650828415307814321202677457193704080283134)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [233961733657485314798940380381366470657,3981659314748147714,4629946733313411077,4629973121592477703,4629977519638988810,4629964325499455501,4629973125888493584,4629973128035977233,3909335605339506707,3909335602118281237,3909388385118865432,4630177648204597273,4630177661089499162,3765255604858538013,3765464512067815455,3765460114021304353,4017688098882209826,3765460114019469348,32173914188804359440423,4197862859297277993,4269924863460919338,4630212847609858091,4197862857149401133,4197862859296884783,4197862853927258161,4197726517707556915,4197726519855040565,4197726514485413943,4197832090420267064,4197832096861145145,4197832094176790586,4630212836872177723,4197862857148483645,4197862859295967295,4630212839019923520,4197788104585791553,4305953663701502018,4450068853925103683,543207871957060,4450033669553014853,543220755548230,4630243625345501255,393666774583368,3981536154948094025,310712679785004512639502414,310712679712929322119514195,310712679785004508343486552,269622631183768794732415068,3909531332636330077,4630177654647834718,3909531339078781023,3332995813542217824,3333017807532869729,3441165780369033314,3333035391397415012,3333066177723910246,3333035376365029480,3333035391398725738,3333035376365946988,4630116081994844269,3909531336394426478,4630107283754338415,4630120480041355376,4630190850398177393,265991427100934532141828210,265991426992848141084936307,285334240503047353600985204,285334240394947768404559989,2476107382894164710101504379001,3333017803774773370,2900529273776130171,3333052994590623868,2900379739120748671,194651372802360575288461444,3441156977833560197,3441139385647515782,3441104198589958279,3044734649991186568,3296967002833045642,2468265085220178059,2468130931916425358,3693384924576106640,393660597946513,402469310056594,402469307435155,402469307631764,309520136673969680592423061,287759176700890805498824854,309519841453954130643536023,508035310176408,302267467199971058545215641,37783183744840985626778,3188911412866336923,2972668238117619868,3080825021809445021,3044796222642997406,3044796200899725471,2972668251002783905,3044796222643259554,2972595670350186660,2337513710559445538330243385510,4215751927169206439,288967807336567059718391976,3333066159469381802,3333035373143804075,252695900208841591641131182,3044734633616623792,3188920201175386290,3188920201174730932,3188920188288911542,3188920182920202424,3188920188289829050,3765464516362782908,3765464505623529662,3765464512065980608,3765323785583478977,4197814496086476994,4305900887143368899,3765464516360947909,4269872090124404934,4017688111767111879,4630190855229032648,4017666091199187146,4017666091201022156,4017688109082429645,4017648513778927822,4017666099254085840,4017666099254413522,4017666088514832596,4017666099252250838,4017630924275402967,4017630922664790232,144901349133823219849134191889670359260,3441156982128527581,3188933377059735774,3188933382428444896,3188924613448321249,3188933382429362403,3441152570391611621,3441152570391808231,3441152553748613353,3441152553747695851,3441152552137083117,3729418120178452719,4161781306925271280,4161763684406020338,4161781306925730035,35274102256442300451060,3441134978205763830,3441134961561651448,3441126189897173241,3441134961562568955,3441134959951038717,4305949273708513534,4305958076243986687,4305958061211142400,4305826106662471937,3729365358919305474,4305896488559986947,4305949273708054788,12982267467400806311717228552014086,1584734937823747352389596236042,2436561007091750084027724613902,278081128469113808173680913,297427630913880183925655827,261158970269240612908386582,309521021829217317921048857,2139411874859382312565744093467,2535586537648440792181857601822,2188929472002606168336065120544,227302258882196275537266979,279293744088092273029695781,222468621639056402794039592,227299897410698060177754412,227304324917506126621853999,1881862307326966142293371603256,30993413601521029019040277572733242,253896560878381844193495357,253896560878381844193560896,295012731402221048802199875,309521022027578026697705797,178940503226575527728793929,215210638998255837792586061,222468621639056406016051536,2139341748600753815682359773524,261148049256180663871883608,1584749446704686358186202909020,166828499292906827820227497280958908765,261150115507762287208286558,143567333845580147722294597092966451557,17931472532025100451799034669975915,2060181287704068120257170524525,13737890648908114444696006729494442468830759280,261158970233207414619785587,1328608592659095868902732495505557891369334,295012731600467404611930488,227305210361248067991783803,261149820359863701973780863,261156904197888751336835458,2535596211121753634608466643333,1393962747637560196879402538445858148469128,89522684800018175938785416475232252794080382765451,78926798092731253059923291485330902875277384829326,709458572396252798798070805233134431060206034000365968,1214212565989171554516800363926843030129042,32470161141624292919700,1393942805972002060325963785051956774324636,170159033932141251440337205470414129567,20771623968550035493797628031814049,2535598631334360073257549318563,2535603468218824695829374126500,20771663611648611601989458031823270,68698784325739616404256815221624816628657658874285,193440528647535644902181298,1393954106114065040293544507804626042177974,2367204931050850553443844573623,35273904049691459275192,295010370146974803480037818,3723985993964836054261940636092,19229913211965446164157943740516800,2476109802223452991498623011267,2079954477524385385892320922054,421299389471635987807568585873079481881951070653046898573118622152,2535603468218752640433017276873,6277850110828690433699075037393116337434977442547296258510,34536322565486465272272,34536232504485276043730,2347304792507642404501835008472,34977260795473318562266,34977260769088261114332,2178967919116730649118830905824,4522067079435602401,34684058707055683258853,2535552680641041085551486454249,309520136169463166354868714,1393950783449644545547652123200559959689710,2139382852079341359376980789745,1214212565989171578701220236793348524657139,227316080436573298571631918611824429557,265991427100947724402313718,12982049528298380028404998834244094,1916577303738237712725997696316850756930047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 38292644651192110647416692880611894679914971172598972110170904883557236837915472175264166102138508120032716308141778403571432903323972449615076183924915442622610266965977756376844356617421601385591043622430799226451829421388422618911804827450618351807323906614260369179879923196224282221918894243628524667452548955151772341643859519427992822698913734242869226584000607706451548798073036930681249597182216317286918055297746579924231164350271352231400668198238165305011051415696536283573657270012882178401850845603256031340530910983662599658221190514722002836200861655280927638957663994369344987869773930685455276707302372765577941381592667805134974598449365045811837855363195040074128442065868357888687794674837757048534898316654326632826787314364845755042300803494647922385926274114993942312662470559417593160581853268721161819202817970732462927975599996547737365949465398910437829948035086796369912411421560334731024529160936127732302094213408866347085971779856145454912355037663476184821423561773203447408110374405744172122361823746965393825748164659593759159019621778823233292456852408550033271397767196129858148090616353060376674868020984362204515096357376332507338607482518287617294268087909559873276502819698714468778214558926484970456264132356390286239134603698466791522248338814582157874132665453511806861597939475299093945523995516059627373479326044566237420331652558350553358524978613955608500209013379934867318690208506264915352720081232980613624052332955826248882701257178634858094119003377170746030686165214225078355136522488932552897762548798904482520470920769168313915309020714712107187584718501238499113661556392901077086638852782208691227692127370118997684892562455853858964172110643447872121728012401070509906187097434747738180625600285833578825079722081881290193355396155332622668656230057002582409850497739360059591077181415924412926169366658839631649739758367750714050212324418431618765866039321818343045698822564453418530314357686191689141931961599554747414488511334183492311759289656250897038966053941907700685328432842020715340217918478747940317001726017891105893807479534256226460501458956457104183690974575690761537203762676083982981581297130874809450137271579008459166848838314512634496471267032697265189164819439597099572393310819551458056113059944163282876523936443154794013676633593514747795149395566957536623582679978466130797140989914075989186072410731045577115132684703831905845234172774585955516767073018371245802557604714615742605621787280963282947243920458644525828799202511939696295787660314179634513519992475810853421521718784609843456087153166249712799554290356670524409884360814313547223234757673167576898685721541135048851598421471794327296522948577201568027784770020895048574633497142378692719845563897344597886779538282169775537816723420145277828363182582449299027275174851204384433132195068501386261499786477041071603248832154228020721763609523370508422103884993249458135525271118024635367106126721128679907373884991351440051024150580924786254374942707311357223668897608767926318878225252538765077532950989707672691499977850933779277441782690132731114321112644230556267279551210365062188455990937551849856803880752467934643356103141231234183369037616196732986586113341822999684520613678899226812431339800785901408133546346116220317381660516378693649187829200718339099263063941142722781835327759903911556321596159752549312919868684820699891556917329591800534184721914952239849950717944936920048939912038891734660676647663319261535387740303566201031414796874852749182094324350862212032820582540312673186176645628426300428954727563649541090152646681759659478940180613606842972414261272502476365855874527661548894297346634370803009329163367199081553295358856892333995593726)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [12008147239274920401097422868597257,3923571754178144967153891334720154156836821402267331152397,4449939106989623822,298632867258570470497602065,2047284944861694322636779961655707525073427,20771623995146403237001125813045782,28187723939497586412055,20771663582629964478425108410550809,295005055701117575633979937,35124870803259837336101,2198842661361722366229431208489,20771604179638571621174652308572716,163513948826649093879038051512514005551,309517479477901026290977332,28272128001001806809822703383984985261217904452908469755799034674436196968,2535523666421370264075031693932,37044827386399963761263,284125609867331494414273138,15165454163532204073131578925150573191020300917,309517479982480116350470774,4269801719767419511,30993413601521029019040276230556280,35273453658931121900154,2535588959633141468272687073919,9634618887862442570601838394759714986676275842,2416657242362676021826424556163,24351954225629182446212,15253837913429559394656975781251718,646568329975501957963477088750003134521133469863922313,33945288105411483814539,9634618887862442570601838394759714986676275854,1148878348132312296541428915205168763062927,332092513110672,340888606001809,2337443590205144230533671570066,13738544073474069125600190647202798552849468052,233958488471912458624851263858265836183,26064135381574223024946132097159127684561001118880504789061938514418780872,281706577618392367849556689,2535598631332954807236491758337,35274372424055123102509,2416744296533735573023362304856,3723878399419406515654096603993,85142328420151972996913196032993041044194431224666,2079954476638653215677201795931,295012731618629163450256220,28558900509164714133691718383455069,17850550866327872476104103329418082,36454964027177931066212,27747831922914379166236754385324903,28558900489821163078004112812985192,124961711658218516564607702924557568877,3723878398533656513551613578119,571739446144317656791004576953652574738892190622043057,1198452906013359217077702773690,85080409416855611595542364773040049083,2254113484646101083546334440602290145610687,28558900489821163078004112812985280,1203363411144443282389293368076417704152006,227302996751809671010339784,24407109572321083884303871257571016044023606603553148667366152314928548863]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 31054966602828965827228475367562341670489345078886965450976526904157642707680651072379291716501538138573219069230660432552342526769767654961929877947889697610594457989553289051971349101071805252987751378992509078154618378631099328024482190779105160364310366104775358874947928147479503596621855047993793219161685790200091138565280603737637438192849886263546471895190040923387658659262434709872010744681715054682809455088872843602090245441132446424622773915194003249002743848930492955954606371246452495428792191138429730065844655710623882282451225422764518920741815174822344323264549434549864572401711998921632342882453906443061485357210117331730534623151970720821172216556909826790663136271823910116459073655495843655401565334840786276986249539643481781475669494499217406010107758487400616372330510033079764724882944079765376802594245787163299514957058225463071069161253370687732732946719084864880974599032845543904292414030353735531729089896130075567416062596480835162731829321600974311980202309306231617558912190263465916733867127020897202502135020095393802170776432932171024945211452224473149599733538426067472592916550743717978772889271308721119938492550837374943766405917019993070391716207501859215343598576788118605932081943674146047063152404562695859663268565546122958243317983866767598809337106439381048155988926203348413896784732043323343938838823422269487010017740973041729729986992409494882156239835469149863148260621468404780883060878267814236384653534244364221933488778329441417904550474053410907504817693748099339175813066382494921356423109816289321708343718522490913027348279133335801133784624426958300660199000680031071165997331538896997910490549032656760811607158393905841376187649722277641779231652922595288577615981485988855522686930140434648370482660616957719024040552405277586369553250075418078673350343531356381361036619302514870364679447400337101893736232092071750162058004668524126690793906510741287787545546080085194424773433034855097372922061265207334477611658095405498185075593922820998440544258309017372119797742744516347330954619095223425464478122164498312687788231224693489676434518769521906706278941013329838113144280965486211095919106646286535612395582981055436689773815683810184609169821245149194162157587307817872508465507319215333015549676230896006943401802138169741837774255263751758669259391884672933902693065291694885609889053819922768220333326719480466265655801196195522839526310539258790597082781535459049360065847776634950349933813856293955331310635968245520997739910099153390163747283393550894573106482072730369341301174972503596133950718077301327126219068108465766690302427114515829552917816268393609631767356688690414700993456927923173198932707131338163482153400734381004089541430368223341807036370773962452124312293426821285374889496889316495575846365688019079820333125409168573231943022235819189374236536000192962647929680940037753764473224386798481383150297833965018896525451323671702249944092304104415320008068742801208310183611394186)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [4215789310565010444,397755486299115418749258776,1053684228925361957267776383987017323435209889749191805,309517479045548845933939839,3451185855823133160940826193164882669770872964733509752336571941047432,1203383350537975331182300942282685817441441,2535530924107241687664913042607,696982703249530646889806961069730915404976,6302184444848712812431662079537586974060630027070329998594,303475654573278418782080264,1393950118429958826380440399029102621773068,48600638780513035594483973870932195260571841023303,30992789678531565876372490521922915,421293563021498698534458399762235063744263550076536320303024393695,309513052259395887928233440,421287536341686899343393179117778088278381602019399631624081067515,11419321045923112336288684703863425448318553599]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 25168279368178837978571914749364494672899964373626514316418643898919202305175286371108638723139367150695031607976013652557192925275340131616443548757545949533908881632791304742743150607896449343685655062101745865736355899984594846620102127668261641429478866432590474121001366896689081705074210284580059776759957722952170049747944090821000838559825186327600165002473499397899586659125557824864550094667304286876848505108139520121851784858829345279803117057739761734046433759608693113029863803359442742013019622320958895330542263641979049336618522446908235075590689794723068073997806977480503264219991028769188396825617624539342829109726294389397033407326335348433823176137756803877783542521220445353048643693203613583416175867661932762176262900823242031330594463533625088895685629321251637441595449565727897695906351960123572028602646152866038377890812645148159164920814085166604032463669024825313642382929872023117215478613899095934265997907529870006647687391247638218110145728843848721153342442962467687098072491729371788539762302253234824804931384439694606137791003888127817752607559546505872332450981748747455174141080708065309753678460029954733398241533290343425188271923102967666060291792422498032021631167206658068695925865604384806078368689381729773930215250875630111906459098753560140820352805468115736677448475933846525063644055048357750294534423144027636025641351517720237269315859586925736276691489191230861647994824061811882547251601923369015702371819682445041824303029676052030543616993382689547627449692541114452986522666264782195558120134956895531097872940247704022378310399000000520215991084622771567805659686652535022687144085408977602813429811231760900026194257666400453242804358252828430527921915555454518364179068248513332205064884738977393974175896380444586349546627360248455070427260608865048854042005512837213833219139356871185725456686429982342338273361082478149792157053525156197840222346998472167935587032513590390024576683519754828138369949072436562537488754045061671030915183241457352857183063038518407030751046193411441405651312558434941204378741098694649151006774429816806228229160178597183228702725913914243522107296757655179511844305096388474650176462735391154732242455560902372938997115559213679667156590370349063907409662983114110261681800912745194853562164891419170433332072710028915626948613514180007757877051848269263740386349392854378431060657107498264984544208944248708216479454359697009139190593390063748616385843531147438315521587627121517321611664616694709710994280156430590517027077584496185855840294693037620935763229213765307601482517280418049576690815702072253639481202535935418719418362257893901398531693299880099119014363349240745952748309614891998048793996869858346295363474507883546875632784251119960548302853952073)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6277484894350791359530273684559451416177544614988835344295,5321207676850476711914665139617658485599451402746267586528,10304583310654611597380836070150113,15603660420616804793129860280927832508421840396965052120889419731951020293716408422385,45830130231113489127005752039126980750413770999900590824386687293856305151]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2435049617217422425893337446542539038857493352548989364931136763605089447955198001776684259763803785838083609126832396251420075589428083338509173830580005933946010104444144345073762783997615352469742444911085623461348444547931418613153952238226971185089186957901564756845802935259477300123854697782815701293714399714969300069051965856749098889520647553042654637251253666542371714082898937120643557035721907919336789947349566443516208145040664137576969878861761466626285910128454520587948145385306450370677128137327195064817484161505338676022105465602003123531889995566803046238297598512083085405646708827018258274848675771447044085710393380870573306193820784603506907859984823841648862016896184135451512637169805190803366182147501512768176333071825598102771769613860379652765095284587068472340963434346016499475939682605289677079921760541557657366337025303787771394844751800887237226545755913667827774922662073889567459662587132464650874423397764462086132441325421888673371130255111903048108644513968719466689280394648280104847924372985291330129614471546535459674648722760893736304024120912540283786419501424374704000714684384463431862642501865635827783282746485705619115662179696720478750935992530260148607737337472932746916094476978813012799619167707685647746120916946661207314853029543582009834716497235434798102649753762540713841599511205572624401001666028590135979784620740056990914427504410002385009276106018325683010092794531522994257458105773213285800396877350720190500502131428146416511833100629257932411349483595185019365097993471260627603374869929377645002457194491293921703661030464082397054852956745326605738468165568009435467654299562921085327763092723182070649862341836816595200123887042109958302244222351720142121124863258338672131560961586930206082402291676633625604709941803071603845710380349093327745379176025346325150400630131261995243281910661748005709811307308170016686011975173677292614425429739393425742686804644649746984683667945808843470566727674573523553807281699642264610045586444142189221058106595738123636890761787734774986320216870515069342361512678255765258973798919442369705182333064747544885240461578209092955468653963841294930880221661371593773046649992467770915782325636416453809325430701268294778045896380950070921624895611545639678830867090478416371615612743530772692200087021981327378238382041132660243090525050598606229910962301191191946669351663450007842369154872877201191909848119391545870658449892985452313717439217521454890653656212012949168508154462771099882118865980050956133811598102822868355806261966639041436743651638929165104183700999135282681756607603377544709196619091755155078565776849251705602424830927022701621187121519247838033572915557066646211939140127677985694226971894064157684071426933)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [383158964110595694484261351785000075189170524800831556,1862040760769246302469631135818,1143454043727507277455777829032186898208509790233022545,3783299521305050677263134085202,562764364857093861893979487809125047530504002812563557,37767556239787005910437329667856426854050703351610136729309288,3433173181830339327731679218247035024932358206549546913957,75730094150000975417001319773312956474907066002788455664930985,24296978145744293104985910252089645567775921664067609808714468295000346812,3433173169407575410419004413515713946843952539474120298702,19148912316904749350100104012779779,85080734143412216745436443131925778695,148219307322186890113778419954778919176,295012730825764712262684938,6865963179121181436286014331503461904214520837789561999712,4536605889483393759352532581104627680688412193633899794859,9318339220644875188706648558524130890985630257109990134193,15543204033792645131185799421439227954833112048596036359843271923292153052465264644546,253228318989209752806616308317693301192,20284271680679033558981495206334922,28272087515003660569800235687315397319083330790842869164655011036404273663]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1007297797620794244120574031570220901706697137870226174725037380485316038760948851454705317923413390642207074251399869088005468756573647135577876389040079303524763960083993575129644902412053743785777154598011510335332891286173797944857045337125915269699150771091694723338693622904587401829656893601876170352482985755699051452655106683892866620186319444714960810880245558302465150728519939945019433859071469417031720117324198512593317032701888967213875579511725866301504731257165024027827477593599997657016229466703774621177319890585577259659644951136400357470628757601456341923106981278976136205663637714456825805523883782421700017876321806362255595214349845188980626813747086867214658350850330060910205088133182527283677033686943099894391012493880921730080519061313071874279337643276614821741349745669869243429755704742379868333307734510682350963754734666507135087127434593173339774889319127085848651219147873022844227769571219651314664282386119548456786524270196798103223296324547257755799215722820508845948297320476571502703600936559637387966544255853845751967268189237611090726870330773199149315533403623685472308037660363493052268196198939573387519450342956254888078916456464229211252024392739312136327930924951547199497564600827925045977439769962171708037365847311608416315145732448149954023335171225035640174754543077830645040294594868653366308442880394249084714426661188115383475428030531568285796126851367331618244237817716390253555816201795758340862714391504564330422182779053109585771894203957215411994304032793878266292556232061647234676712235886319448833279963702438795734557831444766547007071659558453872934174704590360425994053623782555846854578785116971106846630395579346694870616162981043993598892732447638076966022840226291502169452820312645812814410708302441880286765834634924432943994653268747411681817724718809420630330451893838341564694847701683477665913989662059872261327794035366273252834687481202461358846215163902926049487797737488624580141290708459517779415411813164972942782558782866539533470140608800414682528491772475071014345055238718165982834087182512899520599262120188388482876091596527255258384340372406675191140907027588529965972035770894046644218578459103257410008383011561034357639574133849028145166800634317161432957658068791828824077449165573704550921297081885402562349523972529937366876534948669465325062622946924346542429956418976065473864414095773478680016017130185444790333415215077303794818234925575409858711685802235102160679308175332306342210472167854105146978321689983497674859700902988600580683653582650892698835121922404328504002242510369058811675656683300333590801341113203024735368014758027205295479088807611329407539533539768319586526747871223642009349362741743598890614436981503887888493428216806926442678202698980389094559613)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1862077027363117149589393527327,227304325025605711818478113,1307410975825811763841018516008,1916577303738237693382446640609456393441833,3268315252937081563728144912938,139582773647307166123072249124260756808947792237103,215211524946524076824810114,4364990335613596728830167833987964686400248217827969651339,2535528504486444589916928037516,2535528504485831964019036934797,128623563362609897829503705203651732124662151828113,2179001769039679858728206488294,46770907222127118020224476084509548642991715275533,267203747914057069894882063,140244263935381086487212502311955845961,217232315640460630382521717714277165622702208247459823859798528989,3800984084627661768741334894923447406599686472290716242911,2265004514635143648297930482963120938243044,7376539185599120744455382983707728749169231925986872757354406426896234378745805942060253132116990,2357323175386123526056546948095]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1122277729643609607103120601980830068251637386437407216089743297869320985502830209134751231205481555346913030078284075765108276625905034257236573055119294494204358061989062135536769649923395536655771572249089152409470025820067869555284363428765292536615214852433848335696728940927466798735226609315546072413956027494054379735448460507073852517593726681099307394335429693549989049708979524654179623382730169359870688702301166253550492100796304174430315046580522639888514850231654822298800320097626206719988530059868459405216271537482306508587379927048409241077875096331649679638293552412787374647085946560121019906353538448796798707717058369624901486307017283166746976718668338461086984622332292308732376113202650407441037524774437747438354496526965894400517627697762201720751586046926891641817888206973764989604797722529713661935049548261388521758809886500294843635582817102578587856121826348169015529132601490223214642733769858402980371256029993003699173788530565864859421842752466395254208237650069657759457260246365790169255374069119102557568482689246813521297462944160582808236095321707137589281308306302993178953191967491634665222494018655878727711315148843556583545726325896604066622991637800563968591866456380644358884756273840127289394247195345342200911993487539462222046737544290493387350669717600684725506782724965572728067583986826601414159388827707285322754494941628476686461725363866207489715472634059605255231647785625860037205307565617927553862636419665468663817997867943047188263204455436544627537400195483235307214533824436701059414126507165785187617057396007071891475609761681317369903055813367174611990132984876662974892387998903819012919105993224680978211889838514147360690758706550033088464328296180612025078402987423828243038192270996836028594477675320842694548934870945662617115622812094771767649089125296918532049737231216252622090215256789278084969054637229604247725821850427751611802308134264021668959139195765277868813995997161885235968807846830880789972326843167597765062676839356185054775188250264816925391422456395644305224638714296609075613280421869103019495303369543092698569626331169218921369796882439123149205834054719054654147643495300210367175178274665687216733738076717473797963519654026085060721288967800203357359754477851759399959223450488041442951324748463868766768608424886139992171782623290256839992100335828603671353767810274424504936571221239878416572808381592614540160829907550387646787106695985200871137575541021973289146602019978806755215209335339222891491008426822176568269904572986421276699721534177807444325656995665740991479740291378958255584710890003367150669777777899076004335355077246875139857786377229616058030902927675019004869223925290209255663378457909417291247129465362021812417165844918458733621417655771621797877818320726717340782025293715547313)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [696981374183962498648047078115521352324247,2436553755900015486608018265323,3138925056327248299046095789416377561166257791416247145789,3138925057057999117711547248518219977524399301244213417339,231514145494140066385312041382626802407869871994256658719837182109747350005285163856929623375544596184857336567191039]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 807031800042751984512981853697425762748342881969419923835115277358438990567215561059147236394832834569974496713485273094363256558620456094059841208902321708101196130410544489048647296799510587880369731228544899692610396523400285525845916837354114860823120226951462283516768974324482516757950516571730651519737153240098420031816474166402888211002238693570179259836458740520685604685493715860380342918150606517128015861639718746007056107328872914268659903788808852486229511377838473469548685802891516021382169414651990174990848384162120956552110648901209837605333246350650535228979868139816519113765577861022795185089295011993957526479689912027914839534350955923939920751053825845703519186953807454181109328233778661211583592506115960020946066614317257656493812438187327964846850743321810782807286340597978616534398740319769896636994026140006202814144312593163348370771625950143687991663775545876248644951560147885447403649506618408374426973426383608935324321890069710616406562541199415104371227203289283762147855986359226613126316168146019618742621659513994788058867508571373616838452324288796123655573920934906259699821568839494531819124658619928168356101914904081860880328370190750783460541427674109856131235329335531228190925103093047913075408376244324666151457883316708158850877342510223579046541904098651702599857645837767523703985576251019761896661117937422488086166002843367468007001251723181323831861467592729761558517371669841385499393173445213510189869664507601455677251644878047868429111171824738115043871848802748734204889113951802874443843422252499459412621726177563493316235335571359202006529367920289137243728428695954391884272848466246751519197552480474414038465204098118809226947478895904418086900399724651916611195548477326170011133403360402789201461328092012508910124108739751369040974432276383647158459455316098544275948336424316526540790291557866054226538950085781207707654660710163317863806193044293730589614168331354168259348079005389143614537653342400631024255666591892882188872435099389207215698803704458211508567674817631444317653758264076456877358106176189977957723909807934225001335697899381805247748951971403223224280206660132415383313761275039255908040602742891185156750483287503732110583390492054468502324933772200204669269120732754897837148905875419931973338254403045440121092714410660439856907875418496502993304579363645153511350740392845838026897515339529085918063407116757188690743796023971849186695022449106228706804577980648708935466398509457794362538511079494411616588195356046182273856889410442648473352305735873295116766967300645152125648703069889078160885248913349185993844269401133788692073152401648532247949759710544229477010739090337841963007659709410643862473127137578456637486430357563120496614384)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [178940502614072778361296476,186182250858887068709836386,18743006656268116523824427928147667,215211524946524076824614864,62868275123024976572209108,227304324917462142935259094,46773627913041338756247743442138811743095444887513,3783414369405650210799482787802,295000774993570393043654622,49017397615842321802759203726192851828189039650815526505600998,121358284234872764949351485885730690707765176080745616629562314261894959671606120890816502,1808381165175338456337886079375991112962659069579559143874057113674668483585562623]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 270747716369350403915129041337125717704804883193781617183979449485357285170379444000294447850808142223897261399105561646499289158750783613452509086722070799956040590108146760386343307452431176201954009352763870137309949015444837857667310128392775044461169619560415936816212907472353106609622447169539859206907447904413075607537288707280456687671132045881619027662111511758802675139843704628052109075586587162133086653290517036180431966581540980484181731464630616439711457002582807277974531071365393502933359386025864643155028711891635359251247477689569849789921021904264418291214137928703048742208438245868795647754024208768730993018712790191058162105758205873916192362535977608381737341886009123838861970810417745359164177851881837061126280597469132544060255237714572299436739874279656198421101921623896263251786739971705899252337517366305542909047802901982157577584987841386571579718391574933095336175953321288962172594060818720135903465291202136469251038511804233413065080344315199999434212182326200753884330013967864809213509678204840935059118827370242992429721990944008786415880288539691788293671406301000441810398362625847330612382480524723591702571978974254987140709781159388656064883357605656931934308320022819697209029366562022175814667428268572664819624425084164145246727983559740707963962117083965378077556025587032789559489929340100879006460150747123659110256535507180063402323970123175322472084699946887385679361682065887595694418651713719080888981687568593693569546134313360006833907144067326294545166928879718740590132238984071517639738096113085789235896235536021712302152899195966357572747236590474147005777691955545858626660223631283224446926549756005049525779613230434351830762567552077606825706628520819749657330043295057030720004181315668055865571480175433959227010782958051308748146286080411027531671394379812385541504968912134525454666155564572457207694330526910859334974628934207076723084319785573848698285493566233513964171137800330665699220346493622703722146569558268439149217122738481474974647656248278515294141932257953319833822140404146211081229529263656157601264169471307281267201614028652380109692606588221802363774230488837166765585347862896292826958677427943986412794250376707185461442731627143566990842621145589617880417853606198134931486104539942975408425372914163220890552129662670783080386385235361753507321245697068647805190867664499855810170934861679793390329494785396774298260796383835843123003192932668624760283943238363549332022675550722635262879151028615501010734734913068370706799260777227648864924248637795864127979930573134143097659678491707524750108969781569442764527470873691117012345115006876025978457519740955397853157516707692705041084051432613213399107316499582385401072412385751425447299006688223290451882067735848444707341835749397792459441173047244197369422232)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [15701118573203650442364221067878255382579697675,2535586537500866839592181192716,696978714916476474264982386881187235289180,15254204377536866687000707178322201,460992695174458563856879977014103501906042025624885640,5002556376946000352811540720803510617968274504895884712345,85080896402660028639841881043818797468,32945663080467015854061066184031451218335645071273197646010879]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 29181205192274389619897062905489363674126609572392772695524289407152248539919638261643683163879291740330695948842885115980471677701814020250256552160915125471341421407670943610463816868030730795098747155479435774895608247842913269660140247939970374823143384605956028998509575337658149791063654217704489373184715899969730878012323750957446352973942605976548873221968157946165027647277152800644350751834329052432570482078255012457835813071935509363408621367658791367667258652496479258194949625348787586871074311283907947666375521177656025807814051701209042714674590055727083705700233493027712494225508677885453531154040510522885428436152727730144095707709223772293625584644898731114066645639460162427906738791412416882940701160712766674831257128946644204854683047312793231389572516479872315111175211217228398370974458918024028237972629015296623602714107057384116246185793948178807700257222386671425865368207760192472590836778680629133816246943416266245164627146220798595504165718516814376422912433317330944464485623826190000485611967078666477685423377043781799094215720970411947733080811062770544598249281892807058575289754319224563228743004314234292207948436213781712541426617407368224434958675552655379383319371899556059439716020054779730806717367553782367173103960919819427229389489742280381393920322039394710700312509266819977593307537648554850683529209202902412750111170233829283390068496594204771989817414950386513281900718544800244167844332113257634536569234386717167629663959228997457481013531620294902329489610111695678698593196170411061591171035339394613618946420857852422294699912217114081466169558392670681072870955972247814474925139282036124420528721999465108649095052733063524760248036077284842008147334849064687491219032867332382942018328402709058085328802835101177249059880916237568794571664773493504713815465289748693491714251576761118113966962200592214985866332176634072921595043725209348827301033672520882192652309435069063520574686042728759718433558807476893021640857592951395473882565195225449395939792016166678342287701085783972173858796941341839382678222489019097558834180102248364351523833667933064924692516451902407979457406544305026512099122529249024133309402520053338792991384231612577989996385918990899771206247481291947953956400520080888539084587746131237711849639258773539108368661573912886328577659196736722444122778411941601852550405599520008635081270446251772001662978941171351111329257001854108217729604822709872857872557926221434915412571798654890810443664026716397646688122011509039076895809457422626111546555469886974115746077103478607937181067154069381260794040428195835781947056196141333998065930635330527267423351249023788825883391698342292120672542656890826460583829518749473008444667333845075832586584931144429617384)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3525789856442185996880531577345,1366659066207492733503746379583384257026574,114633660954,696982703330590948569117677810396588464676,2436519902286258062873483041318,297427631382437072156187203,2079918205322091903617055218469,46770773390430678783410254049567770718149030599645,85080409446566175342656931329540643806,696978713942881193163225410263440180173792,2979284756213989603642954994310598313735065534069750267919146068368371,2476107376105762890976389389300,1862021415593724234675228924917,2476175091301586310109243399158,1361291648753008191496871868773810647391224,166173459780890634394043350048433986555,3585247971820231676,10274598483963218053872963488556864618939102501912812510207]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 132024498691107203639264862652627197164331657240117361706815747607517518859670122721534405479743078843014929075758569469187411142271539453152096966160211603357187954852020756908152569695038732848686653123996119766375470634377286069199747190052612682861829818649742925267231911173201108808411702204802273422976558954148717570345589854658107897539937179581477669330577924245514827412249797824078204993507229277394854784902533265371388884812731592763466497617625300610185729401096295910401166318088218549870058721183557663735008001914804556344700882665084469690460220857146478459273003095237715683464278635746722024613615572778843545402573522860320561901243214289909465542973678077256412975674756586071420183497767515308230315754274234318010594767665999749619172902112144443223486546304306943753944451533629115893617746957474196343633575113059459990871841041341695643621083428798086572188638254312645741228973350431264001177970277448879456859968587835597547572858798226681010700694897023728409703630562997811656345603390613380250035153847461158016990967886933471973121640278575016921572920917607416041431358326384751159111832606688655178945058866028007101199736179556320540031965017905910019598172381802884421363864221589020505490513549982252322323514147744188469289061123077825429566243066219568914270389760447661385584174091768491563494862296766698349166205898126135882582457272052330341880920186426155269049841616428764287086584547361682212797273529951527839413244241777485616615543038049889186638784770071089815411723577483574659543052644608832315488738840054253156862047441421950768216495529785600573162850915189474757905605205977965794284503005758588586116571925084955108378632903974284947096566683449307654513587527808150563130205628606860827030583948482884431626460327981329508595521593978131058419059240863498832730780433896427739082909922283557970781792591631971529390633975679434190419066865580743270861007734753076283505053180483594379749986285681117162920471784469712601962115791004503053043289159134021764193896901023843559536265720084395676317723909125486925954708803885538387601249300126533880954143579348954398868228634239251486575771542271834398898601301053224048603891626019885701916907427858101415442377192197950826327066250638616361863628834479413178811324715617757846998368103210645639438524167464376591082970057630758656876537288959210632851118840203179274995829875023782023483599944292731231983790607770255210292619289587541406637642216006505613634744628778192829195253554376522245718097223640709196290074837361927179529213354725076389184591181357444954083229813809888955601956743269104306886872707494335586939288109455997224677816844111278497991122272921948926142473337517877773834429423023437746069972025670831695573670016805925454097519070600797720032483304416068690353570122078058980616319122737486)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [303463109778391991545781287,3733781915305984538622388886578,309521907561303985727102040,278081128271184132114963546,2060145019929479540642561940687,46773226782778588182942700253644522363145855229136,51428000841639209376598449759392926576143676367984230546169073,20365975771641299059039754670267636,2535598632218290407782499507451,3397062224620361103849827097866,822207279377142393703076369439114132217104,44394802394695853903605649700324806382172402339998377238224376,1143478891931747131265361611793079270862201455909035516,1017766367362744684373618600940610086916485901880548863]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1247081894688517723098596700762967477396952152111957945910404455213461187093451969392572565043040238447094207006172007936745751301706424623792173408190043660227990379564166099527704124509455420740358383550917066892178359197553066150389558857102258973257002785319140480683095279566153125877147071652412012861803103759036591310075988712463997880549879461058051786537754007464057436196237939868344446263642356136152810401134953024638044904992666352713528441159972278052261067635357063823633735591233335102340115477755550709794992441223483944541325089082430196033051627041312860054687754498531385560655165812057661736607956290587402008060786557605882035675599800824186923742311503534542622750520727144366830316124837630360595289923104447216119572043536146874486283157996103615476640575832330695292753188770917301251234375137456319805182026898304420465623913343575599173636179717127725801804996759848298220340514019318055648774082736311928900850129376874262538396313084170356513598438005841153325604802384456292657668127675291153903640286144401126564305980589014524820131867658415854813558670367511948322826281703458128678088675438613055118097146225439914973118601965879292882653647473387194319918386168792240797335837037829600725824281915167851844515143196225158483350997852403546777830492107722584253289947554439541765619114474478079308178017109321911540146921898157066192422171275687692906178411836413973627265677784238859331109994284352526666905532101668080638276882984715040123567465726743856532672936065882974272707413628771776181633721505334730636769687955116731544415809034125788768785961001725367125369297315558554030217343923180546469482081152703472165643207075973500760248820134723827731075370250551438171836566567974097654331349823063986488088977357245948595357622604942697113467808335811328283532867612411906339809894599408984661385679524936917850956606975171367256884505955593975275123239272068412910036003278596283980842183609153688386160044013217401848409936534344102677695593000595073016138647461344976473188041752950381657348043549590313906324548667035160199663402153639417087329766013653394959814398920478061805167103500988916033695259653538927408639345077638719013891086304868986823979608341515310670754849444185808698654850068874424071120169671849412382020953595307198224807773053515184480537524422999792885127667067535316110815932376312137961359212334044373815292818277374472758345284315069438314738962192756486040865575359800948534559143311895790754015763985379488312777695016089549265197435603215158706304010275489078335698681377732178733411936834388917959437572351476038829026140138615924939428804738628581960432348993344650628498579272016284019272234242529191910276644749491058470831213265143134595952246249489994231906715688537816412257915180338134251508313164666229948087799165)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [4149729768505872302190252547634,20771049441046023515519247469796917,261155131941134673973370497,3496097432190896545068362784458,696982703249649489134168797501668012842702,263574018381736817709801234,250273620558495683493519158,309521906696472113339326378,5419287401696271228467486535684180466573743544924610387883,302263924560206647998701485,443033765865184247385324618986172473943187354049666991,3138922041247541758946899400189487496544636748725163024310,422920385281091462478669783789104365292287767530972130444883419097,422920385354660231194670894052366031993405690799181168585088589811,3138922041247541758946899400189487496249416772757095866360,25714049517547229372435720344147446128642065822581808299401209,19797810718111195164373860970553343]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 38595357799468601871220876691866384849343438684259959975100679262482278927405340712712572839094666409852274109126462022755001830323314078551842718136642393205471104283336449735705740176506864822870735028993444702133945466064280240426534535857410388929758926468729548538816259104171994327666088928777019140022943886192480842012975262543147730670301245363005030695955081661580265919111828980872562539667564757183797153561770818521973205405087625752818021864495525440277758143632550589635620328392459833780539322259624712784770375501984900938881098101565785142448343795374983925614538364230205074706742109090947744573696694117001662088751724215644252411988563640089316617793758416658788571876191067524774819863169348247112321198084163839346724474903620365697900271940300874008954850284148981799203750268618219274743454847939657027851223214707530498280478233649302663688044948464606691764218670579782852553536448142406789094352641117648761554373221231686020500236520320036172134524146639081881504628004318885994471433946075011922699633841618760165758006528473228669372789860427873814445712927800829833897310603986986295364507959453408878033761714338642884844168795431584593651329984214642704241732862871127436128573647134246327654761604451483409861181857578531513035559421769356905683021924743598163552522912418214575076006557277421132423138814856669432601552237245999439939927524905715769838622367913549408660247960405047688222709597394930401867412305872710379559478821379863403317789051532909890289512035512034668208420117180711824234600998550637586368924710510364594099193848844328970622266013142368421769505479390112426492846453855021185861307060421163482793813929928746478287076580735234616778380305051746589212771911059456312223093597557137121973738353499079540392501211880202012958903357300388507680228440469311731395839089538348676963112073883202910605623473013164531315068551180232021700274537583300497345375036838484476467367148758163292197429917265987494127434861410579841904415301617788660412975842452856774584417825905500599019356288433350469881946217633754801309709736245477440937574277229168965876541141746904672712734038102937689793060022801730655622383347947073313115810655248910922996862737645426535411344553020624296580139785189272524027889131232229204034074262934314488301574849410370644588665897327069179604142565201414432709090346612570018658799523030207863917412811966583852529295320609261725856493080509944369986736605251166493804997565080015536207420360100220216505675386802606382280807510345871684643513641048578036905359078647138678318979708901489996641607501488722685854626523968935957510924921990065105529209716192512029482207655866919476939231860631066808300767136289185385421143697212125439471138432138102337999743775586916683660633286974219687723341141263209375838042155638583486077829453636)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2416724941175538743136236756992,383169194488225312371447680687193297882008883393093691,227297536119247087384551506,187402984053943327697821891,5709682305686148469074583464610962567828627669,1624356273226525499034433773813,2535530924109241540995827786059,15416493375809273989673173392974196,3138889117635005241929075169031186866390450606028701983228,1862006906713001397262152917501,58466756522674718673437125067916693842867333652991]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 491808329463869692159823369548842441021449469815594829018878712170881431963294165621586462357365179875744190642720095000234244543436422739240995840598941187448794075021665306561012359161473260480277173834378040092173343851207968134032203744591024314967076217898009681406198547377976434803630112383698577952041494598563164760323529559753952936667342130079045502288717994892721283054190200481757129703421116120788092578704288588302062917446581668768408451469268947322046641662291893526966624590558066567836532813773594844825986432558158815164674952926409854726760304998051319580578618102027573426242325273049549301606977175688173605112753783838442376767926877319741354522827967413104589508920619736904652336887401714600854625719605157082261096643215731061173856160865635050937896638297125152768062477195128311804977952207091044473746374627177125480740862987122315898013926809101881635822016592960803254023304776167578254051203581468889574818278697562236709839642180675951505671266871250707360011959932395302550583190814007836321258739481852264269537922217307228009867497604588242235849025625321661544507232675027494136649727505243443806539950583481970419477567124375019274134400562314100792580091775781469627760075534376076108919126145792996968529943616563890525569006183718523824256337066610069823342099454970486876567580250964564351898852901647867608641886985060027590212528015964906775799309185571397374138139215210591258880199001692907713381222052879094697009499054157180390486663137633303542806973770706411702240830627015656817690883095310127140605428958075624102734977359734602021406257669048683917626330870739578136108484603037447778498064716573772081798092005181827650133873378747081872883430632277323443402252397726603708113894431607150278127601346574956630388016755252551696589195236553789414576675600914551065794165104421504373410232910819572177969034206676742579699655607745565043968544212813858450117142183370285790543536447062137021357073625870551989986217692054716614013817575457219344440532489939703540150293244341899402081945743442771523125665812556742312066221804524842838380952527477662947597777699777316451026673582661585998108921430377220960569191052474589233051916817762695419383197501491542898000577117150172315774625125721370205126912750693808880783901164421725509770819557916395708843591737471641861839565832825363853935809750924110654138762141387330645561467522651188184454332309997967612449053868021111285545824790498927607667593633812500635932803818056565482873292263081106570932095261111411252683019371716839813676015618253233242498076329755121172446051526756801612656765700951633082229161802544372723550854635405436631673217057380015269428754761401770586220916548583489694058280429687524056052486230817825907886614654195885492852883418236510981416793599188673295081703291699873294196346417717049346579271813808230980459692)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [383147271963665348827674625414702553636714044404949723,5709513500371955371279163192302109433149350620,170158709047117440191325819968521396959,46770773390428684779127584448718260343758779736802,383169560042067833927236166057196888420533741692543715,1862084287410189730055487120103,2060145019929407421476946600680,76335344332306463485466839746795531395111215785356208146113265,223814333869673616996856922235419651948570064545185270663179821957,1356943079636563424587593704340,1725642296664215659123477811873023386495664781893261842167333017510889,37766403653481411820613394436648000966484412950821372062229492,93505086444916614084787458691998004334140486826407125351081354737663302703863520515482623]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 40723357308083778130781411178690674045511835003240900944292541236194947267684332076346719604647787046112558231345093921049335882205797303615398592662247415186668522033560255051439204301018459631499129942565438340822498525710312677923780083774535641143183021352247516532590797791762835628731795331949094368142723462762130137801935013566482358064064224448978457920714338979810795147828191606466329448503205608084594720348596902684976688882147521315186919674329301308526198505095825968757014513358193990218723699273724650525059510829233392678870712684557608227540379247377120277874017083946327306255529468857160528517067963134338063751063282959995525302242858783997167690425939309799932190708973106156687216779493297183070084915456594511260715009515577545768148484913511269649689039268132579262289184567109473885297626908874624978654224051350975959402054896605311531247293244447014688504785442937962364562595198146830283431127068351741405653391701861746079312720511926086510063196507961486203076143798092646601734237140073218668738567246654058870012209971939508506489910028760924679946278587633945533155909287686215574103303889660842017625986285204710763822351875352251602743641496935516087889319309201565302677707508207758072588908666952805406422805956123178445049904841297528324552965680365243018592036353490752400574281975681890724316965339182082849006416843062047181621682241276929443126108924869000186003332785986171947617790784065459018565009792438529381268787499163100575111190130832033710829766759578166072984388942245534511334048453039324856029219378945971920073669483799815094534995494089478233479530375451146486267718926686428138468935072444357962173488153769612919002838339565298240623528090807775612138992640028936437331312590930947311205362868066655793330591030207012027892166089186318452116557256889605707883649547114712396370113507371091925741363922799497737372008788226577483887143343251945899385951582096849989534783941690487189102443275523057033818330196574905676210290285274495702926762062745969062097643718837429347060332381336627163676389316735430901148122149219456580489377491045839540281243789818925106114620277385805655230194855106672846736440880845599501974042688554385917396193911847636388997238671931235824295054066133202843682225741036580036404917450016056910547968308885110068614357754582769701970168891286136617751420088376214054344362919004772917936526191660589504814063197607653761925301894130911548802112217993276132127000274260845438634921306000076132876895147271641193401834247837465953678735464621066222871324152395062444053877915027980550226213717368390245859784218589707726884181269026162352691023011365952953172173168819724608547567368331268214715028827542760382516906052432135632842134211763249464003309906296258751942434419777415289541835112488)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [25714073989595263781113407619983270917986819018409247768994899,81488440516912331826547758967668107009205654578264,17850540996659252407963183596758106,146231631844632595875175642670782014556,1393962747637243261255917841398660347651202,282921554708838226303345795,19229903306032594525466783772107916,25714049466673454573654321587199811763743248401564075886699798,1023675710514405512932405553099498145342756,36453720791757076981031,27748544975168081707646068865164585,8251972706159904779941908111781124901233648939,27747218061667197412751,11463280013416733469794213535717027310103061919,20770772142470139824442782507394524,20771009875323865203289469905429994,288959394504172196780893675,2367161405736433252528250480108,766334008129285576809480287614196562318130034286061046,231606707931714698313493585106112655524374826285960480734276787979968380986879]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 55677135176874758077630911399652551223301437509581401183282056678695028436205420110716118827098297214241643979162175943182873312343652574927801856219076457628956107238745655464119378150631363446411304970945807093560374593698051655534240387137639563711835116538340094745479742374689155608888899956384880130306550898289775816352702142442570162365105325045302838923352921550591124846548526758647709492638870135838724819489855856504168119889590733071236406215048946686375217186444724945084411650388719879859922905882333751623153360717524212942004119358432500018194439962088055696538692984584353590378465892625599369304947010845129045964645413636744058971922175278907290471730277056052325454751358288536656193941452221169975775601260755048399132804536211444575032943677517429419784769709383390081347731417415462252463403383135709202006317048621383216016458617386718709200465417469040138111361768161112259354833253557815204390307096204640437795784928411999912315870112943082305740672121227932144746849960199175776803787493287781047515001090575073066196412817931593470152475796374162310503886683118013691579408507891032216180091153813159182211603676309676090246854782755943022250212515944259787936030645241390737291791541114603380863090298357970516413708853808009314694428277634079585392114889113579571779682761437999260467328569133476240462188013737617827281570624010428746871391294412323296510939405796514852405434539210377855721986678082926509313967790474977946899178052737624563994362655204649892880173174526023440365174370514913759349046674042034040309848150466991216723069965200826044543918863692694859408497869260278193266965761698475100174569644037791603217590035939677107240992830881116482548061022001198440573419020736716770030534044120477952769498227164850385361518207126531214521473329337343136576897600765962362332531600997360550347384920458642912263927466502815689643694808828969924703355190639000817819681672052843879794062919942703143346343149728887316150532080865202141404778435133834822889737408755398947720970922569027495673457939477540656957776414510599043321400407515381098765826147948982997229874982783293872848830513394831284597732515110009713805525798029963955738732128844232559500486686624660837084328047228698621948887811191594886579268291280077459689630780068826474930741457240718131404449181362517428047176999642884366964912801071792206268947939384816829424467512499212827366059693240992971277073410879763240769413003533705014035523550509611214652705106167513097026913799795695993330909233751804266543558020341443265356058849047094047859259456755789089491831578511783762967699796507375140489281261741015782376963668726934241409888863372171307536600440899520374733887096846192949833377380146431013273493682031403361435549191863051705768702632882272178625896953328208365750639837785907800488790853316)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [30506011840789780536712614140765710,309521317247553995839923728,309521907597321788165482004,236611995357477056886263443175060727317,3138838244225581869863043950947743175752100343210272417303,227305210901653616742786585,309521317193286483294447134,28558900489821163023976310447597087,51428000841639209242450935391414302534962050108880561703052835,51428148128849754853296863427389455112530125852619426631345705,3138910079954059958403279498464640846495082471606624773764,51428000841639209242450934061942878218302953240682899933062789,275159607076763946997125635692680603273,166172891338591739148200365719557695116,2198774960039219646396269225648,20771663541514236550072381660653270,170161467454786049934808116672653584093,3138826269045604342142042707749776826796371044487156786927,20771663597138697861373962836731635,3387150241825214643048379279095,170159196122080137613480484889288042234,106350248156693229353967225722731292415,1862147413749195516107245573081217633117955,11195671072365865904995880461569725013209114432,178940502614059584221767498,32141899816211847043573469361689742453111188327914912266905546,122301957602279535903068568305814529996,562759980084556590592736363305061046272389307714594767,20771663611641675229852597520721872,70910604332839820396127423229596484382576275632397126091597790,318448676297449982866868634627646839657769451485253382799733223019753937364980,170160413235029495222262270905730099189,681321448469930316839240008468283676643647370245657728590092658687]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 31855484183340385750914900382329993690134283471873738690261208816851715605401518290079837044910856091771181434602430298211523267052536990765823121173340290125784608910650763396555446698954057836458179932360803274817968822138402442752121058218647867669810305069225079916181644469043017899480111177602126242738696372547108252934377430310512048742416356686293043916856266887362187373978482265576397417857231987783472911467326460853629519213576413749258504951440385758595064058095818232359495460297760225393064178063182100131089837125114022657423550710999130416712582938451618828248901423551559740220152491569474682398894121290086674560751306790165705188133641712475383782592255838585250217924802240664728707508207131862834891212484780039308208137041147152496166198919149306310805475498353982399705588822609798008524435441354462505825680221175481080260716107807363212223374468285808556067415558380970702626874599184740698158949111816152897225691279557138122156866519232327969591796594461076814681277229059410551639367824519288117171094191378624235955489300926673198574050891694917315434976310659184809733782749152917647502771084478812205826066983769463953340770340448783677865168008716251791451566176097485240539230990191492383861133369847090825344845562192733022206782877575234399566205588446117029973011429730180621180910597876038011635646645681203838437155971085818058009938563919219996342166240085046747751480789100248588892613078170312174186188459525960881534561817810233328817547361970000222644961530031512007004396047049184242046559185479824122084272151957572165684178612320305780985891042550728339839466342369203583088995815482611904019956334578345995773387738549013487558434678731000018857860419158291134919581602080992676701422834859578766701680872440317361530828919365069646784655906082221085358044701463548402271592093641519851994081992598666966851681856037312294771939983906177239830584481331241959299255873559145610918269937562260873820648965852885565504115299747163250162775110074232681672087206569225078668761671542029547581501290888308886522046970408022009232034818230446377929457177546005061006148990278868940474924877839711523430320148975862846177653103250735437032412399672133775379165785125816858720292698005844254658824886613024148269390714038739466781868265442350682500724382655379181322569322174905357902319251531492153837062509634085920669730737124220507210190257049393174670210442950881736692451356710346657045980270709788590152540071804291827137530748724001614169946861294039968962682873380539556172634877233970560422836029374261252291752020534102249717090462113250098529413949602259892066276878979529133645714388518743607134721766197342262206732381466774210911600827016236693721538943486105492177651875316696415384782747331785605271093405033041483489992619343796586648093420398108124980305897579057901923128816181745276843668239084501159089788)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [383157503545605998796636033106862024898792173391636690,28558900526089675536221329599490266,2535598632220308038011507206425,3138931033868409780891143514245008708023806033625476557177,766328160159933071083741560898122004142491088207210929,696978715322273232442685178436080498796982,115806115257567554332891368013202474104685243105233588497549033888007848094179,15543166956796863550616055043120560441970431748935600749969294662585534907030633507327]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 25066220142899044283296737371125478609249675313800635743727385757993773448124016745292816007671782219244151257921143275954603898428315380181356815854372392217324943031468418516735769724504978536034293761933633510158819598959483721995280478249113638454261966903871815864067051435223743637223665258831625838829706780829490775982649560656969870388942778153690169760467570366097931028979380140084937883805368378326203395536733602242745369629628485668983387861798533023141618422252592693223820457683005359551018135048145452392894153812750066954042068165432088542756464626235648128403622722899682006467172213423526189989853293124894787348139499300618667242737946005309488412666489091992742490733673335699148954019160475671361049195532327056059084060771725812420333036555785898665293995422882187110140065508080138711190719788134104877687055129027365157793886169551307524691901507756767173371916274843470352065385290521309210344322305094507687560477954551496370249746625145539127420779387751141636757131173655520767971311938544574580261641210125597086107110697484977157938836217262300452155421044958170155930930190059751275584840049988709528233699823235231358049858939224654208528783673952527639647679117031320324120397442748321398791715676491963750743234659740635954770783145258028640809303216784836898260177636228341923892078369868056914198392881541670082129257988940440232633981191566009771258683403831477325865267468632959494288655704215367976404043009377802738154118517304455813136581835600605933642280258460605767318274565287592423726245604978432285299752814863994712317680074250518860467242126590129621665351840604972071746223094632496434925775360761020808111573037615889017800648534948652957283606502879471320375569053821032361879420848838228657719824433232417169406236784999819679817066258575464175787286331712856208095340669309307185380976748550656432716161583618843905975526374528709949795483962229411489691493119865326855314752779144308906680966651508481370814363965481806495477864662827750167992658428379498110905230029492767959909736702155684260908983517690610750238581751867651818634236558534245679267675561565815328908952825789640092600997083261799185740959637691693159658568771810821578575622948395740080163798309736372380886685809608862596235242669509759369263591259439095247750833671838138272179177040834960189379110329032094361524811852556177180058170126489909943386436355935193489369965077910210053436694649854283532733650806349194922604608940979873101675508935927497912854108514520441976713943956846074295526046765366703345903015328345710823366108988326831731538877514468454650108430235555778812762511868231467357221710788590972541407156526143483460484536058786053004110170810798799594784939244172504004349781823447724075479544086700907849127114186620)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3387157494051966757516339898919,17039163253214016248940709105919130666702760524,144231542195280534396027303168565635699,2476148492572930182280358292093,2179035620733156281831045229183,1393962748367875472442148667154574142270108,866419994684061,309521317301526822622423723,20771544757308350255089959535930117,34388009956583444474635,46771843869762333313109482779175541284296238623500,85080734133479679407415410038395661069,51428049965332635551834210989483090750718086485700882654128917,1307417024586530142936145750807,28558900489821162807697973338237720,19482031696802539793177,67234784765374399463962750951517235289945432222490,1366659066207492733503746379576787187264326,658562874002214324128234404660805637977517125362346878,253901430926938898808400768,395143278428755243231763206136896825397693753164622847]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 77463518437418876733104850555697705853831239700488518888513444119390896657713147882990393573193722122393651861346731006076010967056273462132419528143871803269103163720154704822739233712268788062156710572628960774140167915002602491331602315003723578352097547939195341624481411646236537555302872690935435214586258694773356264720441415786740868790877998057964195694163370557347618343291020515251282140656853904755516501609233187271717654904563059599647800257217643055421534337819200008455100202895647584879809318268670764869409343066626515387691175959222609421418227205586160301100457422491771222970326685609491006723120954936049146959563205806435651662053142295914794829909355361958731302242908624317397393882657006673458419387239751208786539985600175384409066453149552230586321307976417203350314626649004692471131760205451307220362914406134852095243761179321249870900651679654766454941923468395198927825145135371845287719648175389861659638445715310373655695099573191341551806469068688168904431086571470611522786790154863632256348095950283214368489358965124428205629760631459871152392473103771098931841274010459895416784208393085266243126472334083294594255460937938323460443945671926522637431995178351589394541398350601242147626720973163536970977884084855081139716217827067112702874795817406363722470946533713334046550905326855504508817973759395265776252474476815880320117221669370899571262168669953232098635376400927373654410954170741259859083071160179470084548018881919300264953124023147003771643544238054877559456167659325942661797961668593620312883970469956240109652760529736786224899209381217132711511155486453358162182304250660872775171191172316311082463751624736406986168647824427055680828005347639413872148222763342413949422469440385500157240511545766114040065109386008969185656282151580288155326620297228682375064073343029728613181895607682388285564400103693737678163921180820750375810760107409622875680581927563555382600339422932726209682736611182457893431331967782254253591619840826394555785004611633674981352424981076173686502438528107089508298928001393514427495890968716024704897929810014688641772565530656968238255885702550344462599309930230339916597696599108289397782373220898754596627728278488143131007436257190979662672560953411883947135204778079896526119979829765651815815149675190956395115154673244072744892275787940262439451961009402364743828295006782479610317357536061002328670524332279382413199993078963533069935404571959324166851751881028490202800900897606385277043584418015497979142905502903928844655961407574514810037757670231114016569726445056894150186475731529892918017450794824161548722476234568687879921697377481968253394687261043202785073729218098380203474143695505815495621865828641125377708953458162184404689783742394801464025323807613242973740836217204203082234267233862481732153657978353159685981566389320610920623039169875954367818894976930566948975725467318009070994894036753)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5709339260513564181740204025932414395911564289,383168099923229157151482805517577559324540706818124819,383168099610882609431037994954183045598423714049322004,2060145019929353439854069312617,383168099610996946300571141474415847532588012568866177,285335421148453955318246816,5709644176778087017568228666823852095292665249,51428049965312174528911578348628239163060058523425699598527910,17039163276476479889332722964336480395108314535,3367337155829680722554127019432,19960030355466986186761991059467693,2535528504486714880661361880494,5709671378097926728877051469316083148586053039,3783299521305050683860203859376,18824235340775347997534425465777591,265995558306801545015487930,295005056259517751550963132,261158970233154638063103422,34977260815278487694784,3549230175824276938,628626934831848871877604335349947507056230213746833175610133147096,357111451652632738109840497288954314569523420282940961552203345398,4512050030178053212848098952268255235340992226074498264575]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 56060539191390477745754237108170154318061149240953644777540872865546613307749727864344407285309235702751301565962636170005741011995852976041330574929009489383364857701468850724713572432015074861441459051183306962503246999170932944651658406335477824031059201346517517713530067736138486557698736678122278825949379671928175099685080772394398762158442803319580828700510253969675875730927957383641052939797757864245417814994005711792957136963856051884706418104105724906560759978914931090521341919443184509222382637890970150947985892486784376726052857034701268166682839616613319598691827006646626113333567291314744076650903480820444085388595688649939102178459163466826725664091449995521195752602579994274352860314026311226071154344475245855182099722703163514575735106783980992775028643488176434973837086335736740006843120246608191763003201638693710493423538863898760678312949861635810644167259910621347737570084849161009437755391030050290585711999900266459330385657108390071917474509344671767280496862571137006424370668127824519039503155174289074591546953836083395018591719733732184205499174894507563170319954654728745646571249962404610601283129159632759178999560825683104645944302578078171082090378464029888321753614576167262088986473908770788121752618878071478846448135225056591918502903973907706473239174871299513605492735973008414285200697338317813190233390659771584892465320461263837038979998480340521021223736336573782402590800401000377177700209164616986261157352090743107807701270290638640884156689236881276981045516053631153768888188413171617619734851989202144898368221765717414358683344706470019822301985388535202530310552377116210116799039737136512755350784790026600122465805848682341156572405632038242873950354226678657407627903222956666229844195853433334997253424487953987311349302154432997578680272564888294327941719050336093798054832906499078542677027904383624881466637260283271132332995741445851647599289235107466668626336594090191604354115046863743795017117517803778159544504549967024238602769732342912654702390596362885532931474855357527494541810662919547220999377059119557963863108500375517225202012719587724009157082122631557025010211774460403533616451564964845994878526972395130794842175646557733876624209953664472449448752409133456840931724761799546292089048592261036550015389985693546720486518972313242020580785229769236607870728220268587906944631235263467953837035135433689496518876991296824563545562191667156588442109688045873111888524222749203994496197954232354006112617575967422284609313372601761097370021531494374422596533541123053807638401596787233852480669685620450325537232825061749769369450305465602969609906910595555789572378088731169133533014469647957768923870293842269281114538715559300517511870665010542437517263818342235722022865202344622969172065903340886155302741980423655697339346778693288420819396273937168096543408675839459530324)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [18596551996449538076165,2535603466890064579184571411994,383170293290853103796066174689722417140712127477673530,17038967250566775238913589023623702496122793536,51428000662048423869502830075952529621666283652736534171971187,85080896363045947382709650666342575733,24795396738501280460406,35126762262324090007161,1862084285050087471287615647354,1023691662954196221983364078344059964911228,4152134585293598865688740517581877849122729562074586853777758841564826,87048562294651247594204830,5321375305244814318445280927204428978778441306905023966958,34536232504480978464510,2535567194687464722361937260288,20771366446794585816978292242804488,730409567712768916040561104438254665990005277121867543,85080409535697858171204295729114803993,32468539656637070864156,20771663601974991489778396503764765,85080409535697858466352200908467629855,80388299719171126476060336637564706868351793131353,11196161130149509547426120221242460339930951551,15254035992299359008612283017785216,1393921536620168840063261458843944339664782,19481311094466365255567,1465890276201089980684429848464,40640852871619103051616832219406006203455648708587413039426705831609528215,23965397855487606784078789727880022574184433051264725780000146002048282623]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 42120062534651718856899347858298656527271519350607277892332396953174565779456154505291196528162278042138719010564883157491673356800021703077260511072629970968628576346581747059155975970957092744094079769098902781281990133359946791077787460997389391013698750861930598945793851235836217922684894851422677783287225084672763648721863368337682939903205536422801777085241211010172308077561249349862759455424886749088355046107866173976375062942923142777124289105782035114001444100223077759184701055360235196966075569660899667768606879646421621814047253203272463533473962517480066369404705674237126436441376177657611725818565417904278043565756033033695882765657562671965993809113442456970643109824965173860796274799807339345974777942886371591590390555268626867551067204376654610849864522807462231022540350992885591132654343868392796566023977924345023630345228685645004737016553186119169817455147286690352008062703710703784750759055447189362897952599265274094124881272912029007622509117293735971629297585942976339995932585448428216690590030383383508506175362340065808610496238901472062457207833470140348082272085492895813171916550114731314909194278311236377003600879946614372956838961528379228517581832364516077669389344934402633457127179106863732098063095939215334705132037533241308842295965228786287712961184068220500900780286041331776752591335162056052332488024895697493315355624880258544369353715444041427529982087124053175932619278443052638017839609127682102504888686299675265716946934662718354862707283413879980412922695593928113853600852119867477163578523160272065277061403092910810195724353569706803753065677435167000413592237650990985537243961569287897411664485314332473097391959906322773743778251697314401707661249662289611157153487199365070536467651159336602869032067551936805097425867818042251363224196704446949101320206276151512962229736265928082245427377290601996158085656275932497358110340013778206898267749950812283065074726088237861809640010323769508024784000680123243272972440750702499228825629145965521977209659690089167204700309703610028401969765589372865997682177519466005302182834790121672850275522607247039477110685542117442920240031189463124746498066619726824326123665488606061417962544779356823792258954758799000535011111179726458549306891675531712937937651421633502088538027594482580649128950661366015348305307633540463731619874968424073054334540112873918189750489493361004913377548140445941157688533434437601883192374547402431113281300155169691272327426323912087463572259193898844919887879356322582583125522788626973095255330831433274438319252401498434698337463162901166692026280144090350113139350199601637212524417866228053280376415988043531497514521179215892980428606350466613712287625884838278531562132246774063679232004019228820414340567724283237862862077854221520693671550288127794331096858537156478875608)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5321207685984861945232808378390688690223938352172375830531,76734430544408327485832345409522695526187685429769365879353412,5321207685985263374983258936320298527503813480211079065730,5321207687814281293185946523896491997353341497485568864468,5321207685986289209262391344984809170544355304840354164991,5983572038788865088123161797606243761160524830465726411141,57423628245658018838707838746089982401596946900048930093900595030322833073285314470846284965320152649618367738367]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 35085548728954855301745816249752477038072800574011081173055580087828695262980998797266154182477525221149446900901253808178479534616507359881890411465452493679434869483647567295493184515758246074166806900188608365164182449567092046472681767170718865863293788136478598984009596105367108118000354162485513087890717791610650114565507819286967968246959093517721443556741973313453156928158885548832061150867450894146393090170875120784163579969178143190194476431911852621549767360015795944387757977794398582418824192835699833507656549451271557803064249357306588278334848337595921044947071929044719413367079003645814312146493028818237991530621512010368568233282617511727961935000597211534928447762571171867217060448663824439111543549168382620806061169945745395729257598277466860301033189106000889972287656927161714763301133194658987122656621270414846497483301363545956641270915920894661823599940846313966906563705173916624779197457979023310460033307783195293568543621143992973044558809096758731792661730576565414471332883811584865900866636245606164659649820854099240451910980856486776325159577070051949271620075146146557288177030530722421205547977254471774786207705123642747853621803635529820743952449251280373848143028273936693417292084382122591453269218386559018364608687146407751514943870864090686809710784869344483880258303684872478982429111386893490760634853657967677694519612501553510714745807475843360434615086111779661232094928020284613183361836243863285700805126962660691084656178685124680926823260538923342281725947483343103800958063995432332910096493732332510857380979127330586963091711664481275745596987083665938874241328916239641450701448788416313062116853878907877489732643325815488094901996793101158024459348447761404363993050719322304437371922763472324990383499080621457438843757901133908359421764466088218408839904308433709246474249928540719767624670984510719594616562073897641596255979243673912073112935917105008235318767537280312491408478381813853128593556314522732063834101906433747924989043626149140304304606895993805158098251218939302154251407178171671438835495361925861883480901394118684295201084849310798375107744571404584280978335044581833740068470655841144695921878406983856079363974266267398049927218079899110335135215709872158615697524414090689170029298164038681484602327196097072643067971458930714386457353072718700781550915759510437618062575189871786722397474357630823807405505941995207766508509589490589237225821671903018395072715178082736871259065215412654956731284805382739960519184123006941100926989710963581168229619974845664626463078686193940721625839309080005543586073709615200216036264322233785811541922014538580563552416225031853745119221235802646084046860588840813509112435811306705588907253836486691032069620439048)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [649561485105573967923926774289790525779501228541702675,10385792179650617452506596968002068,20771534832029731627527569276629596,383169927915176965765645630618511829079265264102109797,20771534851374907582130056791618154,1725645590084129701750843686008827133182450827077284762227696435032703,2535528504486444453575875588736,383168099923093042210466718935685020093072618887410348,9634618906471634511590660615413013830601110371,20284588605422479766244762825159552,383168098495829012627256716090501661411831993801995197,383168100636716888563446659464828004817820187078783989,3370348804163676693584386328065946501581790725118049958152541741544447]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 6231031862051070059089236848739857573574661328468838967025545562384196365916686384880970534235299994800877689679088086957729543181822105553810926254473947311843642869317404490917453303003639591191557122800641038779812349081227754756605887308793831251563606244642107354061677206671461129063390998512077366041972005665985530980210626438005573523415779160825494758620863071451480090923829933970251358740145314308596856961067942578425262058300225899554187792833462539124996300478149862928194489412119751662290688319018653793250330655713933220035817550794494880862859326326677131307255147506660930979654090275658057782558532272489143995818407507453987784471122386966073170054845464075221754795928389605085214254734250431386360803050251414526276507824434889465560344651227648351482055045233511804251327840953803258553809748482923787310255974345852629513729999649289733104073149506318692136371433318327519100393111977038152267701769067827035949924975551876748408252989116166380244274513763385520640938171164888644132346860204407125168705042042960406466654610065552774605748720056718956816532471099449462658435322141928467510991156351555845209757933658880182896447652530803763728720520067540895929499131099557839756149492816470905501419515178783139713055017299486277189051663226579818295442071275830529774005393480169643332234710090998816950834482135849375468747055019917881039322069099491457785729928506227200639871494968399277071933098648788206059852188833413163728485492182810266394990373895078636732174153702553784055389642832563975532126163898239638459303001864294199540149195200688200496283527164842433353581746922234750249897761212179128422676704979436668009537395665147116695994710825679529113582861588720981552494662241651118183202305048381829052156040229056512450566928647492881975719835461597550737393578524078245413998778427490901548178973693802273218460204572058437401464340670696463237624557003445722297647308133855597344216687642934983376867379438959046767750293613047090472840100052250396230334174604660484779229344832400178445225571273746704682901263431059383786513632093821018184322065871628162381280276725819665595493710870953146866673674852334478096453642862991084488559350914844678710872852585362471942755270228425632876182803109375793001962373149043211632832594069737978715179594567766207538548804842411312509250005901758520970073910100595705530101008675839639248502646090274450291534632033314037175863957771299251396486418476020391724410183352438703092076554518618751453721979797811895841734733505497754947234731018972411413071780113104486235139629062877997209054959650325654719405590999229205642677414282712380106529350873837169224053041419670354888265139221472467157004826170078497687088086408081902060027712316242190525658507817495673101066825659592589585)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [34536322565478410056780,1339498958115557432478834268451795490370648,5709339260513564181740204026076538382764831885,454574999820965605759808654,85080896155065975563353879781588366482,28041825482103433360533,3367452007324336988888010224791,236630168396481928782963299904695989412,16714448743360997212434284463813797,5709322925630723980909041911191574597610337446,5709671376103679017680544279693391788539212967,5709322923636638598316424281790776640174388392,5709322923636314059953306636844792892183082153,5709606041889230197495559311768764889042613418,64678985800710385180544583074305087953299418215595,64679253409652767548022281502924359733637489980588,8430378625872274957190655340470267984642405549,46770907222127118020224476083919252832633009632430,46770907222127117776815745335809240671355843015855,64677157052491819737686730498782831285123265688752,64677156791152967694694794050983586271222544495797,4305962470803567798,790239784523007992885289471884285474406444305138119863,27156814112127991051448,37783183533699854136505,658540949515079890762104101428355478462405992138765498,37782895303323702424763,3723878399419478584238955852989,51427412453174676799416923889686201153400359658230252149765313,411049685295701477432816834,253904972629681872006575299,6130377306741092142533131192682988581780241622164388279494,268403669200385184256390343,413471373767621662277956808,3723985993964836027870440355018,2535598628087192530390775526603,6277838130530379231429373279238696063547259630524538909900,3367459261469784698387616658637,28559781940611000341638938524415183,2188832749819478701512417113296,20771386279225018552927245278475475,70709614357926635056086968529649907447465041591277866451563732,696982701302300468184085237422217180804311,166828499292906827820281540474875933912,46773627934822733633695821051313477109176626214106,5709513500372847846827788213371406466555671771,36963498589710955151296744958601107799180715916109933009335535,3923649577312875819247000608669766686413227420199751677171,34536322565486464955637,4169529558678970041954773595383,873017064453368,461000005670988637099634284839067724669702593627845882,21842746636452204705020,1584749439177856331954713949439,6130640704412178467180661533578280041171176092951013586177,297410510623926146120348931,286547592640418585009419525,1267796893830773849479407367431,10385792179650617488535393986966792,20771366446786321243175550312150282,2535598632218290407786259182859,295005056259649692946298125,28558900509164714133658722028549390,309521317301386068491072787,2535528504485291532071268742420,25714049514565401682749188916755113763951542697544003552376088,2535528504485832034396907992345,223678138060719571755398426,51428000662048423735682024001685161409546487593539388815537435,33945450215193973847324,383160425478401326953938458578197738125720286310757661,739374049410757274553546761592350157972107802056422687,1197938168783646907933009994968733811635488,525619979154722,1173363669739480207474876228671862770311129085684020515,38874410028307952590013089010581589282605187025715465394382412988155524394,100367099473929917360499226163857225003,28640030157249989430477396732704050,2753332193642307786440767534388,309521022099574049157313846,37547225762253505062107963944922756082004343165285596353534285322857837883,143572526677257799496838896751829087553,20771623995146403237001118296864067,412262447948007033103250756,124239058352607228393562359410718467345039623877961,51428000841639209331996922805235094749649814159475820504642891,696973397030898053499291073124651592480076,6130712540143332922819120253062822065957457901543368521039,2198845085706867772596064843093,253896265442083553451734358,295010368489570968790267223,769287699369700230746219895128415988184610456822445400,2416686261009979848927722763609,2198842668742113467924157363548,4248764971648702724182182491485,5709513501703049398273679366455562994897745246,46771888580143087789056074158154091200637427086693,76535843851765291874862053707882381294816937966821678816785768,49016146919854746397546209475359126556435421208728143277749707,401528826109364808529309522997330540506438764394069087495649654252,2480568530811277159368065713738773166448566227606824469745721292518903,3370394880701615014345209586238426112958768272236628887379633894946300,146227574966514220173312531113173743103]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 875342803271432162912633868558119216392718761183680346530070438450680970319139769687774798901848227691168921836205042451337873606442471263547686394928127137923423382512955000608390422070576376052138821636705249713314776317804511120544187392397640404676449619429805820954528580362734068802295380252403979988655744651915897014357743742825059668192438678203173644831664748642163983212353973849900214136765028790074736619782899606823377928969841523173752855168021618445469337698628760225214948674857995331788521179481882120076658615727747610411719018130251183393654255449112731894130299997117292796683748910130230195030474419570130048191094091193515047358088416052536713314107969301234069673112094684032921452028086632002187601267371865125454710883316310627569428125302731249809695268408200340110969209357125763218623539736824720217903043405995888172258724346114152481673298961909467891383817974963377856593229073273692741035378185656402422046668489693664155281816357353741392871399887412119238054047883255238759934483504088889820681138299767720814361049491287192561881645212989014660791914579618836253503481591496535834690929329814318974947879536707565788813755811317410262399026013332118425358157837491150611590565518871111369614251469998417939971488061452863291683042531737055293647016761878008324292108671192419768232050290003837435150610116037603725313854823358569898831007182491601077587826304182837641249098295915817245707536060643646381939250729732755054138075091722450020875507635992001564549134025627263058933822568851530654913832955632448689314788156766057912795518923538463669275052085339650386680501072963429771684167433857845846181738284565743249571945546047108365724930494779467195298048235679650092268880831610515409783871482953424200096732153346634994215628769418519262560987707170957711633932850196383810651882580709105467544972648294446661304908077484847423688929912691252193768738555190617358895425445291081899400078180701206222829283052410553361599504265383532188409693633906286715788387511505335475250339566517714553061024374281096207132118195662893599353763862171039392489241906782559508659885402964998360222601708964915428449631297018116064825033374269638905024900045652436367308880635330649430824666433829731422065920261363741828892828274101892854822486286037016124767350143356758125161782028815263226270590639814055167498010074391141858809326442297778865747528002861585219554463918589030295740127935111520390185176432593360365367621225197061155958500383053140205679700107573157947502094744414054422026390201836406189866029067231718851666505650549239432046598710872983230292901272335976017637205500654039298334684188306758754084073785996751480021070225000508436586747785302980905280460984972489259948621702360396680377390281902772251248794679866852156524267154314121482048788978309525156778937080178889075260576831596823864985926089236855862129127202374232489715186680100505408724873777197006906779154941747271488950891218892365746963857697455034958242987628536745600431222509282635118485054008939474360219186353106571360007068860349521652915062644314142001091679607976178758052973486064206300572595253728024701566687791631104935476761788977161827613690397408250263911938643174429177898776636990253231485322910128669)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [649561485373487827235755832063880149168137998030140950,46771799251935059001741406764540182643409194219116,3367308141019678125708656047758,2416724943979443842336330512109,2179001769923538232430102607712,249912469606897050685832703600873994153,383147637339074681553404136712157773870480147888895948,44394802397710566629055534634722218494282688770206251509774327,3138925047557703257175913301830145795813650286792877176824,28272518939974534519820323108191254082005751909022449296050986593464973310,383169559997466345524584840731068914027746418047219711]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1405393867278952062820024899522485190320666346440933422798068618132342564767308293673664948834030834037059084487614567144276758250565713892769781512965730800985548361806709579976528628556910447799019341162548723278790635003618169605159829329139768852757473942550847105208881711980386390855495474739643495195139083695577548477371815845685375072681663273819135349954348856648996019431882475447824443743992194172878126807135774755504981175935500765974343248296829921153374050039703574839989939826982433753281567933146528376910487660175234525093108775764805084521064983192142565641737932698415042112941579121450971042359720306494750011613605101712220756958197466060218807662622982727635521151050274210355349356064665642439219330131658635425887353075381787660927213467165797469122014740818539922603520938997700049702998817099232172656102008871081230534520438666558612025903591873774679578696162588318403165803186740006460512575859197580424581795823372562425743862266008985185636125152228116174067915882533187436513530320183685081404850684105915977015903204082153366609344067406575699988864273660165800942593202942151624163256668151088248246381724058138860033327488440356996122969886057881067259693807969890582800557345650514774338791304958977459737667719565817423416766861707882643435072011746000720706981589021621673348623556917466807591021999332747465477192496604060857777924724195487585773027507031235451952530686548230025670259832546080265661733943136260886003246890475265369336215654025957990462697736783459660062216663768176607763807609683577793979999984269149642938319368772019775715187173466738973190673363532201240831066300691533020168467717460622529618029492397550848357266951383909389862318254546356014882371644536523758492940980051555742477991764408476001419252026851501017519083252662915463663228002517925617212561077784560868939224045265685352202603204817684385244218638088855874550244747795128251648978868528830094943523615816374818948508519309051066888366860554308832579788230581532043634942435896901799934653771369184390391855327108919071464944770817845124499213436455120969823785481593553231356485990774601389060240485347933811583168622811452657820860472668592323707211802675256747727653018513140352643398479955734303614188404878897266094013919053288484505442794302520961877368658524383744603203650913534914359052968171710322976688487828516899719261016701686066341840512229562363717141513234111182088169509950147100814498036864173924618252515501278580143689109493958308858653201104116529234604010359093064938726525217395942456954828270531233436932350515703669366751037834260576601969932680641208047941968004691418780177949330744405142344474217027246250617285891032931455014563094717594959104780589948153912562854370278504579120292335631645279900431244117336730016828436344747900149310368791306686589286555327554340686206536)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [5040518369665793692715454110888896775879981153,2561504323391780457147419016260016461824156649785916303799342363932980,46770773390428684779087960695759423354948280547839]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 34653219112064402039036498693264351522654460948071997118105183953193296251472856847195173293479501116353105504679922623465485720434334132957637991727689846577308210884551225312230737954089398759150255110498669509478616277039340271260989299265496444979154968892140974090237745600637392035341581498991516741031372549218845546794519270577469640937923412813303709466916732902806635881847696952602982126777724860678458744800684813883840189901889519518255597847389496158052808135576174638065885172919446790797815862089783956303202042158462749672911197752506865600001590357847307147939490679907443707148850360407355331457326946362814177221730844262745972279733683230619134909545837868054942954037401937947814678537740257872607190059523366510715856206965842105716393914847923725685605320090687556739535984458463907513349532816843872824917993254633753180495650762189375018841587012237474702934617604502314363702196344059916009215873184201077488440224206198146145274868952636211289338198028236187736445539587301303417176915486722299079402835392783015423548177992057152976208511433066769001493525179753697575794694486619070948105939386997182730202373911864619892902719034867959179355741264441795098511763973156164173206070546111914831395374387950839781291425027401354438531092393814660531468448112053914850151137169448518037164603501161565621984839571468390746520324359243477427926528456087744313071573399773310249183390329927972570125163405057735112852954375922063521214666296389182264423016526615172737653304909917345547949565042859193425352682533158773960780211007264265938654781957060934148738525479705474827122634744069113226034073080267032457395126218542904963029346268109908301119899071064213652656275004198461627466618773305467076813934088904660423885741154416843040059616829019553673977806515536843266110188153174244457758517710156066076475798162573255092206115421246883905838288582211807815702061067478387854711176518132462430741963228611418098926838154403047073116925815886916609659630912585825534920091477413659952832156035929082844436795604267088892188424008437973452767121877593202203328482910094912091573178572773227940236085075670439787201497820293722811717157618842775690262018241034490434641462317639977940712147054299477948035612674305558391979163499439877068380772988922888309882235005189585745974920255118154629276948051812034713861464667062189155021274522925091774445088758572787908348885071579586679138331487095523026457013647675251932643854992928716457320753800682231843377848307098378728346699531746997422510041002522669502452270197029322053951135572514105800928452249298680777301252056911391469873706768791490477186187878999246514586118098374457314230916606478818762673605193520981118384173930336164689965835283759898025776)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [5709322923636314059947260827119070231879121489,3783299521305104727055732308667,5709322923636314059947260827083032638767135423,3138931030214655671227009293152372845750942959794672532170,461828554846790351815932620,1099418914305411901283685792468,383167734057072759634934193916105715003885724828597015,362049372572458411760052045755029831893905479382228405910810229534,51426627686735266005256831377430173193652892742161152537623363,5709606073129739407595540128345033180401269681,15542744492977783991143183050378461413614610546770702128460246326586919800115812727734,210650096543917280320459214548538539959216068433420774794244553727]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 84775012591156361886423274633353277815486032691796552790873684645022855099769705186706640015160540807263826652655980299360821359095444589358813339877217216292087148399149031340882002644591084072913554494934997791937129536151005540680267702329947889710210518213510427313035346166663881774541301860286033853759281734111766946954748738027926550154968464493275094731985498096068645005438005682194028852996585689325161568445595226235856343613580392023509017915816086527867969250483756576003965393614295182574999563075634374212234542560275847533188151495924815326393586749601715953315791034253712158136400490972399711873263108230781861487343136957824799644595344839085829310839720889522610940624463899530803803893632096939843745759520536083000408295914050698534980702566493919807901825066071129471256554060806671952942030044351228520443543443220043445043858413663953498120515263744706098762142708779614897515220713255494650066720026635108568333805542790473343870499664998917554287289172469430187121750283031781473689524514977505578113793567923043010622252888448235107928211571625955304830348355649185217303015648027920916083214917167112578708061373757515905615752962189761883134395410341721667285646315514063785760994302872170667678656143191032530113113179552502013301415096974130608842133011303621086865512993065656649585849057293740838975973460586486462598853506083701133921711893281818822595506702542248511995837532675254952526291918068296700624690796854062044052598106602230640143854785949215629350521794307177563710246261426058664537253861916564055843058928964151502143055680142871206480750667800630085407152691083137454484832385878471681703968223979783168483393211676426194897494441690237181888180835490416566586641212563006503802413847716825706289163332413152305505158289648191633400126514106831034492747219155914909940671242916584341451529564469951684186211654801406944708120056056161569865865400780480400298708101460942742169940988448418477754423712627252044565063463482574393142977202935363864267985523071530520572669080055387801304103623556488881916537270332602875104701306818434376891924368323209531505986685683100546087573259232294064300749361398613509598694383277016567672268284867160662814984316567979897013241043064111245550851615341262733637378743702579035831693276420297012083432800224022529018822647457519459232544483228969055596128668725328522350492765022647495262701333307538040409497458307555458444908975245826014941767628568589508657144895026653511642420775531578136775204024058920576970110279333455219279543572071305016711083297644071920871448232315256575573770959690215719532920844414202856100162793692621732967226939760774363221977970242894771540708263814346574579175811099336463906496846165598215845117725508464748890946247146697846484565812289760627919046212508751715756421816491656221422957107515691463388632124081569255653767089034)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [46773405036261105742164714002410625003727394077807,46771843875206851183844498193851665240256147782997,46773628043713091048396129359593351487342453882299,46772334600491576272253920287933537882375107018199,46773717246693885170888695502466442080788477804010,421286932857196883642945841044494178156048036430202060907785911788,175073322316476504362678722152417310530203296875619044732776333915511235166102832827432435,6532645641552432013254233788597762672042984282110780940984891156649557062791995794511068566861046545228856831]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 1268631795263013760327677114180313460286378421579430500638588974112315308731720657100691196110124333538877905717143744942851561171986806428626471990833552886611071078843072537983768757517510607622717341725904969254167272886698114371097609194699375944373509847112449557755487569114825743532293178519661396803166462745058549818948308975359439998370355509800954567267817823877729161513942869679246643710377416495294763296255434194303788068849991648421415318351251967319662121912697282545516504960750897406038361438097188689310581033309119908981907799671891676455012609544157308240743083076182387122518688316536187056092522434284900702021017621226493614253636112663256553112370909195354255849571371750208971263209942384029717787845287923736329504817618128012716734710640294397982816896970753612073340498977768223961684534996936255006845250371319949128399565808980773422978631019477707211812806571770131137150027989167791051744970992694225168872298508957836829746128995437250771234918599776350059265553526643356673851348396379096707889509449565799156055412945944279782073642693037672062823941886448514231013280843713462206434147525074234831960594374947111136929160066957190785861288847970151417650648014247799341001287890783632213057259599696982016437451644215179748134263799233268699047073781367114212988190269572851890176099590300847086885953672586244212211099227530568321949955270807763981154149735721721930403312683311976563157254518913810639088240921532346181208440116720197216704658390695440607963696822155895638904976764753901758203385892424698964320664382189124362333474028519596910281341355023752471737315932978287340084271562578171270245816316380777589115476848814551944205557913619593708198491431221054146765509541354433223868894677347233459017806918044097359824002147772382514119041920389541278024590642146693247925593547233702818540729469432520725383676345953652909803547420705352153006245691505638963272221468988346871610690867905677284132519576682878812801304168422937875316569413286791529246147924072160036575287500808585454382525454077609569084607018431482088466811413468286448622434372371070787757909403171287127019221604884810750210910112970507062771514100167035089412590968669072451734931455763889644118766488532614238800483587192971935556123358870466312550924177548688798304709303163640206606671602108396305163503191857107326400408038323652581283012965962592829698445947537953163862434567659075378773852409506989189687951115336076434906372162794249027037137657817290438739839088836128678318291248709425022892369006216572914412703192810275300235479548617030838028039509207527707376292048385328880556710035697458945625089644259300686071233664902845255569732975778278737054373779700791965865671114720172828900542183595999757718930315856036146441308)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [696938833451698493645905862681032646885215]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 352 s55 32256 (Replay.Compact.unpack 352 32256 1371906286385955340256690044370662480475062847974757708473822545134665317361098179398000964414300209207817541844100122399277907431040101860217791931183419203738316068938933988839792828073582089551207390990546498535130647661664937607134456488258950091733905267584950611777356234460540686308758832573407740512936318798798429638063279213073651224615467670189873963237266793466767023944890622067383611841668980328653513806136411024981853331440111240128608711071182486402842235331879092625136872747435668733838967560688789938452401919677744449571250931321412047038358950388857712928394605948458556461185716439135194611254905637249947701038427619738973444286374834219778595179211031546289079538521681295567885877288334758911361657729393799317867825460257468506975133026533001193005887517680657984446330175877678429064814621733063876257141168132580301698646341602813756582486742988329364300299460590020448709766141434336201497589365268820376201482014056020191319221862315110935776433996959991129742035272298076474134965595974079723035740499982758983235904460939658382202339459556130504411417992951072847009432911662715961273254023011359896197401163094771306886660681100980610759536743667981398452923371557770581295268311741376824679194294330714429932657066353235722698063128938675968546079774095492834670556004282141100831639921013147077782786076331532303475462188547074021787432822281566049514102575699766546931088505866733483850588707286128594768337276143138488439092732147107994536953596991118617954533678834849169172310373005903520435134526858733469492202898920969415376161077402563540763206172278826011418447900457324027012483217598823375681942329915671901619716457171087386108912630961197841923448251670203646803342016865690062376655584187051844645751189684855822722268556433911859042993611760804338939053489092907449265191461108169952922449411432110097442316626516522421961663557834185164)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463465753212826536906752 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32607
  rw [show get s56 32607 = 340282366920938463465753212826536906752 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have bit7 : assign z 30 = true := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (340282366920938463465753212826536906752 : Nat).testBit i → i=12 ∨ i=18 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=61 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463465753212826536906752 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463465753212826536906752 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463465753212826536906752 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=61 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
