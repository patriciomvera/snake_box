import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [5100441600,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,59379265671182,59379802542095,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,2911758290802637288882579902486,46981746711,49129230360,62014132249,49129426970,62014328859,62014591004,278079800105610851337310237,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,525617834987567,525613538971696,406868431835185,420063108370482,406868430917683,543208410681396,420062571368501,402469310664758,420062570450999,3268289863133344099724308058168,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,282920816622902522117689407,239714206650432,486040249208897,521224621297730,486039175204931,521223547293764,521227842523205,486039173369926,521223545458759,208928418009160,459651433074761,490438295785546,525622667874379,459651431239756,490437758652493,525622130741326,455251237245007,525626425970768,490437756817489,525622128906322,490441517404243,486042933760084,552014168559701,486042931925078,512434434576471,525629111111768,543221297156185,512434433658970,525628574109787,508035313406044,525628573192285,525630184984670,521231601340511,521231599505504,525629647851617,525629646016610,516831405510755,33021399141,31409672294,31408623719,33021464680,31947067497,31946543210,31945494635,33020809324,33020285037,33019236462,26577834095,26576785520,22281818225,66311590002,67385331827,65774129268,65773604981,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113223659652,266113222611077,274909317206150,274909316681863,274909315633288,257312835670153,257312834621578,257308539654283,556419732115596,547622564827277,547622564302990,547622563254415,556418657849488,556418657325201,556418656276626,538822176313491,538822175264916,538817880297621,279308438048918,266113761120407,266113760596120,266113759547545,279307900129434,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,543216463745187,279309511921828,274910928015525,274910927491238,560818852565159,556420268658856,556420268134569,556420267085994,560818315169963,560818314645676,560818313597101,552017925607598,3723878398533908750322635641008,295011697808224143180173497,398064284766399,398065358508229,19797929666750622442888318721102025,305892473645230301950415052,468440545136850,30506893365331175986269552153202902,2416735833167861125340178551000,454574999821002989960433882,468433028944096,3723878398533656513547049144545,130083280804198016664320581103066182614669075943665,3763492480381300689685440237810,36011917996005155180790,28883389355891336869634975299932407,345287726633213,111413072126,102286266623,36750057930947762262275,113023029508,102285611269,468434102685964,111950074125,102285480206,111412809999,236619865813851644096680911161841193235,32470161148251430588693,308312981921943310526550294,228510151053491476870238489,17282603826867026243898903331508519,295005647095979992025796904,696981373615926283982748220930853237166378,1938453072505124126963317885607733932200238,250568889313218673551303019961871634738,5223346499118250362749003457983529782702322527361659670857,297431763849446150641553738,3723878398533872666546276143435,3723878398533872686337485443404,249909873983393047769216939650610630990,2416739461273719718727813075279,101210689884,33207976841616005435743,16771336546733791791863159814881778714424381800,4100212171066779974075084869994,2828570663971066220,112486027660,101211738509,3733781915305948501027127824782,91354959443790588062777250682542507287217298018713,3477198968457204122,3763492480381300689685441286561,110875087267,94768959908,3723986006510153318635075801510,5296942204771955149173037695057657087079712187985597239806,4100212171066924124456122978815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 59766990854739108220818246967973766085023576973453215023101565845838922895615896779865064695813026131112975600226452159950908992602204786507261086931854556041309018631477684546820749806822365726126780804594490283328883494170424116889846088950943646232307854297512793659046665676745758797079811954737588392171468227620315504183237447157704780291590510979530159359279062971153696188590660590643456512515383205414035014859153989486190271943260476813297252245891255156192896181004498010380006169352488411896431484456708674464280242548798731780657345838433894742249650108092841209903422403370399390218561214327455371223441776440007026213472940838712349773706134331515092191957793232094599165330003202524362962927887613580891585311478265453246851159214307855600227348486270879194089608776509537105782470267097562371135882346455489311959406454149367431908098303412429749931987441417872258103196439180104404665541635831722951451064534550993457410673697050146813631478017482590339766282384841586896574725260331547835425157703225263808979484196969423722312489772120828102632663043797770897008265984047609099670699794530106422521042629553489251688914795329218306397888436477714745141991754384084665439441883874658839158896726992148569551322301175882158549593545959085253469119864318252525206950869822244365256395020314842945051828186522815953070302459502815324197346040992351508420670640681811428031777699711635327230942385387971953406366521151803946817321415009791156776631742348783783215084867647465349891215217952835705143607274720848802411061188062813905199274355433842250031548298910086860190601064255768280719553957265281856885354823166486788301050132201765706023733001006765532997787683909542037419045535947695442940231624451736344122976269174912903314622695369852697912455681348984355540739921891974537034018124543880042444888283591547632321098994603647378761310193745222144145901012468149956954606452312087240790977253032003560324150752855486296196875992719566979498301572886719149688725195525168773145498394567540434825094302104819732196532941875423132287285118625270034614362350333246738734489892166235791872331885349687216028679669255801799692097827893340250643673151377178163228235301232972476648806367634004703463166640976301061294869143704484558722851148614862318109775254607829830321059437346835397068647559827005122434986445155525013131528532052825157220732564312155215738892965349543195607870792793596946357801193303665774176088224741464090642812209368512778062385292377090784451076365489802956337008534202149405041420680523911512376171407885178328532321106477746029007040761763119955390570579962599937913606300176920296395062886355606866506925927554048190369736814668899666290818360016936871868097002561676499401841337601129047439953709248195433957940042768150610215174493581298514643230619762566716696231482626027532312638116438144038937765637784466323402410784764090949545302145609757032483614484220632506248095850321787901506431657569109588848143097993813701565247132226145054688328554697181369629969870382405571606022102202173886467442462192176405798464916297648276432572289958139602390609295354760075635561745401544545562032306416234422636352695394595918315198396761166695970503721247078143224182994626135191229194461620156890678094893910799512999159918032669795510767839419202200021778996327728753060608729721097853205285236113010970092150051185306812196671642077250636216173434629658210244301730911385717172598251902804996046028892674963331801241163542280057885687545028731665269738602630623935735784990728020170686174910958194876539728911240008883153108879802686160149334785803662630330106407424454186356946076079168986496558266094418683083437460033732026921123842)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32470107067667943395863,30506011840789485334709264214954521,30506972598331164416485742591906334,3909597323735077407,3723985993964926163634930586145,3050483746679072898637832458786,3909592900726428200,111412285993,3773395996563080669823899800106,696981372966780231897218115857675073884715,696982703574168056091517481936670884893231,1911606726309908463647973577268,10705577402895226992347561985749063910454366975,4110115687248704104596461589253,2228558062140731386156382589703,309521907741522755330183944,309521907741452369405121289,3763492480381354750475570647818,2466237714718169757560147809035,257530126738967899341624078,2468265072335000336,301055737060873274921718546,2828570663970149139,2416686261009979831326678323999,2416686261009979831332317598497,2179001770663443881926211048227,295012731510465797989471012,2179001770368223919152820294438,5223331519090638650491416203917167622998520999188527420206,3603145811899355951,4107722697297138480,295005647204097169408267060,1377623210552005244576230093291337766507365,33207976830610420044648,30506011840789780536686226666984297,30506893365324092436534248543589231,39195906931,319167042423459685991584628,29517817253581004346229,29517817271173190390646,29517817271175069602679,30108185121534821667704,30108185147923100734329,3711348761659151227,3711348765417247613,26861305980577678693246,31584104822205691007871,32173968282603196322688,32174472690159508329345,26566410312165588341634,33650104160455031427971,33649960036470056162180,43388579648772437709702,4143711926126646152,4215751927441757066,4215778315720823692,4215778316257694606,116561923380111,402469848454032,411265941476241,398071264023442,411266478347155,411265403556756,27452034198080779260821,33650680691584670012310,31289353326164871091095,33650536567599693697944,33650680691583862576025,3855534333513405339,4143764709665117085,4143782303461774239,48701314078768254817185,4215848693592888227,191337842971556,186939257492389,472847183614886,481643276637095,468448598135720,481643813508009,472846644646826,481642737669035,508035851195308,516831944217517,516832481088430,4215875087778288560,20771713134087215073809799312282547,2047375332365407694500056957029581749097397,4486062474086585270,30992789678531565876379095108883383,409780054101425289357420254657293197749889718538160708276448269260,93547479530522019664624067250888598668719336362960,3763488852275532137509664199633,2069153403604909313644324564816465576989650,295012731618618168333964243,2416739460830457272853517997013,20284846161028590099909277398275035,2535609505025602480425011155933,19554154459806832385871187774608353,2416732202847744546635873948643,19797870205724148533510801257305064,101211411433,111411237866,102284432363,22717170371062338806867943487706093,162183666115897749538676589819950207990,2179000561737624267297036571640,19798018802064361204413032713819131,6277865081356585979557655252978233315580182803798645150719]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 29222002039842339750192726129646576909811574826494256282322228896008631661386819152062891030832505616736576695589537666586198015705632371856593265929619514494588153415359425843108364941058307309020231667649038811306647037111737868893011434365848940206391918247311799353581745035946431985173449463933838897282156019887026610112211157835919540948257656541787243722123388268075285977429513930029812281248263146007271667260502075797051914974224369962042280891497275454515381218780663877995301030586781501645981013226827260555650961033592425634576832995751524845020448120310622390057376998998871428281485662158825685523529209700306931523920889217260819570165909594431860123641164279512181135755201129085240676191605268265946921079477459963757126037640402154029313135304431618326035465334050628087757828500591135151776142257910158322585944500589689979243838585227398961965765683904773720625394254192226538333408707582778292674406288806329333156654747319802046368841844329521706845765387813659930314328685027459336158700702820904903965328237239521072853412857449146582096916870606440799181303178918292309083612657034927403556745311924436238922425605427963798762959671813974319256002080390411756533739788340692509893349320527433211816982381025581527249210514879663956990389293504131646872160146982411202245261109898960808934217359916844794250542697152627660834940012053584692680234841041301262082216199896029414840122227403772143689433142190277536676273707745853804449840222676893555029200153681314740028424113630274582332215287205562140462074602610986992125388579276924022561138018432768093734980778654365119942722410700302555776657164228387766206000784057237535064137902541003693733970055956636497859058583928476238551744501695490060760042027956744678649164511456216304539122029979284747380979521927337586096839988637060257784528806827506971282646996799371632290092964224975675972870706130702668118435663224372847156516228340885803011974029130104418807818694154977683696261567806921868300815566526926337644402870208420267114551347851742059387330471903054066529079243997708256035117789822855040539571809379212345731828895042118107408739220763357953871650460324689207644287082952142431517665090722844031841558657659565203985331612626988330497625178015751330901531595506633417655097753743633316723035373014715969783112486722325872430951342269951871827227565542595426369572723008092691936138309741601963581951786061459904531724833916787286919153822116825710312839881861521857906471708282413501187284742089246457206483013029620458293401049929258607183349627798174340837609027660102102127631300086715448898508218671275835581735867051347818292682979839919451418335709032519644188130871448143402427110988806770402418165184422615683365346543155088880720270660258460217069265185427013463194454241253970471714310942857210659208709877989222359793031417306572797481758055862469681784047906722054027777103071693341461530182151385723702879865674298241225588175703966659137323419239978237176129291685782390942769257088588546509170963377852812147381104602988497994109731572148967749299773542963965974006251375323990042480337672353452007497322811258457870892619272563828693616083900187028751831426770808263935084)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3289475547184520548618425186245064028707031984274345711276078345589805,37635699906033354150959,20203696715578226576055978371224641,1137511580746470614783996993217666788812770241674646597,32027385062549857801287,2416692306082340262381890442312,2466271571725911845520245134409,401547308005922915609028420636806013457549824222151913870629377191,1393966071681323238699775541481266995041455,2466271564641497293737410827441,20771713129250330392972684065051829,4169522296563682141103287571639,2466271564641623431916009690296,2525698738683375951245570020539,301058098604371898172445884,233964330687431858985564340729951556801,1916635794394976446887844935023269713548484,28558900489821458297997672529564875,301058541002038669656855857,7847140514837791645316033302692898682260385391293930411321,1938453072505124126963317885607733932496186,28558900489821458297997672529564987,3763492480381030438512956446013,459410703171527897864082751,3763492480381300654490598872384,2069121502376488532259658396730630276781377,27499846955717993708409846586920618280652266935199314994578304860374537647,30912660341609506204669650474177972,1125515574950397651098009421534073988658370132133549505,3169357424292756897252252849602,93181881081064883518744266618621343068156102383050,8631972789051608322764595488724853165201670619470664570317,15482495632725364684552175789640362420964400387431218646949440314780672112382685320674,9318494869475087276313826681906664571736508766345911244259,10385851615283155049269660640613864,393640733709802,249912470448704741061580530212209956332,1181601951116881242089172329829217628231154,115114750365896311331873876353955669964312312860800496648597561282213594585066858015601510798798198271]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 191000680009556328703448919792617329064150001775148507576147318379820172920067155593634182148971712821124502198900137692430105871023305513955477526447493673864240734205835821040260533355122754581923011858692126295838263017493196268683740312796562066982332710090370052073681955213662455720362522033714128090545895278348132870276615332139996179026225348321771681663949498374458867168968839703001913116247998716861439114982361500222672723458004240133267974927511510917313630480940241808894457557294071589216527385610127760579925531093941659848551521535730709238334565117310327883255779484112090030334311596483272859036522992011465110653352691657365596991893264050938747541212775070301500181145324963160666648890848655347245629274552946266529174196714642266287286553564937664851010969950427113574019667080539397994224469295630847861488573658283260494598689246996975251580871206598350957377485821696198803251521543973131652346221478942537571101052728318181647502609001435094329396874366415718187018645758630372732758307087952639369358586425917985587400429924623253521308036406555309718739761844367379372327447905507304060325867626636803673625060406387382533396646666671019876028610592555783262350683166354576768784499907748784806313035586910461565427186049576061895884581032744175545222351439635567941834961646818479706407690034697366469903839733606514334733147648855640179229882818875821670222837179664952299432435066720045048412370706737045013520755339331517868198646152025171624690223904106835117095582110547528062745304982743859040587132963327785340644222582154053265966472618998751127049214289693754326399729557480211245027564080400462871154225964207377623894085474713102759694495426482620203876421629891582270569568592491532695644837718688306748860696743718790931665381523154273070662232732790728433018451969237638963509053831816661469890797101558059118630842816576687158441774882958974856324494239835928630219006018797932749675223316068472043357131976877106112940744616731581874312133202139335724128542850360132754306251636156798136357635336503799312733127605640470210238693293401654394082619405053447032049723124384130769265606778802324932190111060864966772556126105798025667852017206633618394597414395513869618387926879756448765815116890872814106799995666089035521329201497708658302414346827060689999087894516459849782952919681952423811207022488728404339449332044554974300426803199009074038708828116722260058304151323595206727549650874850095975378589828921174686440167628886465574285750209201808386785521813290195618037882608265653762908281309776114591669690147082671710938350757615035340883582553216023356699826291119470399020490824099755953761471627992427415571665754136739742067255989511086544707056070959951615963962932857531754858881363870638023354454052447778015080839982716160469178031887739181709129108477352582418684348341545911108339408434247401221463931283161874664787857)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [49016833681418294042565979089513729569839616539775592074679951,2416744296976998177242364417680,30506893365320402961618717065877154,36011990053599193241273,547623098324666,4060598090105047969224826230462,3981650504696469322,275160580959274943604685319674409391948,401551526218289101304999107275706965972884793164918936513634998238,295005647258146966304593887,2476113429001218344078231377889,251482546378110312668207074,272039746142385536235870181,113023686630,468448596137959,2416716486811801317281138251754,2416686261453242209024809801707,36749967902938632198124,2386998669362771676685198956525,3405101791461578734,308312834257907733994903538,696982703574227489305465317472948042209270,2109658994280714175353414522875,1388496958548881500465190639003944322734079]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 69810124876557176763984409219547942872852050671309976807553828636225485714491784531341845190431923485925014497878809449971104887255854541893381017804341068005720741224255033406250464437701370724693967007815084407152129027106079629989257242244428015514353845579350477590165203411833220570436943248786181385488583935874319250885018648694959884378188969792131628754985738009539176531435673482894765143342022113503054047731529446111936026664637449632191626431069671486082500743618156755563695954508981286587768460371613756240947388118408047838861875804625598316539915607156741302422392989883699200264027483674731049580703384042011609248137990674708596237657426169329440265748977483142670697969633561588726998109381675638919689479860135568473750199917947560769947399686721133093456769732014620070191035246380505240026161611836874174018644409639744818630258957528029082127270940870301991973308085827831870885179741836428031282466757086118005035329458307105153577753096515350464209989006470312557742767874687197191434839399104484816013899637529347008310633098675454520265211088833767523501881814564023869798171283971966659046942282783480311000453103038238088742760180997968601341265696272467502988769840666728352879598839511594621307768674303981914052274113493073109560605446846289317798278334376842425212816820779490992178910435285739003119600122493873687965808201583793919787363345721323315652226207766103255015200574760485818256091444262778573065129152230170264020883034516147095258034376559801806851416041362853297203879097870379272085654078334602332937539717667347429197919306559267323750448841990363335264603085876240325012055244056210120690000351277951770147562146631901368161564300833162290153868540813124200449009283264150990655514591267990659239357520310433810073471468863701743363328331583395511921511773958509895019241294548790488102889270753697905185940429441597803420206251086444540961851772907272580957366297838178256989865597361551340154441736389996393052034191009348389948964204066438602178149287560689886333738174160007221194225024184455640086870389188276989591188490840517320999364349865880557623423415788654747818887130925010038083371423016676496548121638102712398213468891404049346689928921790201105902407203796508610649627458605311411894359194782371563322632719001148117414987137956280659920685398419563864516934563099260685616909744664549181171621745618463657291115981594906148123139001337716757712142794654577192614489149165111336599595423766538353096808534180339396538701004634417045837431354277600199686331713608198043243818943003321311378290891972539981216816249508855876731200483018325349627491458686685043532883927221691826200252262588912136790548712867698260533403432346385595250233801473940784853851228774739681276789876879278668017836431743094295207035568669662675343445189582457058288578091323000271836104548055981197119676)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2069121502376488532262019579972065099389014,3050424501049698372590720620631,3723878398533872666537954482264,2047343430893508856516154993875841633622105,3405101791461775483,309522645683396082896181372,297427631472515647007332483,4233764126655846605,4630230433353636046,637613710826493961930575330599388783020841306316970316,297428516934245611226208589,295010370129103360006691151,3733781915305984529824146790736,44196019524696080702415037412899695927968717465784227413465430,309521907705489559727774040,110339332441,20690533973234595540424794495195482,4110115682525797128192438311259,2535609509748563508814213519708,114634299741,309522350427347328759077214,20284846161032871924516318848424287,115168024928,101209381217,114632464738,309517775202462680950511971,2535609512109710710468713060709,37783526058004213340519,114095855976,85080409416844732296273599627350251884,112486947241,3733781919438559667069225146795,3525797111177821447951516572093,5909940410886059517139024932351003812698251533424674839020,169494257635361510844028435956245076461,170161711675713076072135289223885756916,2069153403604909313643881680776333404281333,233345854962618868144478712,20771415992205140432098727211342335]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8128566596512653515907311019433339323811175784302249895116932406076018035544098507080945655982141385792610963495306958408744639216416656686197874599751093592054701691812636768510140982066791933728466374703239916392190244928703790536005080147398123586980358864935744721734758199772502831933756148429007461790552538873889456079981047445958507854381062079355092636786432009644140814996753633542171589501817177142053289652425162491308411920134495403542148875397574392231051617633498002839982054301647151468752432399089962706959856271284185637396078786785836841406567102964759249659374991929187084696048152272436731947809448251468016859090976921509595793012343643877005434208795617095834038502788418549285794086318764070360454664004572814671737406066615363189948793436656909421912368587130220056189198391366460490486006911718222684263650694825949387166665649364673419808012269503607527892821857206224788789736302271752479527154170663007432995331781941592632829495850858333292715521192589042678006229549718217518619193486677511845897469864454474358739094498574041377335618612139877141205525867033665965944033287331369067370483794336641676287721871351981762239427074624309797777227470257345718967779926579276520330571457734331019638014009096642301438247902103073445659762756460275362173559316464467808680303300086715006574119357873852384150449579291427851471082914635863630665515493765123696967762991412970383172918880495534265792665485329276106939225314361243354750890074424776891939107390157993448342083790176777278185562973418322153219890376672298074189749046736300622058617397658472905363579396020497795264958180870657132503000596982987106176109456696250935248825719340832932337963585525525138832754697383073477356801004174908387213395085502941008253655397212688693789734982287451927105830587011826554489322847685916839526099930044777881837910100761320651174477262100619898028282026977788238640223245864078365552555283968001366228840030009853336014673080174442175649880219402885179930441996609481517511317217290259905708051944303402251364320701809558065683394046563897501758356415443775122596940101422783721840533312175788626304290055010759281008192128976102293731960513008000688879152739691766599354393345088057264561817361418620538336246808598862108409637543589548862248568415867589894959349909723844586333798839729388339237332898879173391146245974464331167985394209021045239940126848093249142241131563126005145519207537194276104809029939863095829930830118643972613594067439831143308363520852164648417474925620053234398065900069428578107288781697709296908954594128158130209901254741975936556678946828817667338205322412273772969083842374571414065708878997239039696307023801984077040938630847772546317219624409238881199695456805095279509028347738400258957575850143061765768549487187603706787326944607229319906556848674669828492368465447974774392472848801023371269729091273245465945949392470709509902113488969192939896469748847606)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [421299991484900353821765172670986940789809236855645112491307538952,26612432974071876165585884099516943,101211871760,3535711512562530955135843834385,2416692303573204730794384955923,20771693319789193640304440762833430,261155133526665655663467051,95841589855,113021459046,102284040807,696981373615926288814909220071280999537261,309522350427347328489658990,3783299521305122741461758974575,2047375331797450693488095628601432407677609,2416724951801295813707712207532,111949290157,721428272099555915209449799307210360702824639774694149,275167477691614204853775309866681637646,44196019431904244194636984716877161614438982074501943186267077,3356914911385777378383346080675806619808127728571903012492194764921855]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3052948265920523549514344647167855664493242268120596411389213713040487483591601748245479540646804451448128951897354199569239800581450470885460001317373170928262444756391943613101028581013288018027536435909241011611495727691292153881478191539247224139982157148297485664133729735624726561886393693093845638737385934307716191625263973018827419170674252855376447788187546947729483578566141425997108983378318575324140412737822138900893004088016404361667759391742134223151364149623055261414905855134155460768861829487165824760247430566392213848381249587091085053157909820613759309192593799079383557563183058790353742599468631291336567604909325484479354456536380698957725706987422383952194309924743586035228315895155479955002687693795732241371480020290806123189248258192478329603078381149256872058559288576041285634888139291036893987680411586896233835736595526280252942875587705722195829675986816069663314963197476177765277425291567242968821746405028670453429523548676607133071936957011966440999892166592978618941248978449795804632885068706257041991403462040901875221620154229664166959650620456621876808720213513843674193319076323190138039548010799765657198454964925163330027257013207034993835103079601078461477789790440069217780638722749418050862024922593307816202608685655838619584608283271742611743442837062778443526566293353618644600641780020292444244984766075944645544309826062182784765895077164902969546089966467723573006142338146871338172564860258972796307422948256575216585162475510291167291735917387718896761662276806751534403064422741330621501089917699183383691617849804510112157719784324932004408648323742827420405579785381902927915319062930037962595474139695759814222700252508064204069700067516702031561212460544043935087197648309504450190528092178144337495752099055665064366903868951448806463428333993353889298027269149039289725956482119640290083532187341989990689895409139083807596927957480591235577418392798954012974807310586796959706625986809047756469424571414621194457735174496425997824509802579231499015021268081748892295031728413336298861773006656643364841290455315418895566837071185934034457203927297735543480762191434407415905653628552132954311326208226719873375331648092835983430693997062551318236586249712672026025406152368955748943654856693738095774007276570913698382455216968109403280491980618446728434055794334055736573187609496263482801903342799897651597519527847582996529924447641445352064018087346935924311467829556428035957911448421173254877916748803386462851659679665628465469037298120860392569508571634253693817284609398350871674613617760036453333041238967241772551037519963742499508396537320956115291440126478255093523635834538095336197613587404752539651524288457870575016611139228221856635549641716740131955295889832845230138951708357974228116657169869961064769441409815912237262818)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2900663432448318493,233964330687431858985564340726730333257,77831965416823677493483793099983257285326403116170,2466273990020326953752115190924,268413411711560619584593041,1916613864160979947011366254238125171448982,302259202013680962824379543,1911588588438081488895001271449,9500972305029107014597327841654013127870225562,2139403405146746744934171712668,301051014243997462827768989,3621230590160051359,36750112053307322604705,295011697808224134318660770,2179001774795568617424694123683,308312834257920928134241445,30506001942105612290022095569296550,3763488853161065929439659826345,301051014243997454774672554,110876400811,82955902124,113022508205,91545836718,3909566521305734320,4149686241715012907255869086898,3441099793833663667,3909566521306520756,94768897205,3333000191993846968,4558164037853519033,115169991868,91546623165,111948766399,101211348160,309521021829358088429116609,2900667845796961474,111946931395,279293744178296237845060811,111947717838,116243078351,3441099793833467089,543216461880530,268413411711560621195205844,413470488450011326327758040,538817878432985,309522645665377284733541594,538809288498395,4053725690921360604,525612734586078,2139419128709628192471013137634,2828601454055202019,278081423725371495029710054,393664624467175,3367337155829644656380692012264,372358007887384040822152426,411048357058066173695499500,2047372673909416101696358834950747172674799,3477168178373074160,3477168178370845937,4630195248981482738,115170385141,3981650504697388278,3723869932510838033847187840248,116241898745,4053699299419364602,305885389230775280165592316,309521760131528172884663550,30505942512520507894589773817060610,547622561389827,305894982708713084797328647,30505942512520507606339600282033416,4053730104537193737,2525703575124884535462131932427,36601799413621196594445,261159709220025824889740558,295009779743183624014011663,102285090064,3377255188124370147898277371153,696981374102595169701268721568162486295828,309521021829358072054553879,116241767704,37340551996459176795418,3477198941342080283,4269795122701573405,308309292032646041167404319,393664624663840,20771713123204816301605542233120034,85075865770822368599975559560033869092,696978714916476474264982386933970236349736,4110115690790947402684741459242,268405146561409287078223147,327668424645933,111409929518,309522350427347328490183983,305885979526554850129714480,58492928645972421558100986090490567986,3763492480381246631094869957939,3763488851832684163550658043188,30505982130228542017157719531494711,2535602259293131199588933606712,301054408372735064688074042,309522350427347330101255483,3525793482629349026009961340220,116242685245,113020542270,20528274693979708235415436524559680,3763492480381246611295070231873,301058836167914263832042818,301051014117890070554484035,229719520333741153487625540,308313424553731295431007558,2505891698054791874441326796103,115168157000,3763492480381408740888366947657,2466273990020489103136084237643,308313423688925805147921742,3733733552221550857218802982223,696978715159736631650144885105955707690320,295010370147111160102133073,114094939475,4323598591941188948,1125508632103991030462686182256869025419969172814437721,37783417958417406106971,4159633288820155353187686030684,301054408534926234663263583,2505862676308218940559023152481,2466248598445738116050577988963,4630248034129550692,4125695326173928806,3367302095947641991225313729895,15659842680596105442085650321677681,4053730104534048114,3723878398533872664338930376051,4017683700299799924,2139420337929748923379275767159,3260977809439726968,658865094681134689895133317838673648688507,455778612383807453159628156,2139420337929586730020476231037,309521760131561166825889151,2505891698054629703074910248324,115708173701,170161387157154585189711884206973066630,2476164204180790063686679862663,2060181287704392399250813885834,3763492480381354750471275683211,2535573240645719407059767664012,305894982168248144163708301,229723652836803212342009230,2228553230421985696149980945811,696981374102783336584288512231770889919893,76513320342,538817876073879,25070296340731645169339422460747166,4630261234711535007,3405119383649787296,15659604969511309263837104999996835,696978712888096815043700384670390925532580,4486062470865821093,551988664081831,3387186512698874105117072891306,305886717450398385488666028,170161874024146978508079233787874287029,3405132584231771574,34399838300349620723728113476443578,2436538037502888989450579156411,272040189260608449105829308,4630248025539616189,301054408372735060392058302,3367340786149004507199608331711,2047364698541441415170712255066095569477056,205376111140952779020607747143664016838,2466237714718043650172706364872,35274390528624593083849,2535609512109908829257280134604,85080409565408419409273415886410096077,3723878398533872664343494794702,137391190420599654524171460926016194129685206801875,3723869935315049426208776003029,111411502550,3773395996563116707419159272919,276875892503038181134441944,19960169131705718057456368527973852,298640689741153570307317213,272040188053505202720513506,464033369693667,3405119387944754660,4129922732009881355036944899557,32470161110855148248550,3367343204000643734258934488552,3367308140872104142332653870570,2466237714718043645774659853803,33945288105427861020141,3525793482629348993020049104366,305894982708768070848749039,253902021312825652406754801,464033369759218,227301668694507496554765811,301058098532389076026007029,305890112173789270858407414,253902021276796855387790839,1851340786573205404646491160347910930570745,2228553227175755047148752346619,308309292032635029942902268,2535607094700991517133265968639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2282471900130601191321180934564672896338887449420513887888091795861066183399305409611179610542998726633322278472743105616480770039286973161103962204515634124363696614222837006594021862964286290561301848759745627544323112094399096894338310596198911212078708509663966217784091949588655541763351610585092654515873890316166030180313063913321961911139473071150168360146096031739294186044575863736858067819834307062355063470508189232941634105546688614839822227558285104742006271893450132379681655403395537434412679901360927828123234756348643406893707712313354958345782257278317625346940383971226179422966935918329168780309212679779263012679238749697316761698542029424206721746974614695845116179124299719747414485760598002889625758605115791192722633615235880277818516921788533049851985630572175324978257402725611498784133843825808634532053527755549787966521048543044184029668986915985884194282882922524773598288313093520978069842075519750097628953904940446547525512129767343199103851640715021800366315704189204109548091209170126184708975428808256739359675463767725027070733499041521079830779498692178957498482974985145128112992666539949733787897542926355518784444230673508057828110688623137066710002239201898526367629825975465032718552367286645539560683874156898479451641965393632816787027127557404894721135944050019465776552798407547483292253960746254574124590843647130285598831015781129746998435805875902850869534711285706150510562740452907622905129528794468977498380075156056996167833930931286252280163783185790469559743916554458730381661635111460080411379777585900638187432507874858412604615041529223769142992340634843494801278815797444045409129300398266507748677846583935943236283328933138571978542010187752071302028430690896291407667684404585114130101666237952039584655704144801817530362217407255050468037005256524629451831325438501094612392524178083920426083347311216854010000975120926029205923867692290243009945285009066312714637580074655846077545302826174348272676725271315278856245283319351912663064485151014213722827043544860148723440607511420664046347398550511251453476547610192264768887911115540922048483605734740681835378216941319379592080778875415798172771769880288206752699679480109917136148856828111277066225130403380389805605667424225709456027429655257353269537376094284955385894948372220144644050998288318911044235082264258172768266803730190920214092041645855960824545773243431265472725620199205227741989056362612299303488950284674874344340754144417174322975074710838044514520575310171409954200157312193924113596600225406163041185331697599642246372283714290829369621973778797702260023589389061886072397010519130019351905339818148501860135320065347734219036524247284020102133084087918739755614784440636440657734186934858206759789110082688981487848456313168958389624756649143958661927624529130415298025395805856094218963046206384335667402900508646586146698371373102061648352794555458225491870833520474388131427650190995669823673860716893622017378883615183906671156328967369878591817368005533483802404316458318770651141510919548566102629143728088088746291391982749263881436024249834820619274217972995258814099908852437777454324279214754530934285631230920028478882379895417470302016170882069916418721685897530838547100657480808088916958585358271831315298596108500812846780491163108373861904515409056572269496054669223534994180884858847443724696718309680101300761146936230967492724395363897842282285185567874507401123157785352473716190744924526081503105485153462452434338496419657116821520912477618591500805762141621726611973569477588740482812064275143984556968885857459090228863599458949979459052872387421635092235422490696153245944686603284)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2505885651211994240328923127298,261159413819881673613483524,2047288275071379202564536148503400390860297,2828601454055202314,276872497293144161027923472,213350911158652800849216742856032132633,631625224633317973171051116414000811089435,4630248007016652316,3377240671420984715371491237406,4485992089236020767,301058098586432271553437217,165506411458017094789034281427580100132,29517763210385475903013,301050276302176912354680359,4120019211105230444888230469160,4630230441943572009,15745023091536398202709564798879574753651924529,2525669720921750189614031707698,3981527350535790132,1203342803647942690460396748613150670855742,268414002115584923433705023,696962762638974782829834699979537490386498,4630261228268691011,102823140932,168167706273830821572112055185643937354,508976661703661302822215244,253897593932113977211166285,85080734143377154207030551772196118096,305894244658814945802493525,3733767402735228284338795322967,4238846938763663436497638006360,5174273838200919420804549104320636114019163737,276875892503018377040207451,2069121502376488532259658396730630276259420,189425375231147869802389764286326644322,2900654636356607588,105505988197,3723878398533908695342758239846,308313424697861878548536935,309522645521213707139391081,2535607095586705494855033200235,4594091676042862188,309521317409670403855228525,2069142770024421090913625362110526580727406,275160580959274943605189786606227824240,277154422952952317414545497196648341105,78562805465716443806727869477873541275274242334329,27586206572935639493346091229552255,85080734133502650473727616095751118466,27666474501114692461457323891498634,3169357424292756897252252851851,3369037809536081548,680645160006108070821134200514281959726735,9817686608908242480069699531579028,295011108088938316237151894,309518217924320462598315672,170161711527160271948743985524848074395,3909592909584801436,4125765703511383709,85080409446555291025315261403993480863,24989127030200700483504968248893089,32470161148255189769891,3783433712218764044866279120548,37783490024808610930342,2535607091159018465829089353386,4486128434318417580,3763492480381300687475947511470,57368042929064093573916056778149353651033338388145,30830500685096632955806388292820658,295011108088938300935806648,4594096082679307961,151276125046607164623953087647121260655846116400839,33798488866542830001869,16771385549389606205713556529441638531110543056,500530266653338143456894674,137392037848919196018428872005521506458925913644757,696981374021683408729886701797839614025438,5068846839168498883197045614524391643960786214813470535448036954906392,10884026937243248534613395312752691284942167834,19960208737324494452344765805174557,2387020436816935488611519831839,48213658949332362991185637406048792887774232632056551374954284,5885456414713423216696800889670157359363832566071601766204,257530865419563517665386313,291385068013400438760283978,137386863580520859698360655193359660743264448585547,10304702164991478401066422056656718,1039985999959138825356941495696395294744405,8519565311665265277163746358476585040310443867,2535609509748473419240485953373,3367337155829698741366789119838,2535609509748473419229479870304,37635573774458804379490,162184477164676966329528653120705011556,20203587728492718965585551045697382,281708053610262798514528104,251480184870609704674926444,37635663831053085712237,20771713134087215055784415351218032,4594166460012502897,302259497341747723753037682,6253339161641208275998520509468317728043486486177906040777,2900667843649478602,37340551996411657494478,6253339161641119056718735055787098534898868975873049960406,3451292827882871582785138825099172016875555653768226069149474446155757,6253339165295497042734829768472397635105922224947054026751]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3115855591288648927330653199986577954573824609284393688137702402005783495213132098333252561473545066610955514168851206300635438229718351822917021777919271919124324106534981389811828272036761865396670369543978794639459900854114754671208849900179667752092589651755517635943364488422190866737126766473874989598462378446360579083123351449347931618189140161246048090606731179606827181737946462665577053825644707398794235859431636365332024277450989359438845845277445302894971825734739042862133517947142201780737553563917874157307650301223697118983557883100920981819962483783473273720809392514345550293170525804156059186545358903751837059789087059647628158925266662449555368376490542144439459740966995786009658748621673382891884269507047506539153434810684655607244500413860577468648995930313118077415998767759231257316963881491738246927808351499472469803782088484296631500877273888565333254569826259702775192905875230352663963091919005000765802215642852262998799151563995784910589927001137889033612560562554013333635347965250245160006422541085918877406551364026495010827264653928448195519178222043777939254920118486374716198500810419893433686218226521719571261854668923653158754405013949398856173928915278134287890380490579271828957965965857566726739585582171950089192559927696260167322357680790858974534736648645879514704867784437806957446125425928127811362784885094538820107908237606185295913834735103166207712679769979803876777078771121187053117549888560098475407365651810312027890006236968136536696599934271912354754796038075918194318766449231466617595435982014599165707951790780603350571686269781412796584175416767802340924001781829231135680454819187609867556755484397536487215350759309090013315116636937532644596699389965498753651413949178532961438881319030208335546348857880015633586016731924290441714223449256814131818875692407024493295055133632594811639883907565133644925468852163615145298534518402871965637013086320880795756547676569951124463217916193246901835930827236262636068348016783675949186569500356976509070803575377336079124965309920848392069608923700316687230382333418863033267278282904147648066736940095743874247799471933042725133110651958646142939406007178891061979717633504546180126679169331707263729957420033424955232426775865134168023463029985729683027698507869577447240127533225252381625678890935877635501872012908117979246568310849646415917485707237234329404392182477967983359733805160461328417305834253852472017069506204835136776956227741513016393308165951794627051754151704114345355128590442481154497410309450631007872899346194407028154659312962726320739053265971037421729333672749613806456380568803785210731935259562562887098336416104502551360213300276284737108486003438543805292364319732517879198923252670115384334645139480393279886584945500665236464843172306481366849849557925728084803599014840915024433800730859227195780281261489482638397725896763848411453157250450917851834521972816707278246904955245791500693993644385116350415102260986213594533717636085255076865605118195468705134020493567174823189580099210793847207498192873204534996177056138624991679878809822368681781905931614354823211126700)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [301058541002001273374515214,35274444571820121530395,37340191303813672116255,58490900147502390790198005455852806178,3367345621852282965716307157061,3723869934872273547238477406279,51227354412163313617513019373365949040294387618098181893922897,3477198972749946962,15165884363526664913933218418854405305583411305,3367308141019678125708655861866,114096775283,5174360963117194696409208404110017364249682037,2436534410725430145578361462904,416360263961302281967763655680169757893005662466794206843705368780,3410823282370031923874603601819970577199017934506023697335548335497436,3729330174547206371,302259497341747693687251226,3410823282371012813808573721553684390211936791874916042289591129350486,472846642586034,1393962083591618358769424305634647139459509,225993748123297664182642430146966593978,4269801720039973308,1916598574063458242582298936233043015180736,4558164054496518593,20771653705711036570010122649641413,13738620298054461264367507319892240742864265672,4486062439458415049,1897366487975913980686146131559274153652789622828190232175724381168651687776887265,15165900697084577683212991300057834766845223398,302259497341730127272026599,3477132993998299624,376352231485606810428297721531518789274231999385292156819261876575514778804715,11348686083746599222800694058096899557478543087920496936189552004597742260738925560010007210500607]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37531158506945090555477628475004625065809203036769703636611722478124464666317873594967619525592579935550989595536368721878795803451894413593790382032893506685351358342972848223762236811452904205723380490280974935203185846671683204917510841880600837891645033193843587966944549851368737613424136703942381644743137926230760826391253706470862845126036638375912998475360238536814849603295537381540990348190148318435513468845713632056296032585209603770511363157111477144563299110159961692230359439331628857123982348541691769928019794268844453851083751451931611633109556642374152484057454916407369278179158125412694168243477120786828909823538117742951082989011145546083106870230438944655653457079500364271770026089602636020382692171593878039343437833034372686105407243328705751542274065353571046671811474825651014071898237388565515919008169275464361600553506570784344592021161945027285483319710338938108948416329792834785047601824107004988278772643189130559477959246011635921725995543894507921650510204899022595854897414814795168548634680616924735076898554327245216688026498864168883115342245373237113459370850999509086359145439629345116214468442699072055240158676789242108453627734142433592802702543806146367367324884802918924102247270056319050434227964831965687989415077413316496179530885425292079813092407727280971378674571066286415654085382938900819692046445680644955903657762426477411843212596225154668152431937364191730845311518335308052542927661287842346686991991400491777871672676600476172169816156250577088744495083055185161030850853739564315872583363211395273070634537588876474953142902781053219224323605279500459991652812670654997382405886107498444337305205990698947036790186253815357556790086211397133102858446985378132525621757438028042202657410002597283477482115207437732029869058288885178787171917446224350158443645144654803948778389346998873342566476972022939977178655991635138889773583732596657132648370616794969758587763714200425021075404071466120418190920696918508982742993465655085274573557685280843430824799044954529822521371166039316028620687215414991051453280240021506429192221932995444227102389597777005616254160255658005395126209166551164888649818561431957824721507239681267067367146392337696606917734912212141278706375175094159210316813310707966161352893568591112756767791187875337910110900762745445237797264780604553367856251483013448065087105683281839331440266396958375609709258014023076717442943994164654818481411311838263430694801866433510146293718924469941569624343687948337855399770082787803562701896777290631891528165101808085396460790675108025674138914705489576409533825820404634794957366506798186988776349925735666751082236694300274383537847831228550325477542512216096403093198832811668210205036680752891991306343620289307513125384783847940587291152440884407992899364188614237433082205964707511768932867021125064063852983894734477944057374198493072833659110622546874120847290286612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2476109802223759482598521217671,302259497341730101501993609,1020757329883428998073206974900524770460405942543065742,500954137036049498684588010755248139674261,11419337388782780924555013006094598384135021213,22717170354137377332263135310553758,186110175648617515027247293419416593058,3477198941342081700,4053664119340868261,1393964741804221002479084519859043618005672,696978715322035523773821349377396588552876,115706864301,3050424506805154581182138688174,3152895787706753712,112546777481662147083346864021991273999884108833460,691534195341860557127450378257168260014814,302259497341747719458071263,50825227534324405149513154489475767493977630897440922932749128,512428528083787,163513948826715592325604758328233829200,2535609513438380744113234322260,35274372424054317785941,35274372443847674569558,4053593748449207127,1377623212498373719080254356883194757391198,33588581533914097254983533853287264,28558900526089675608296530587427681,5397422866262004092265109251983708565042504546,85080409446566175637804836508893455203,4594223630059447141,4269832506096919398,28272963881132700189385196380802108840432458867816012995291318121537086311,27747218134252147843945,265991427100954327112655723,308311653612226236653708140,19797890041791246993900453969011567,3723995678507222218809292890997,2079954478262363281442927649654,3723877190198438995841274094455,261155133526670056931206008,3733781919438559667073520116601,2535609513438380717723344642938,3477168185889268618,296222099457449857416766351,19878871016161662098754588254839708,89527011781667732470550859381836084567602699478010,766340952090849232112355316465144941888240816567657471]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4302107411289194345597772266071688469391175077454728252277646194875434845089706336790072749419561251796089694072668139024373497701452882014342480926368987785124162739096270342244282939203755810635555862068311391160379202823245298159462785096819767970642937606431491210780428690920316433575969371585889281633090962202041461670753128009611527521108542489293402957068055582984677686381908177679976519275281470189371237093680995428757220539503624980000529727664959742616800709775831885874226418250676765254739959355190043746994660260707700361499640797544294473047120439496427981183221318427123290998041105366830258786986630092872082531600197138769741672482094934322478979841814815080227775836756535745984892280982135841018626448498502472557715270460272703666625417099070875263689075117505091213059541630428456272577782767253280132223031652900570277089485665397629082324645759335254484859063351640840186242998227530769734289351946412878975800671795363501311657334721085540682189571516700517945465287245327284478948802391410250226996725687589964440574255008325686660288349025779507933574402489452743677947890382811746905256266794760859789196073670534388140290965061105705213028263985613666075581140296306341692556318927416218661284299362350223897587949478636941563564452511557235266931852585040607588188514480431688235584309435609130555182779048713352978717617076898690969885401382544945185995746148955703762428986597218359987266139005623621153124878864838275255552891972650427856315018431061319297323868676599144080701480968741092077511030618929754174064557016551545972183360994190394003165572373639889772753000448488477761678067637474109195458833755843437987221915331773417105717295724724422357254966190888863892623864459600470343347420435652432351705977534455596681099523148252092074969615716799745426534961082336963950001353133170896205029928043324206617249841059127516428154323781312948406455857034211743269131077440660194696338898773608192788527346288153792696189189705389096093709936490952960538362924223428728315709841905080702618413442463809975165694263508443010906547519982667117557083528152285764498234149197029406604076765427667268824180744731600643542505029547424280967424644128634470964531365142411789367461364660343576670626489775990245255920517828491792756416288192937496828101602777557085527538779675803948763881711176737572752895371948710113986355922774466636382256879548916864801604425597837157156745756351487843575656595615943107524104419957302298684241374766023178539537441854200817834657404691578566718839179903076452654519511101426142584932814834238371608173579483838700086173167258925647302006091899222325230047011647484177574035629728191502960308396560981734595516897839596145345973088635768231672357639237505564987077167488015904877573055288269647443112798142626572747079313807372381512593460154061632516351505165484052697404794792179373081155639717967753839026526582241748459316)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [460609592719251970575705096,696981374102783347463882910898697907348491,2179007819424666690570567656462,1334056433762129052774040854433851935499290,5397411969249352907061276239535308956682986535,4110191854149645906175587263528,3050424501049698372588841575470,811318243473650799548487119374744941143214,85080409446555289696609179166680163503,2864621454982063280,696981374102832885625458337764288428254415,696981374021653717518251031100181190550739,2535609509748563508813944890580,126951659389628234818737558537022481621,4594166460012504278,85080734133502651802055275002784916696,5709649635920062280552764076766525960737662174,89527011781600598343106553452136180786594199479738,85080409327713050205361769213288129981,2535609513438380735317409572289,2525703575124848464879370053064,4341964877123036617,6253339165294962369305174771290460084732348283000894137855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 115268444935251505551645442300628036690426635919820272970099081579338458304249952658784321489328776258051158377117764940690750537395635830464392725199694888265621840760994646992205819054026319738853061617883021976257002354146014506968912527660193629698397389303262687716035234956778882698733297460837489988299732050522664731125001810774447003859551506309779401869740420604688988806647944044481502700875390866944448156205042750190432292721599379593089761589574426418862371513090167113107997543354112535335313171740905107388032631729766743329062500167678453068588052109927622710698212561522178548479025488290687600951719766895485817491072687627793234699576485645752232209380935710947703601396463726096508997864681541070164266499489820248408206869722457605149389395762453710843995255658127957307040388209794043597974711620755285242880094513516563604241448673502156465848955965842884533663368041399998447525781597293527953328556498018569695626217445823632047188830296462272959554236770497649202016802774760194108868823689183243999832824072238473994949338239744009188747765945838974042399060382975404981971212328942232885184146755684323056141885384397908470279401776546426020597534162482530025686876837439153446694900966176394079642990744816880601051568429698993572209339475839784796223113238232205947152261359065639696364277846067734741153311467224428738927366183779645069119661344204923317583869717744294372898856561010035800285677920026460824447388050070187378459174611000596325555628014485646968760816725432130766084437930077146549389438272502277727019476266212230117359302636776161408134878784057370505294774593578762692158410309133859350541261581214712490668004614625472597222366267889063112185824493720749780368505106418812053191307261295452566731431177817082837655334595755483950107206645189402877046051544850442663944301091673781134627166505585914205629375581092709750191261540943137242750759156152384602061305310517905571948633056272003066474547206102795715180089676882222914283380691195429719647571953783179128957726114309477158841214906779046545890185606207870240356407377753545829966599072186301021104553702932107861631871939664797394195469931588925785172979632557324272727944798250157477876187061080807530282625217376538303716861782572959319083356233562547073994590095122395762942043695830249750750354682730823594845084960284567582726954997534471983820006992266472738185066393772650181075481258950273847244442089688055544698685130126619440237243682617285292953401814502125172119771972990283507465259572437942456301753185113086665089547094135099114589790765487367084422862416677319118719015357326395319722410659031696000975611534909050591559873168618904764392412100633043375091558992955084721382827425166449262479986968066474829725120981412948126082161172226253181772774467237881862173961345635446416868716)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11374757678449827597987995925163674898116814340,265995560126508718927521361,308313424697795897379825348,295012731618618159744034501,51227354376243619825158435902015853730694439068437794456479637,3377255186353266526451082471319,2535609513881156660471224084379,305891440393341992135468963,51227354376243624151677230318210548454223060877550227810559910,763347065094725288148150425157478674222960259441371089,15543241093597336230559089919147158524415406951837260425582824446473894792617831835647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3004721220508101307830812896509911898859259119558937887393969845904144493787304128001069343771020547839043026779681695811345677424291464825514406740097419853563869775941668041162442946267242182229889898865336355761149374574354619245777186099995224742680780678332312201514362183121708140696145676251443066669250479433140227456135522015188027239420752844375101066396194308776600821990684318506402218872374591916838743278806253018444761656125803134996144539398819705030932819268544387243696381520065949113654613645266994804143586901972458893823277837012430870790725108434333885243444345482549196125584096641701950625500069431234105747595327825556547592915082693830579978186328785968534262418440832684359926440899591222921670295455806568891563394099309915046485429600811501939890227668561419272241177696224504920482400908028623209199786020017841198829819594085705898940462083114186759701659656788188330457390686238327390540846297038956825536370916023491329115925914593013018604941480671487175033595122625989944620551886129018103999770070884016369034407403277929200473568495785366305728724946044090120853142806132602166847932433953053018505778592202428857569149364769625015610784950565321152398664921825745337955528343084189442777342285982096659783200592741319085337053116579956502179037119885328759971018693548188746724671002878223591051824042850791491649888298557184336184295300989248225591166205637433376906007505875776796850927715354586070467487158864412396483447556663062817809050665446093453963068664553562400214662312615189059296493198084501518150702443410314034258595487329409637012484610818646061002120481480453928060093581264276697784808962107140298103274658263593734025798263001154886954854760860692894776641313358995931455421022634675592479438701875941919684277145933504739880097805025133067567413872887963266566781723736212194383233882631536865662022899540652848711852200299122897328717723589612592132415158266141067610502771693985130995823204139710890316385566124274766618588357457210334565157949343661753844284582754021712556409045886791407861309587457034784079196944392362127189251825822502562387694471433139739105914686646303165912754148461723884120222686646772858642435897835296371632838137809099170760566669403342742932183639093534080667042810033571380994505161241868877238600778060118722735719726950099722741904585631477640327197771784493993913716323761890733889023564276334043435061032357690012163343561491363305063094761229792102287035141571610766861243718367356771108625079460537368332737928870709208883855131061727849592699205943324169547805984189786928264918511887679718287851723120195665865532846745572868494323297411311290986067059125600882597135162736983471540896635177956527204400728422343331928044492538149711643293096407169348107393589759125351600996728634947642343772836898148265763347765408)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3603145814046976017,3723878398533872664346716022802,309520579431803472500271124,37635916048028336597015,6253339157256301248188285632570289806648089331158976178200,3260969004756772889,37635663806857926158363,37635807867068273141788,1393966071762452872272037522319671197083685,20771713134083672740419935598290983,1393966071762383533127007692584784856623147,2228553225847157128276899801132,2228553225847193157073919125552,1225160092468410973509402073984406895634484,3763492480381300654496773187647,3405119383647627328,16772022499487229543104469770582475816322148419,4594166460012505156,83086567334034467470276515978724124752,1529994602086104729265390968916284338382939,85080409327709419738482046385229801605,49017127980445708872144508698865806392955716855093752601618568,1128513115656149547521669260328633063972963357056575749,275160580959274943604685319674408872211,5068891273817662316398268707093436846171802016532982515839997735184672,1897368294466232289690327232830190942505073676727986597671278414746108070120007985,3451292826074526781696164640763912761231839259991691363518866128251263,4053593748449208709,308313129117545159704914310,20771713103860527412232169717475722,20771713129248412454085742837115276,231612340889211071657205413629848137667104147125149558790451700399202250402204,2525686645587860659281306331551,2525686645587860679074663115168,1897368294466164888171726335633579222465012994215874038996193784489782739066038704,28162158452605454442731693978131864417227051617546424481506061795885197784,2582563900705594992418063355069218904154954089017759818031507406792698267822590251816355506758456252433635248742930459135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 245173568991894627126977227039553468968250848944218141809852869569605136768100730930472254563416258189571329625729780865073523540126961207450504250977081360798950985940205398442795371749593123911983220155729262640198690581480662491721733584849589643452273410108920237648720882741176673164815996351467027788503340036531618469825734351383248466348595521637667613969937839325406186862655888199842095007596597399029396131113282316096170475063820497841812779142348964676879646382772162989584286935452992644178820956933431442399046597631868755851869745107902060408968396186019493372786110289305621046395002243106720841934897706322982885858070442782526251007197494622702818652770110360748717693362906433526060507625286029199481796206858402262060899362604664014640967955810003623128065977562401933969412173562827944257965992486384436073600694597848427494818355139967565141850223504604410819890682391984185248854359079271752778331836649918727328261336658376927720993999481703496444194655761492042196758110846564002898892320917266806481569421195414165048859179185389251104131132788746662064196253848105727944656114846426252496059850963299966572491234306882570338327911634845212560420826161235768009152780668131166653965939476761500900555052137196838234379634901540600473096505052753394008750637705554262120193950628744419390607883100714944642210556917228274041492533690136724884091675910532458514766990142969184110189210159902310396103787575691980171664360333755662465106917089078553932303308273175122578329531840038799240280720667428434945337477284902472916582947636682567565980558329711560768297417896028575583971556549256480236231167957381849124426549757132172404117586109374959051785177461528081133766109220149554905189293747519061055527413611716852124618395071759588194088647956758173054971872240023235843602085451364916975945242084588355986724392288912973994900966433793132395135677885033634613742613424681676411125207217926425396674370947516528303504666350943838869573485590651609182019378784379265547127091489325853907072755245414752143798713769279545222953226327548670991664715990684310447467770305446023619884988236747651137594260155626419483826057851008878970008755288564289487432232482763820176894337757415787871556964733300835213581702348777062069690984235106682323950075618311239790335829497394639034064778419728184534768716409383284123124130763872929556780998553672052781919282430809672315479730881862202887479242302651660295958242480266331247464346913817838702182200913068341159171221057392295338435807521711055429442905326713715017370031170670206616245107448029826793855626836268636072333911027468681110364937030184336688018014256386720486292242653846584931520395506490387388832331463566480380148886233956125953623131050181315727395462164938113531158870958684239422267120553898174390986081891574802418968392391234730916492115358365929068912095881208015390735750403699167524628249863789104)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393966071437825365387176421834016080833073,308311358410295443220343346,170161873994446093104884662605880502841,35569538438201992587844,37635880019229707381318,3333000207026235977,295011697790203145453447756,4594197233455868502,20771713134087657903736380098128472,696981371668616879535610481117577068817008,11419370059213399892184681947863272733923814015,295011108016880720856885892,2476175089826243235139169102470,295010370147117771401079437,2535609512847940792173610347152,250569863037253999955964889059222497937,3773381483992360453135567301338,1361274370817997264504687130654354963311370,309520136169443359844510476,308311358410288846150576915,3405132584229153565,1125515574459775812213600940895481980455807484165892942,3333061792829811535,421300393807925632531269596832589151653239296531611451819651640144,37635699906023689300818,3387244546008696476932430703443,28883300214535773545686455465159508,2254115479218380338013271559651699272362837,3367337157157936372267916503894,696981371668606973595673671415043409423192,3525801946881099906468215401305,3763488852275532122107911187290,51428270671633305778367914238041801438646521687315155826125666,4594166460012505955,673538885071468238494947984493957736394528264030890858,340164111333489532340845792142789624062596742518732843539679120992471158991727,217135016518841074703301620571057785233747889069369367191230490865381549910916,28162333710361148906826156653275343989796727863039254517572559358115851209,1225160092468569444342278578163607980780491,295012141214655439283825612,2416739460829880724130621467598,295012731618552189046369240,16949894967450083475840103564243658275897093083,26713858069393739000798,696981374021653712680776631060791145671654,230706500322927823738328251220370504668203097137875939840328869240836568001528,9318590650446658633077323350434834910519691195698066893823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 855559130487434609273949719090702378603681394423402418031786707180413333857615327208799775596757882687384960181087954522444654276186795752709934048319935257429025640071169623223679147286373775318009183387065798511216808619690764113547716638508676177239312302120281436600139844556640410525333275968072472735001099118252868080525267335292213278326994197600390859161110549673818293433502687049761844353389095774305827577283275391534476963593786463732608536585776779018918873791933199858688006057940370413219621614089141801845688613155036397019616737694599344991110802213062164048748336655029032533289981235488551220472720416019563199150600855468001252684733382704825505857826047935925011302491348352977801803525274309348239343235770190702853703169092248480942712785746325270525639454679870495780196017921925451640175451869462427960286219754508599484699798091853524538924226780952942472027899533030401418934674589709164061204422605921257149234073431999180656409367149455730400508000366794267518694208150338774285715506534087329209726501303225573702676371179428209597629434852413017035936661168911177687868371218721141924357685870365373918333799065921921297428830680995405571102900983883351274922338417577940034961033329824647610888292669887389686747166496404932636326083535309271274303862170199366420264108441797007649971540984209153830148308858636377317133071620826249357884612075189355087161960585957304328510263214640705694422966242007607444921870174075176481720244403935051997071770783540216982730632675832966016359724755334803865404821738985862518282781252453735831501273423301005804351370223762234318552051224726172953194654617065754877523791029888183366850740768211550790616560497141600582866874914446577963715068707436901664356892486040412654121961397749859610369647067997180186242767346944382059221486284356346964791727294015826416646745846147331245996087526595043630885294269844617117864266427042646232363086184282724744193779872545295712456306643543231928014874183330215632915271355647066080302424760216495800531986257007915056959929185803578646650244220703910031714816024306863297711665133444349540468481009859827185234548184491621482370104794304720761242265943945651749417399762216428705915960586300042894175863967272148308900327257135607050985528836755519557060870837959630739982993414064910948853376284168494229206767272361468457397408306834827380676897575166847326440771773922098319059148929831220855901972260290220604614550554943490152031249348288495496126348750957953295615425577431730051964732920874290642165320506997843468166496245458704382405415448538192786105308478576966097487652175647607339281287308998365031597779262645148718154073908884360442458711473353620546626308410645593176603942681569032345738082435441418637920678248502910268651735090212415369583332670240185524003358478486636135366875310694261490468320907886021177026199726815206664895679148359715445009297162958822234903428222667273212954373217810209464874681432389892985456126)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [275163582785617728869485053829187283970,28883389355891336869634971273407494,18555445165272461705228487024661951207678356529,206900552393192304171705722410760188687272850335633751313851347174854176343890940862082107,130939343416618824950044408346765569084,308309292032646025866488894,21842746550680366230617,2069142770024421090913625362110528729525339,3621195402294602844,33797804233620110847072,18465763008412380742259518768224610347528072294,141579090559563139274870355720207608948,327668424518974,261151591571659518334741830,265991279761195515935075686,265991279527001735822716263,16949764251165813772858667514742539347180727658,419651474213021232288528440175782946964866837729818172062276398584,538787542871546,1808426400546502473652092638776607189245137597819113591687851282575192832172731900,272032070855428483448778239]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 33723803453617151061924798724364144849922867529718628482601564038526512709450943949939988844929807748187643181492795190520624876137206175810069861792419322337424374246964568829099087879112295496476813330058403313354742547581004512461811731040792670773514820087580014863997919122503855530769438804017472369826846360036699914763933513463325796682283815417442932261618933930643124181032857302721583450578036449434028853657062801812534468454980979834191921870655523322782087099931388467653975794772957863846675535244124279340677164317504299127620958642227544482825200105382129428890257968961412989137912683059250742000941531829955071867149790761382461852558539000535691450600338736968666319851342223518069582671945643682146032326332724255445331850198519760048622669297017609628201841847694344005073750896500859804209817374738517729430481881872056378086401423167460084048372998779630713557315710122200400133413067208005469158604511677256150410311298401108045520060453852912312154032138918776480939041807372561143101039330326636751951074062450071150486589932774916329082196238157879523900410927383228319462126801549264787514049194865739057147954169831073195371851773403138886090952829167108596071884080664900492183946308533598078586761065462050519147796730223232200232603643807875391356650455668974748851037820690156062398907906652929869485821142315842369956325364863988433851372152037263934738857988152562319709941022982272580358669860857303707444126473762529525002489481684766838140097287185073324165068441030246495972622914617970951616827002938312927211050508292481815189874108441778373394755500474770151368385502160221716672049921172930172548593876982523822963653886053154034366820730224022144463017031175737647063324313340982702588116511758667338298172083129706360382105222971238373323677305570404937564182870035255152859763383235804215105332567112776712488397616719266121061166227678873719382680504294056548633223714570603897584323877342172981677769607540696968761970268018474985151788496585220833212266111111725718795685252586553561669548662049573685937691813992311381398354264534584391436911375448255307552252437827704833047502957824552980489284629577574578586389705811948492517183026528785787213701901270661759777963359738791125794956069857139337333837218984604156749249636061656332141737147880517820250313098684874561499768744343922499482231001821502039159565782840475696747534725408460761234653985739409709907618759591890901980264668302942640231850084945099740337039196914983184254971791474536994936456202233771607113625780049521537696326939125899012697955220295808742367812280624908814674981888834636260245014890861180839482279387987690292350738697051163674842260734149622229751749892912069908193328027037853430194919786850260720653811354035024252493479643875938876342050066762505690380693254335765840993482894898089)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20690543876752105810274801710050859,36602664210315654475438,299847991454552811915325180,265987294813891301225672445,2069037098021378679838237494041271326289700,85080734133488141592878647091749596966,51226986577313816472155695506107771229233302016051072781922157,297428516934256610372693870,34831632655246777528223,3405101791461584800,18466002567198693132480786587871155486526877614,41524680625475127546084292058069802282036396215416946529147521357107015613,3723965442225992714942181814208,332092512808897,51226667803275540627497798150098204304805302899770207725268935,230706058516793588282862833437884340763845274626396761743149054782862573285330,1667606936219183256043121757089976230652130028288810000986048549884864098852253670,8511583835463725728885995010054244831652666776121583181392851628916103266211690589579445981818879]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 62097639976003143234239699940305651819824527814071107896938103552298246505599084657538264169789249585233472273668970993688817362904168096427650962819645753415229582308249195522598874812254386192103820816570061602404301100788067692400698721848461738211392148588161231408188951758929793394136862705952042120527634963844007287709070052668724033904880220355338573259112530721096259304684908700896766448208914158464253627536943829519239955316455152171778365415891855499806940903478319976206227262335342428269901595286601934323217437044073695618714552892994988218011510069144003288270841778655887337391793674834513346397782281786823955349475065914262480016228825661957717310447572566604556511264072806497227791122774024141783255961684995285267782066597699653929479821605917448923606342590975833339759671326165462749045925991812982080392548171444799519205779356870829926256317124262458091499969207880115886315211804137077284305082048330772173309275827325645843151728759765349868977984582648291480534088669585126722681918201464187099472770636563373099563604443610447926509006484501796416906399583221182750563866329580026269121062075026532653095748330017815648745482152007317327172733830687155322287601653767941405195385338174771254525783663528695875152880096883598633765037866082545398640634032792363838467746397863663265244876714302839617928150130686923160046980363365069461708180447429640913951904114948449433713658734413708440892446695614457004283822119624256631868371393939796835270582041590550309134765656891206020036363797567115953667167680658625645793094857222734452036459443648554972332197253077977938967620938635676377136776979802146340948994273504385329877583444534773687155697040043421646791245710570642995387120005938456776885804427149422602134369692012139782757329236039301981836301194912552363956714265659312679260533680638733443920850041797435773542261907043010867911848860144991420191001416382651736852240808471368230156740118042955137449066310981904383394471650575561467356080632567310298546522225623244168777341070261104833906747334959886362565410943230038588839217764844683129087780892190776395106584860807062492635462173703368063857214470709151109510716506647076452258502354157635200068690846340903443076044029840617084094636481709495415580612496519691305251846971491973017303091171315210686740048360176047804296129345793718989025285653550415725083149780398857761490471605324711159133698665148446164147753142733901377058587958171420393224370506027318246202006825022718490552756055323316735531654754897569998333890371611098557953753503682169545101223269370290347747167841495690751178737906312097475753416872871578114578260408504130501183257995286021627816148380269993506348328323101923786649534822410175403352893120196646453628829191299674742926615609097080653026241987624748320841451630499837)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [272040188702045547884982531,10385792154261403776670171677896965,19797969280835569518417393873236237,419648862546281633528567425898152835717943276286266583670428414419,295011698258590702987817428,10151980874821166886933178992676387484383743624006869823966,3723878398533872701730648797664,308309292032646041974288866,41524343785774009315160741028420338917944573506154820266499687015732621798,1889930461542349889505201771225121313335339729173216299976675327867458855165637119]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19104286281861445099924255154090211317446321898377259073525466459641307134186790696638111708878756851610179150416889831156370527210609459747129490935527335989566012272424447093134420423333891141601512522899417693327518670209959296495743731421106669292205421158929263359924368699269462352770201703814275196694323010034077355219337017761628580300326384423780892230009533910552679335015711207805426787600171422441642845540433911208878898577056498112593306601606694963613375013125986605943816665250442867004954106783537191117514632042498924568788703230866260668068671211649224537484301813054758803241434295039344701564504143699803884638529791196173857779568926543601054607528439094823561683380831130517035945782200273169195221706096651849338278345191203001510915580960171267408644777229515762254116368375112249320917637293929929438394272647524416932902018598224342365764949167275277925556004442994583086400618612562161613107244145262285581450258565808121562292754954546543820513083933830215494631138344516671611371138658391025646762460596417444508649028798527703409605525761802632635294382035445774318363685579849622760590130623165730085440830209339339585782849440814245065188234421832789813333452325977365771559497449692488695077016405548433553654830054079330730854008607384766502582716235056085334319172924395337067802848150255331938343047793254334286515155582503778716334239688021698409299396124303449325360329179639360794631135800985124349751804024464439262628949810800680550148714514796338467988080103593954841447277784883103846356870126162812879215523875338825632592580556449275594185648398589298001610008498322039877994114430405490615066028472631945187412956854774805787602111139423678838927563521721034119233850876320223689308346112906453758494444024582487072451541264462354872707767709076048131290134718698041766184090477550455480158161399700214821262395834885009802148007620932418928428907630463451156750182562648441578112450076103254689463761435470875752258798610385240055162229338140169533629735895692766993526059899905253029343711404176780075440376849247358035801493143057830272954749881048401709380007011522147344380318712835160585559037460119145249733669665287141775134604250785721865624638078734132782684633131845192960685195556690395776329660390372052118161457707463189540387647651777107887041886564239085586151882725761109260138489100533269437905706382152007769129159434853068886788287479325338951040290368137913897844132440040716692173230128608257155950193395547905425172072364021723204515772303167191544783962396487801080511439477586960703598243128574481636180743550422920794962419144405318593149629319987330359448554138310285275508257795524111069163282074642805410588365998601153063432267048480964550534675626944023552978924194731084086322122804037125939197)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4594096082678395392,2416724952245188607386301280780,33208084960996975358567,35569466310229545759367,3437763481979654147180952638283584258506789076786666860915134315246344,4594096082679313161,236971303337042981392003850,30506893262560675186602127021323019,30506893262560675186564740404753165,1181545458683631829659652038791913268491022,35434115855,464029343232784,464016995136273,36011575443127452578580,295006827147071980487455510,3909313615108518681,3909335605877945116,3909313611885720351,295010368921859365391840034,3909388382436471589,3909388382434505512,3909388385120891691,481642735678252,3909335605878338351,4017487970317316913,4017421996933460788,2720464469087761207,543190959207225,3909313615106945851,3909335605876372286,3549128999011889984,3693384937729831745,3549129003306857283,30108635455094245339973,30108635386924524417864,3549129003307250506,4103794495912322346569370000210710773482763084,3693384928871461710,327677014586192,48599033235748434352619090057816621114333239817043,538792912630613,538787543921495,464029343167320,538793987552089,4197618765568029532,2416732202847744535641564787551,4197618765567112034,3332927621004276579,3333035391398327141,3909388381899207526,3909388382436078440,3909388378676409194,295010370038993982719669099,295010370147111172987040620,261158675986180504375538541,309521317409705596817257326,538793986896752,3549056431244456819,4269685152475919222,538792913154936,4269929250501571450,4269685155698979709,4197601170159842176,19797929617176841428231210399314819,4197618762345886598,253900693057180352771142535,3404994012745970570,3404994012746494861,551988125053839,309521021829217316309447570,309521021829358071515526035,393660598137748,2792522055609627542,2792522055609693081,3404848873453007771,3404862071351161758,3404848875600491425,3404994012746757027,26861179837989486637991,340889142703016,2792563859868562345,3296967015183102891,2720464469087957933,2720363298985620400,280499716879306876570186676,297428516934245598341313461,3188794843964257207,14929438182671795784527610983101370,3404994014356583357,4629973125887439808,3404994014357369795,4629964329794417606,4629973128034923464,2900529283439932363,2900529283439539150,2900529283439997905,4630107279459365842,2900458905568949205,2900458905568555991,1584749446703605406305039692763,2900458905031947230,3332927624225502176,3332804475701965793,3404862067592541155,3188689285478364133,2436561009454662877050690352103,3404862069740024810,3333066162691519468,2416674169685748197033971168239,3333066177724298225,3333066162690601971,3332927624226419702,26612115992504192394536138495112184,3441027209422124025,4629977526081434620,3404862071350637567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18729150044466513326750192814885706469413406979307075762364161402844645313409560405192991617559943038105219741357898349251126254455025783433348001043454888729005202176376039393751608680953992269820059084526427902921979394618557693739000039829093221563491469823614537989981937312546005292356334152628290508016399079692421836581828013217538202985866480788207443961561854587270426926080955408721990168846039477804277135029141429077705356206131127081689629773079265407296830565105917270432643285639738809148409444294900935476491299371403407231866014136025108284435194739074197235535190089285211452325365430669225830020090059441590472554058317304888440466951469278341226000900089076327665605764867473867114545565592095588029754315484504864553991969411603709660097416701094995244260401418892958970075511447965269020398804376882748496044017483311701376507959489531882946772535495281829001400328040792606624339763857185985504232635288449428599562502529587036065153360171104144261781199219089775789156103931928255390546609650931287706252374972750167423864997778151936054944071777720447936442417981522874026227002112781720261670713678435218913919810932164527626051815288096467496671213591346455768224293494828270958588500599608590181364167970124412305658677437358472045424254101270030248177338828032942439560172650024776816756741311106216082035978050793348950390270072959145713124376202936837782564502868574233558103704276701088555768898420989200745938629080800941942312364859347112021086396758722700684483216916915053462497021047546780117980596278403265585713447555206153616246915108895773890897891856308803220167858892795512150948665518210312770268878381637334992277047700637162357887753069616690165412197192966625503257650893791490078679858921482965872540334581248368697697139869086069366154755507676388053350803465652613689863514797805553629562490447203897253489799243451010860836982466676123038586049958478095028850202594767278817669672370076021528202785197842638982324966402932400138691301812964318027806084839429278636874271382555045973873530763717031433446846351448094868802371699272822476504998546063317371044721166628901197722925271257079836098910577762335892791325835448827726719857181400204152633170999701763299377493466948035547951847851995470760669288233535429675618055241793926065513760332880111252145230882242435386492283366840057925635569998305299848032259726970686637952239570976785599035163369186319938480105629913794023956117855694338498272954142590390623195747765036487820488884799681535871311353180948034012769227129234463074673210154740310691599998496573444635056594508670507247054591871155394931455450651124019509829566852376199143869618672867412252128129383563884933647083527634459636107265907783302822135466250859227033682219125366899117397880025383171735857568920550358487926700407370665657703320965422390828518329931074568487890610029608711019873237621920747528588225364047481235354937462423630559146150236618945974943500203595714395201472433531827256426428837709766123799318412322966465486020585165367058354455533147560082082786411158931009499040560533391675177218312842459517983562290007895793381620676258970383175302775959860498696528110484450037951517537395415620528728021832888764494877835006)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3404994014357566466,3404862071351424005,2900529274313126920,2900384138241258507,2900458905568818189,2900529274312995856,2900659049165960209,4017487970315482132,2792522048093434903,4017551756753843224,2720464454055375899,2792359320372524062,1862040760768021310176846820386,3441027207811511331,3440890868369667110,4629977527156749353,4629977527157011499,4629977526083007534,4629977526082483249,4629977527155176500,4629977527156225079,4629977523933951033,4629977523934999611,4017487967631127613,543192569820222,543192570934335,551988661924929,543220756853826,3441027209423041605,222465965343991384744145990,261155133346521670568653895,261155133526670053709984840,295005647204031185825707081,295005647204097173703242826,27747218096864454390859,295005056800169633320154188,130083280787847178787715108692435880935307416843343,37783111678449780798544,309521317409705588227322961,229723652944902799149249618,309517479982482315373720659,309521907705524752689804372,309521907705524744099869781,309517775202462693835420758,309517775202445088764474455,309517775130387494726546520,37783219778036588033113,309521317301597208548684890,309521907741557939702281307,20771663611648759644268030440977501,309521907741557948292215902,309513052187373504032683103,309513052259448690256655456,309513052259448694551622753,309513052259431098070611042,309512757039468324679857251,3404994008987874406,3981597727599244391,4630186451814724712,3404994011135358058,3404994011135882348,3405128185109558381,3405128180814591086,3404835679313474673,3404848875601015923,265991427100947726281356404,212794558642941571084334197,265991427100947728428840054,251482546378114711788467319,268409573888082164520531064,268409573888073368427508857,262354761052225871796810878,34831632582670418064511,19797929663126354065530604550763649,30108635455098540700803,267204780931709796950389894,267204780931648221076173961,30108635455098540307595,552017923552396,552013628585101,552013628650638,4630252431102325903,552017923617936,552017921389713,285334240503034159461446802,4269929250501964947,4269929250499736725,4269929247280346263,516831403193496,4305958048057799834,4233759698275677339,4269658764196852894,4630221644776748191,4269863279804298401,4269685155697144995,4269863276582679717,4269863279802070183,4269788524017235112,286545526587043738820195500,4269924866682533037,4630226047117833390,286549955228785299640726705,4269788517574784178,4269775323435250867,286549955228785302861952182,286549955228758911361660089,4305962459794519226,3188794838594630845,2540322667446678718,2540322671741646016,3188794843963339970,2179001769039697793960267756741,2468265085219910855,3765255598414247114,3765220414042158284,2900529274312733903,3765255604856698066,2139341748600321390945778545878,2900384138240996569,2900458905031685340,24794892168196845515999,24794892297952102757601,24794892297952102495459,24795396701117885101285,24795396701105000199399,24795396632935279277290,223678138114639618760291565,223678138114762767283827952,223678138114762767284745459,281713661005989285024937206,280502669871779273676961015,309520136601859309996356856,251482546053851139497538809,251482546378114710714725626,20284846138062690803795623184708859,280502669871783671723472124,2540322671742039293,3693261792425686270,3693261768534930688,30107626648766975489282,2540126954376934661,30107626648766975096071,223678138114762764062602506,280502669871783687829599499,280502669691635288582141196,280501489100014571170837773,268413411711666180753929486,297427631382417280946877711,297428516934219210062247184,297428516826132819005355281,481642737186066,3981663682461054228,3981663689977640214,3981663682459219224,3981663689977247002,3981663689975411996,3945494130235159838,3945494157615641888,481642735613217,3945494137751418147,4017692487531312421,4017692479478248743,4017692487533147433,4017692476793894187,268409573888082166668014892,268409573779986977370617133,302259497161586142177211694,285332469507516692287599919,281713661005971689616749874,281713661005989285024019765,4143764709392561462,4215875087505732919,34386910944130993796411,4143764709393020220,288967807336567047101920574,214005550966207418919859521,33945342142012089972035,288967807336567059718845764,3711403721937433926,269622632606972250365343049,309520136673969689182352714,309520136673916904034284875,302267762383909433500448076,3711348761386595661,2576369085911151950,2900659047018476879,3152834207538492753,3729294959841916242,4017542958513337683,2416686261009979831313793168725,3188924607005865302,2416695927988831702742238639447,1916593254474117787731016725012141701084505,267204780931709796948555100,194651372802356177241945441,228505427822291087000515942,19797870205722967851824703669187944,30506893262559937046592414670402922,262354761052225875018036591,262351219097215336421569908,538793986372981,3981454772028716407,3981632903649834361,4629973128036496764,4630239236962792829,3981454775249941886,3981454775251776897,538793985324418,262354761052225875019609479,262354761052221473750300044,262354760872077488655480209,538792911582611,538783247906196,4630239227298985365,4414040056906134934,4414004872534046103,327677015373209,327677014455707,327661982070173,393665163965854,340888605832607,3981659298641622432,464033908143521,3981632903651669411,3981393199377560997,267204779508510738827097513,3981632892912416171,3981646117386991020,3981659301863241133,4630186457182516654,3981632903652062640,3981632896133641650,4017696910007612851,4630190858450253236,4017696894975227317,3981632896135476663,3981659311526524344,4630186444297614777,3909584125302158778,3981659315284620731,3909309213839209918,30506893262559937262784987995092416,3909335605341074883,3909562118963475908,3909388385120826823,3909388385120433610,3909388381897635277,233961733657485314798940380381366465999,3981659314748143056,4629946733313406419,4629973121592473045,4629977519638984152,4629964329795466715,4629964325499450846,4629973125888488929,4629973128035972578,3909335605339502052,3909335602118276582,3909388385118860777,4630177661089494506,3765255604858533357,3765464512067810799,3765460114021299697,4017688098882205170,3765460118317053428,3765460114019464694,4197726519855429112,4197862859297273338,4269924863460914683,4630212847609853436,4197862857149396478,4197862888557000191]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2197945961383134333490500226006825811046948329897422341072055104421891683568614583930920212172486443559655716752930964661010266660989025407166766691057729281131611683014859762679324423606498359606573393311521130285682023427340689965807098298815316645740186887602963087889216628967359230542361906829656837083570141610335006458478365929631894664871690199665620445276454252518868869075501294432225638785210909587719514687672534757259637040615674579147072757700057456996122183954759907496252443306910489486327170527521165347518203133676573866146353310733523807702184492083295282207853721438920640031684723566735917665261365640021030143818741549063444373328604510190665410643631136733884539821321609125521818717169961463070011019823815896006004174616587248297188113481356372689105762153681287009846615436271189436637893313651412910862213535047107821317140863676509560021371222598094624060919524638483499418476776592253223227842765765149779101458887918329527756368488388157491271373675770350544892632934823949603250784622366242048367573269166354002969835531589402214717807643456620714304657044339963560594022476088502464017504281853235492757529378090637538591615071471245988843247579806861665482211996188390151223440012997729690775090198857647450460616030904004504864052086886880584379657919036126877535142826423052298325819448829223710674745275756164043773621897921007001578083619847028143220723688049319756147442148863746066399620841581405376110779058192986898394008630098869637690889191376396136382729031648665294326654441825545180377634701729356271585764468254315179399445072735255002244359162656772548860785769452405852977554007948967825721737837929561141113852144981317433386306240379235131420354365327108961339020248836030974684820783250321422880360049874120208628778932425179994095109727579201990474008313874631199142097493788928687447744023361951283948055009742258239020711366005126641364636049316143070482534466435869632688587729551004015811160957736222636924515839134748650769566904223679769812558783938841629527353980834509105093267120182736409300012032819390571631551016836173704125630465703294159351195309465090762847791362279164203221573928991631762763738094014135346325614137407493006581877889276137637717292213447684077010289691908189256546032067612828731567588470539379048353037390595833809761916151086404176707329579250981055644055027146094392221161686397630760930349181376583074585107441053722566634493718852187144256352661325310796222944580939612088012502743083017681545089974295868999518014733897397602379178626767528711781052382682344457593980497007580823754275617208660106603150147556815087140479841495216353020701773667141030980631549069310664446024077031107342534204656420926074809111181386576846391884478952433361728569343403672398484195532767338635065414755643541904031038597845944239730424119403674238423026904923232359701389166381687979131171987768940159562436665521466515673684866994285943062424437095460606472564603500373679639499343402851965846610112087449349430340006792063813407863960241320186029229375381978960242011671334874331682613610406382290953785436327958063153724247613019884049514934812614805273433674670177982227978308886119865985636471673667649824322190581242173059808501130966903534628938305530840380070366189357839560532193591592412436685449402993859212211607722745800494804510757882196138025080431400260241441029637240551481396203784151350059253323856127905358252754887116759992314452428918141277729013516587154259320010871835547939736204556601728219729144087529253349110009457413950087966406732265608883989532392924131995847952249474364269620415475766759747250707485540802145207151674591178451772697492422103309503078531570825664606820623834372929236662933329772214378561852281930879907259858476304537198997157662694139548951804511957946386242257127566921839006192341407809738346581329513192439340602878)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4197862859296880128,4197726517707552258,4197854075283453443,4197832090420262404,4197792495115187717,4197862857148478983,4197862859295962633,4197726519854118411,4630212839019918860,4269924875272467981,4305962474826905102,4197788097068676623,4197788104585786896,4305953663701497361,4450068853925099026,543207871755795,543207871952404,4450033669553010197,543220755543574,4630243625345496599,543220756657688,310712384565024142766683677,310712679785004512639497762,310712679712929322119509543,310712679785004508343481900,310712679784986916157437489,3909531332636325426,4630177654647830067,3909531339078776372,3332995813542213173,249909873458461736281574923807824295479,3333035391397410361,3333066177723905595,3333035376365024829,3333035391398721087,3333035376365942337,3405128181887940162,4630116081994839619,3909531336394421828,4630107283754333765,4630120480041350726,265991427100934532141823559,265991426992848141084931656,285334240503047353600980553,285334240394947768404555338,2476107382894164710101504374350,2900529273776125519,2900529283439801936,3333052994590619217,2900379739120744020,2900384137167255127,2900458903957943898,3441156977833555547,3441104198589953628,3296967002833040990,3296966987800655456,2468265085220173409,2468130931916420708,3333066177722988134,3693384924576101992,393660597941865,3333057393710478954,402469307430507,402469307627116,309520136673969680592418413,287759176700890805498820206,309519841453954130643531375,4089701713528895088,508035310171761,302267467199971058545210994,37783183744840985622131,3188911412866332276,2972668238117615221,3044796222642992758,3044796200899720823,2972668251002779257,3044796222643254906,3044796213784884860,2972595670350182014,4215751927169201791,288967807336567059718387328,3333066159469377154,3333035373143799427,252695900208876782455666310,3044734633616619144,3188920201175381642,3044734620731455116,3188920201174726286,3188920188288906896,3188920188289824402,3765464505623525012,3765442532841109141,3765464516363564695,3765464512065975961,4305900887143364250,3765464516360943260,4630226039601641117,4305953672291432094,4017688111767107231,4305962468384454304,4017666091199182498,4017666091201017508,4017688109082424997,4017630921591043750,4017666099254081192,4017666099254408874,4017666088514827948,4017666099252246190,4630226043360196271,3585298547746289328,144901349133823219849134191889670354612,3188933395314914998,3441156982128522935,3188933382428440249,3188924613448316602,3188933382429357756,3441152570391803582,3441152570390689472,3441152553747691202,3441152552137078468,3729418120178448070,4161763684406015688,4161781306925725385,35274102256442300446410,3441134978205759180,3441134978204645070,3441134961561646800,3441134978205562578,3441134961562564308,3441134959951034070,4305949251964778200,4305958076243523289,4305958061211137754,4305826106662467291,3729365358919300828,4305896475406644958,215211524550189711525492450,2436561007091750084027724609254,34979170574622059411176,278081128469113808173676267,297427630913880183925651181,288960574339203587943446257,309521021829217316309972724,309521021829217317921044215,2139411874859382312565744088825,227302258882196275537262332,261155132968157723046754045,279293744088092273029691135,34388009956585591944961,20284826289905448847676945359845123,222468621639056402794034950,227299897410698060177749770,227304324917506126621849357,15416216021622506637667300021319445,253896560878381844193490711,253896560878381844193490714,253896560878381844193556253,295012731402221048802195232,261153657138559822728279844,309521022027578026697701158,297429992673582371053254441,19960169120815644304629995424495405,170155463524823686767427400600671008561,215210638998255837792581429,222468621639056406016046904,2139341748600753815682359768892,261155132806010540784629568,2139339328978659500904604514116,261148049256180663871878984,143569605772624238988365413941470869324,280502668286327467560154960,166828499292906827820227497280958904145,2139339328387931393361793922902,24352170440183073257304,2792522055609628506,170160981231656687144048347234068346717,261158971134057100184598366,155969288980203687767848801,261158970233207414619780964,2139414284445511014554293712744,2139414284445529079530338072425,2416724939404651450613618489195,227305210361248067991779182,261149820359863701973776242,261156904197888751336830837,14929438187508089520926071361910648,33945288105393228625786,2535596211121753634608466638717,1393962747637560196879402538445858148464512,1333970688738635159968650272878665302751107,89521257530547398171416032308236982293181277779845,19878029173412437942420289149646726,295009779653006064391698312,5296681772117854860594317947821236103250133836411978528651,2188940354106518711008780498831,47610958836589969713455093834337446985295773061198638083356561,267204928253599367701542804,11017771450274985278380591025676108563549435799,261146278386880552751478682,32470161141624292915100,295010370038774063212279711,170159033932141251440337205470414124962,28041321078955369510822,287757109908769475543447465,20771623968550035493797628031809451,2535598631334360073257549313965,2535603468218824695829374121902,20771663611648611601989458031818672,4610297361127876875264125051757022321391139431742089836471,3114405127674107891740769392948395734864376407539535427516,261146573588835516111665089,193440528647535644902176710,295010368723722972020094921,170161468177813165923924059079623653325,288967954964510066754926542,1393954106114065040293544507804626042173394,15165900695090572202071140444275536405828614101,2367204931050850553443844569046,35273904049691459270615,2900529283439998937,3441027209423042523,295010370146974803480033245,20771544684763355480449786313717733,3723985993964836054261940631527,2139382852079269301783479728107,3441027207811512301,2476109802223452991498623006704,309517774391616823043766259,2079954477524385385892320917494,28272923431335051363271794086558108207509894995267274532478700368494475256,20771663609228546569633141534504954,34536322565486465267708,34536232504485276039166,2525696320241675151593216358399]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 238985313021643052955724339753496214887456801662810460856568331880156637410998456416874149920945998540025101807824826648536460373442552773335877902926935024106737649463517212475331102313081290150660823770693803627778543707402064899075047003125887949238777234746988767271221526431101527722355112564211206376089380638227730208685611636937118376008962026337026390523385370046635510817396912732087735773030242515572381189284852447566212728593600406532494364951849975859056932070065932582536531082535836142986708790301025999937724170368182423185675709863893329914038593466838674147463744777314131247547163214007664523863214068738034945884684724869625109526541879078707048343105855768259387503955241418436769560212223707482008488457233880488479122877855551258976747001279910180983872479287455919790949323429340953871420399432905313284038613923834879112324877860207251205493601320509530956306354974440866034530962507398768957879343735203825759905969849568261792744365387141297388031219176309528935642349983852522141125658065523172595463373805543454456513189058991216684814079668280459313313461117423893989835938427505005451092313198820449645108398190779345954859630710972033541676602778078167967569508357649812964435974965339125198830943834906149862678471253256888708121817319559030763219906710247401425371851464166339908376803287457864548025576759884825994420133718146990039945937566605655577031765430202945639113875232436093614882554388627590344912862039688920549612850859796383838931534076174424650492482811807054127976247567437512798106667580936316894430751708230049037321017871911500376244566384597217457453956643984966056952509711136797175076142893201577461039894832862859032811468904909878165883886888077028025160669270867330607392344714333457577567300048003909219007487956733447347852095373186350329239205044268330334950650196586767633112075810468730436023528977079367564963515846436804006953335205939366920982803288231390969874918579795644343652959410492294365545160951517058251970219628489228690733206154959380630069132605374014503470307226219381176124399263195316015443601729996996030659503687050477965492540388883615759249828062803777588504200101579452405978501468991381308739406004252380940669873139613692498838105734502369014425728949831703831314009111169759888985957920657673886902500509159117884044924808499380351753395124306721399544682816473445506471264399170634741086475810134460923358509977247692864247373862018888478614416888975653606345408666820008221689786687539416592499906778831534671074690884398342680328621810175617450069362183446926132679998240582604032961630904360984132598346438482208035444435941047985094997576940487788826499245210910285665117983434022188021745190340546137504433579347842295847521167506595307102938742529708055131677199023887210532233533361917213380183481953305379338092274172231042100946954891825707609061517198497491530129019281808942057958885343997592715574898771453517872258652645652844259134314771487652548971580550977721134572328052414536765051500507174494667913799269622511748790261441573304878225684103266595535985747002173081794790913861225784360684242886030726021525956735550710893376174623995182949228881813007793835047713948363918769033381383211225465259685230338722362186412891573687618573464131555258246339772606895882903537785739085579669906222677877375474128936084541943214175893436253052722514855641149501198890896313348891733817329334264071789947571545432542770180487173392034982209902721745333851394558598018408896368929443070465447264411281681752200233833784526414428264007820657350982175708233366999222967717498520643578451451266366265979502369527954864511974401863595246619260137737870146985050270353900439549)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11419342826653051267887532238575831983011674119,297429992673586770173769738,709457110850014017378176800633736704932205871294461978,2347304792507642404501835003936,34977260795473318557730,1290433157317732867077861960576318361450532,2178967919116730649118830901288,4522067079435597867,34684058707055683254319,3441134961562564656,2535552680641041085551484876852,2535552680641041085551486449720,309520136169463166354864185,2139382852079341359376980785212,4017487970315483198,265991427100947724402309183,106348949735820329192693754849093498950,2436527156282906741717714352203,2900529283439999053,1916577303738099044098046678018667691587662,2900529274312996944,1393962748205616195613820747478534190676052,4449939106989619285,265990098719082874792458330,20771663582629964478425108410546268,309521021757291681923479645,2535603467923100116571523135584,295005055701117575633975400,2198842661361722366229431203948,20771604179638571621174652308568175,163513948826649093879038051512514001010,4017487970315483252,309517479477901026290972793,2535523666421370264075031689341,295012729672812405223929988,284125609867331494414268551,309517479982480116350466184,11419310151569971976482688010827401681598789771,33617214063853849980330754336728119202775059511436,4269801719767414925,3440890868369668238,35273453658931121895568,51427314098049575982189101381682768174482807942150775265179795,646556636445887299702286887084391877842338083035003030,340163116565237535309047793333510188144026879249987544345830292116364249905304,1176138162442231762207648442828957793663131,24351954225629182441628,281707020430324315832629407,2069015164136825735363048723402710308239520,261155133094205713235589283,19797969277208054009418049148827814,355454296009766129016895767048254339479203817119193874683633481897,3441027209422125227,2416724952243531265129094723756,32322586938345965369519,33945288105411483809969,3441027209423042739,355454296009766135959028544370043200946706772521538218049313061088,77098315163701041257590944295784139997623924406497,332092513106146,340888605997283,2337443590205144230533671565631,14511035180390540153357883004774679884850823748350809127937823210739855640527953607026,83085188219319142924822189584050436476,287123064924724094276169424281807763839,13738544065495779731172526133031236386482174338,297428516934113639766047107,1726891579626154928146263241330070745319285502014104704283515325231624330003495385,233958488471912458624851263858265831900,19148902437564278814242887327300068,25732514554299709032463880659610011098250858952468220596214198391112776191]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 380835257502389405905496812407650576600056635704782303422563163097058945522434723084271212243055708340520683138598943308658813179744816172505979042933804201083885343857346137190406261717399144280150652427388994516707359277108785057832640468847194049346556886896321915073427332765138310078472154181672658401765730002396725605940454357035149220193776558912151080127317394810771210893223103007634729243975930936917921544179390865236141096670549712779073401075988257503956310550609893682926606094388143174262844375894479584196563778578448248476529035903915144670487879657495079680753320628528474220034021453600637085124696585083769267736217130392771029720350472393162192265282752669709084731771102508886680664666352690290827616928558735789946141709079633510294445446709934277881419520054739642424070165271815676491046258336152264287897688467478529022511017861822710659726460097311795488697886000829438488271291789337727879305230650951229772562969199562566103964258267807256904460003015972971237745243711554711844194139098385980607467962901097368208159372232065831008525060827365135482195206022226975665234177400081132965231724034123155510361637514918239861403817887460085858471068541584407867396317713675349703587789972963127952494429110129886800157571514498181412265031759860186909543126031310483886361037945460309248808420628774162687193474030296741481749777403635638185416444853479366324149703863499387571303607029833659486930921475991009912531494912642805914848444114893630526407123788224538168879106945781850831993919681195685609591853501505555017735904259486454381023769401151632837086217129461578939359003647901365684858355047430991694763245075781868762437055624510894038626333354446674200404903582989132051282859903921850853151569209168408169188498581616967872942029868305281900030335022175084531558828237085107746942699857389953550669390041727811106786779767191931903585276017990429636991070444956978295210681830842128040346852149360524599870690344779325493859543320477906982867410700755944339661347647848150129893872296592717250452645021405423960473639412962527322898299622244522180685118425527807432815449608216477561350995579891288135997964447299711400509281454558755125106176020421765598270789598867622237894198248801735667359854643725562893676851360453709955068862310988798914385828165287881234752066110659640076830353616617053366160078433158486970605970729356954301659397642296378653146126171655917164770550984055231458740212631476578017234450554202915411065742634360848431262025327911410759865400221915692151419300525525281913519627938873339021770428137291989675791362732894134018116246006874635483971094990266300561865957330172373787978256240459783120971409645204254630131167697395385303053636783382107011043822958886168277303914604096916161320862950437558780339489322981418336661947661115918219925921799401468692976352304381872032897553618279580365342927269792301084791832123450899922517366116341671309564608759087423270270814584374338436419844285901083231981683243230886489326057079373840556)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [281706577618392367849552393,210802194778583365252229384609917045221804753208609082970244159988324742085240,2535598631332954802822607354543,28558900509164714169729300489091760,210802194778583365252229396583269298274543917026434603256661180094212058004298,2416744296533735573023362300808,210802194778583365453905893569570163137799327271518339103420727723369848781817,8631751286419565647920070112436005309139575308502782721023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1821435503415018632357288994509927255027180279128315516678605282986303820278375506041498752762302697818085783443297904587730876773401612301123285440661593363760950503155950047599447337868869453477090911194129610249228903116568662206462396988028066299000662732726418989662632577081782662114768258453905338696422650457559397961464430205638577337089798884799240081359983459457053253617278342832306396529265262084005892775045567730811179397824227375813537912088725683045552210685972434803174137028616082685878076141283343975149424026102014540765306409486490592265526767626269420231462168779583624062471402025593850087193767371696663548839520230590254117936751579120864344029884533525139209319828042650629718254996339337958949491637093624681306677300591425457579941529327254547040909596615701220135165974705671518604429361244032644000653446055878492266675915542117330789671287194533891557180559830696151624471068865324169778228469776720576504108804231067491385965189171574296113265748891497482206997911987877244081129867065028910310930300872157948887132675664680130000712628822877286389682107120830038874456670524996220856449152558993981227699008987903028777116710395321687352449591402403615430705403890181388551916875358157521135971068625355752996051303775634978127451503294803546022460379851917360679657438444548081119552594361066936196079409179725885732413932234557105105688164216332834368248634281349773373475253226692224250310872331793875883457422028816600882461182069201738217265740947974523571069514279976471991570384874496249555287313832551971682748749878912367586889909691445072924342970425745999663309772637738270357255974757635979950516895615148226083599284138365695020362453309808410898704311103514853743621422241792912361056163270283574499175324763513860190184702373025708830791392335584362135483596072298787102168409292272056068247405985346312960690722780888934595481578952106127411038116170084966693133368105010275436207948549972899126122998746538372628207628439969162156466250889635270037728540092533924370975221557722032393078126977080295166792659913564828162718479453054764764367716129568460115070991384142645696100371754881418456052842791827695620701318755585129631149598653859168019182265988431191329619758680748640996551345920776460896243639692585370163757847903699570300390259915632297820112823387229846571243650880037540415487030991108681170683931098239662409531119269152021564051813789534973603751076954002257751711603490613954226297512611454765088862504064366966221480717622466510125712223226554527548612943297510998189787675444837182395927628947684131507650955333313864390424597338597946733773440584599615688285400354300607250499934745585856455298056820447105075457244896696276593092690950373752937994016071699325833884312409705994304047293214730920703482341652043049649854145736553613227933439121211378313980771417108514440)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3723878399419406515654096600071,2297877871589615669211180842083,2079954476638653215677201792100,28558900509164714133691718383451278,13418076396514625422042427543264862927876541622302021930354485354215249097006797700323,3367337155829680722555200912613,766334739058591863637252520679912258530940036696653043,2535530923371389792445954538740,36454964027177931062519,696981374021505145368362236227499430132985,5296918240159771726040628365848311257716453819510285778170,613631927560096718760994275172959453975527034878278908,2535528505667036074293286878461,27747831922914379166236754385321216,28558900489821163078004112812981505,227302996751809671010336003,3723878398829110705291095981316,2535530924107241687664913038598,1257898213499792208667982183690,633895425486290583416289737995,10304702164991035805320445764058384,1862040760769246302469631130898,83086648750906405624236197271744298260,148219307322186890113778419954778914069,309521022117588448206273814,295012730825764712262679831,20771663611646397596335467165924632,253228318989209752806616308317693295902,227304325025605711818472736,215211524946524076824804642,2535528504486444589916928032035,2535528504485831964019036929316,2179001770810855669714056527141,2179001769039679858728206482726,267203747914057069894876456,2265004514635143648297930482963120938237229,696981374183962498649080618253984299859254,178940502614072778361290123,227304325025605710206942605,122302606976210525231227183333777128906,215211524946524076824608204,227304324917462142935252431,4305947072536493520,20771663611646398244932978344476117,2149291208982562845188321852887,223676071773181737152855539,2416686253778423729694073830901,696978714916476474264982386881187235282422,18481258878321093253217505550495610780730980689374422275341820,1339506269275241877226577175879803210513919]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1631059699093021800401740679222877804659335177113540464186945622016798601663997983479238134195461200250265132307438609055578926801491859603893973201072221911051993457479085588561319074492088465092842438570427433856913606035737218357958125032476344297388367458875088622281784561964792139735726927209542736953921589234977874077643491677722104467290162378640788633398112694858825504207011802005199919304003652690725494518941952354794325986326820213467396573404158000203978820038815861405389358950204059992412758666192119876847050038781822239120488067065458363049294939562511540365466500282154825931627014400441000222684501060670519390868614413771140080748069389654968310936389299728934742708289455032371042587549544742785874420878405968522269141576993005232523389808503571236681353752904296790734109328431783104174465361041764071655301722780891852199827182318874989131824027394232395260759849020545420883921940281046388314692511479626639308527161073577700042434056602315364381198575685879990781976541905357704300514322367698083296222456518115757878428318999015783826001788067507637907960405632214884011934835622627449528733851529482805032090023340658216916003627557053755469696909454675932122783952692508446398827698938553620959002037812133122915456815326202276791195079413059483879191974182041486889169481967476902322597243817222192090916416773383178623977754615161973285277413909740175465725301523563249870292959079653789030013124573332822658972267396683526078814538712512809527612684319379969187547839944609348949614712037753274572594241360037724196057971214924505016652811915040772705105383939405441278308377396709472328289115467594044880343420147089702737566767968638929503342310413897100246557970026057800002252304439858448562551877447384095244519155967963888139697041650598296082046486223023576481816231453852421849693518706981152186363985839987015431424578403246976631378756290630087157280502357651326945955048995623745575636166763047270747566693757612425252971670989457957304514180810968387340357473743375539316913234379721447008289538447327675130590731447790358976294100085884570141567522303400718190290677517034257283475803983380999328155151768133843277002158761228110055605133138888963199509552105805321972792999794972129615100714713623368117029685886808112937775236811346960687343383891329315260472701643667082676805184016815173277791158033542812122678051022438718618684939048888330994863413134870258542448589977865108658593401668709355521301150281607026579674456293810942218558249987640318420160946816434903148859846530102972874520342193268612162002642082887076075023607336027809600192436758015268916839832739420752160113059645570279676356314113303088538624632595368348074383645609410942117713705545146479477630372781720209817256628645079515050296357044747244934897873275992010552007335791210157561366751584046230221471037176998283485682038087852319266715453795215624006931757959088019210093371596672694678931138304097130162851138638201621177227528264548440853784454775178232)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93547078084425386124579238983620977641053162782208,114633653770,297427631382437072156179980,1214212565989171578701367990889923564486158,85080409446566175342656931329540636175,696978713942881193163225410263440180166161,143571390723706983691033610798794292756,2476107376105762890976389381670,1862021415593724234675228917287,2476175091301586310109243391528,166173459780890634394043350048433978925,303463109778391991545773656,3733781915305984538622388878953,309521907561303985727094378,278081128271184132114955883,2535528505667036210634339335843,20365975771641299059039754670259909,2535598632218290407782499499724,3397062224620361103849827090139,422943688629252575832200926762038011797516507572002069230580940521,2416744297862549735053052788461,261155131941134673973362602,250273620558495683493511084,309521906696472113339318189,26122913731888301883311,204061046366707870320335575336587609691175362806936147340466470838,2416724941175538743136236748733,19482031767178800021443,227297536119247087384543173,282921259344760264836661190,32142022397896184373544184493485086628542371956545182111481805,1465880602580131108274844876752,2535530924109241540995827777489,1053649150298885521412652913815288491067893018866237394,15416493375809273989673173392965587,77377746213712751279849434,2297853678904484611162687848412,16771336503528364846031643914741271408909500385,1631236405785932742884536564172095194901103879058139464597798474104809,287376532196864674686853163869724698071169957439848426,45718879956878591288339036381051710132499479966554627077784518288118005745,2911873364584963842076231500065909028310987824789591863366940327559165,17606656847361832406913461322006527]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2600118365953497782102795853955466348926680686848687892629194325478612230260111389037998515148878009796527231842990482632690181483142411542329013194358894499559926299085041069972146428400439763423280399070676111672715518451987967598791264823963125152838635354550694234465054516292986694368727448464122595747048704959461877726329487268529275849709081199807668616931390413934505281142618138851263106341747296852748208442180520857287624001160780052359156815565967580406172901456401256489667112690152218414465283983501023056890043158345153178270015349954418980064331466671326459842536451200936583012453205077384836225338204269262664210233885094524546527759650370648371791874850729231087572281752253536743285767152514413118746144864251828165918131660877749063659821230932762742272577270790571038569645744130460865479255114526863848921625185708259621835513756175418391110298143176119980298878897982911751720708507285716200451723993935962455171298523656254119203728732615585239048187405624272664478704541554879746166670512686020581426213311167850348245172665733747377694967396611396090923491628706479379789243256213333414806403585667782464376187199429732944484635626935271279284392813984757652302044269697450092645697011866853857154284000122654963775000157502161961760504294758766240457693818215062026155167345370194118968452757115299223626946890672830260044079917702265502935308536777322909972873786575230692060252182205049340980247399580701443573211081088136194642295323836146706154271169174106569882288337627210627591332070179434806668343130837146103042642358893424378166367804364334743472717337697132898291596006642206429957024322757199082781632778276521495169075647435899321608407808200977061643035471535746686345290497529218158547218747283429032974812507026545429501269552355087403478196897065768607201338953014595700514210236890942417757256875313239857238239525060240533766817990585603585143068055700491906349637889325256167490295208186033741553747407641073257302972496647869638807267447534413072551529608243501643740160002045985594057825413279830389586872625298939604993729406333301670879514572350626995044924848236752488584240550378667475731903819529103748727121912549345178194187877495835077320019727248280472318619119626154113610055232310557948476694841374761122250657009690466786955994763771140096637803804431505659826073880840513167210704135971314997876938507569975353160518950511724557866943718281260730660118737071967823103751158426153795688374835919196478831531333356227258210133785016055508521225588001765065853562346857872976171568681412261182169652442386684236049746512434514539862909007198832730823090907042759038188422053293441340644670656569159126274415178932361222679895116393051779271801849635862423284793019553543464329265196151743765250571686520388022223673747902496394779521433404102137055688011836941705407003401142395324351628277126028443105061406172342366252569066609198199195203242675199488983040582872286440331306930562977209)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1698674119862881410910141514928320824596936274410916658290479807741976,295009779274655323624325145,261155132914114527249055771,297427630913871382464184349,2069039090078490595482028491952406785703969,18481258878321093119396699476147073316115468372244285238952003,25914941313970209798355752811292548973075907427631521316880455,27155877354625513439307,233955243335930953367348563517127802959,33913100087572523981766689873870929,85080733846266708632088552369308713050,1862084287411306759111644627036,14136461674526195483693057264662790415881945330810651844966396046222966880,1862084287410189730055487111266,1881862310573683169057360003172,81488440516912331826547758967668107009205654569065,282921554708838226303336556,80427056746302973590760540080161865845,10061025978741212257629338719535227,36453720791757076971655,8251972706159904779941908111781124901233639561,27747218061667197403321,20770772142470139824442782507385094,2367161405736433252528250470664,35080143095884758848240682937625220566094820458789,30506011840789780536712614140756263,309521317247553995839914297,658863765047480833564429114803056401858879,1290506929471498934744806764433229389152590,309521907597321788165472592,362206877886792275113066971708693845033605657401016674,1677034467512700373543152785162905922912612,27586226269962689858565979925823860,377172654653060720995472704395708583154882406641090988,236611995357477056886263443175060717997,236621487644028318372981568469512667568,170160007675944926353579140730567705017,381794220855198418238048993515258925114918538067449503148145525220,4511990168167471293322792459997232692099486261817901629947,6277832151531820064679570223036455266885295713300273709567]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1751152651753141930767748800809282822892997539876587675563653324845539477067983449863141092017703273311568827874309089449294257409049654013824877462753025483862465437879074027740371719971027511691679455128110244024239724800441365998866116912390689178763600838494802903021127745480402484414864392945235608591810085619713237283423590259128325737757541423424244239077919873818218993817158401396515744923631476840197455542309222969685076661640667096300837578643020212606862818901179405294604176441679751220339717622941503117360017750911098621873533168158175401881454936833353014091632645848507426531365986259058989383078232271811528091868603154230084678370558206854234907863690177087594155987780819649001255782983960201236313820762383119948016467935924119082177865418705610346802940567197977865840366780590800909696642791044731882211387334135473991344388818417513400497913493298487471770412598196301563886772534420410542119126063784907887680328534739324519500595335871472319342265519934488665235045265603386905797246023176048925791757932950131144816466460855171219649245344509991648527736651931231786823706232953327957556100933331488945721500811342954319488283471552938251341601496179666917259597418879633642999127148433366282066786015645678226126356359863769805389886826578121603379245669095294657670672123442250193469705198224127264053131101304927312884648907953630986767274346171061126470450724424387093021584046122953538654034867015645045451616767690334180432750187408348874933591337492342003900982081575219988484920122663850939742640086041220070072190680236180747699912798783338536708821684415878132526009260226050220404345588511813950116978112288535295106056726776677764482432822495954418193200631170823870868094171677707308184471706065176723626796330209557456698747869720615698191001270657903132124638092075971108338903447513959241707838318504610403379259923738804300775048290268726396956057060709823689539446538871701858772639272357916881309815351362887890336457120351372777705813576197395863024846411955237270353559235045507022128065175665059307813142185532397428420053222953129296581593502500662467469128484245130609758152551208468355216373047966057750987051617044405429347611153976595023309427318169329556769505952499951794100431736503506359460842305246725040268367376073756750729362957599861038276947609131074374316015089034208940808640079742743871862727164282734498014897973991010782893502485474350059946307017167172733037358670518496691772513665816156789830515008766636094600225735279898539679836423121024705766423532693267642548656491960403789002354724011636487703775812740948208776548149358205278884133631651672123660976448340846999118767510852513997074514111512274539241712974514622052949992485624425131002660009524064552054046396675343872406016430469974883533845501355751365742596639546210374671339574559131869807922139644142454281680228769899861865496045545101907652234941660157356716975808789424762006283963457997814232580085)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [35080143095884758848240682937182498708325791220253,10393154581407842615727195367982233233156129317,309521317193286483294437992,28558900489821163023976310447587945,8251972704830270848738650541472343243308712631,694479276606012826699889041963021801835941771682300603,421298182894696417800687347832139634904479635352182947086116209368,3451284598550832662898925688671249521757429069305351659049168136454877,34643504541972847946087474830394120,197479028750439222892093869277734557818633502978438873705628451626,275159607076763946997125635692680594223,83086567383558113670699728135531578162,85080896432399607344208680686349730648,1393960087964307098277453822588628918387556,75733233000211975602542463181742552732088564229212354711700340,20771663541514236550072381660644218,170161467454786049934808116672653575041,20771663597138697861373962836722574,170160413383582299936507903893624996753,34536322565486463107987,309521907597427358463640468,151403494559726252012071923804388225653731388853472451136189776824,20771663597139435731136911218787257,170159196122080137613480484889288033212,411048357058066169668944830,3763492480676610742041685410751,1862147413749195516107245573081217633108936,149916247410129227230233547,27155841189472944145357,178940502614059584221758418,1712162319915602672214458326740937069086302218013632959323101622322132,106348950003177896698067075825507288021,2157019548710306255535325654647940553259682070721490077073319190381561,838173390628787786689191221856151510713808366424310783]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 117473589818967048360827250634428122392562682846233450184949426036066497367382624144001825535366268614751764555657241183895626966617443815767287120985552627262827250862680584727509025392781424235419343331128883604761324289112989588233187802987806385191020154739651270734893626399235135976672986688274187228431393637747584627248223738566953456401718821202139088028172143664362977915381329703571039081107943072134228022315144003670011360794949706476875677332621751957465226795509276453418207733892072944324472102770094531361456255692384123742329997567210945661369529562589041534610019591063586362731967967639290228546650262813904405751611658173091258162180622880518857843473145508336443668645664667999039598209874567802954828209038280537351849677013620550332132404190486818141056597447399863893316346149861166902710049615063951967299462970361185075052642836361271869368072084296323763426898111880602387161173642459426768725647256404289856050884674282311295010704950875831556309696310076784590096263024336317741703945433692416328105647895067380385503850829437800364777537777793512075026997744087978972800280565080632549239115346659601126581880459534835011507654301263346690973453694361770373538107776767277731682552336146774577210022318095152391572352616660022960905301458796757702967314137733168073881377584353283106714836415383498203003422746369345162489881536639455566884739402083687638303335162096589372422317389190776409701246325115320699542716135186635109621762482677413171268265422290400052803824922474221828361612262236473839615711743151148871278301757600168865144559500609493458692461242422314432437954948664376308687311368096545085391364952106170862705342417541906677095505705179160938093847612697822722038940991517759561495850164389042974012324127362370222810096780037795993315624884475118642982524383221155198236745002100557204291168650608710815108099358610583309015223103618379373978112909998392668982822147311277901182620755564757530303037210191508506859486271909854407469634142299680413981864348548893678905199793386083072224343031581107512447648521942965383473084939951329616851302927908610365209565934426378267469788872946255692751770068545065850613683165951384863596288544478211459530426106776001595289026223372004749629685669938001715077184203489698782244052853620525583373824637079888597783250008462241424656065511750261502450177472182103107894248331727059615098948764299674697833300840216591428242764859400254770862195294049450885341003428485998621418487289803332890153180008638629615281350581943746372433087345844043926510249695930628433387762202362122945765489296967414498211517311616926018247199421092775251912700655833410872583191137645183953339394917811546643400730021393784352733137096504943683898835875116192327649341728302947558703781838878270518106569688441818127146345597201356286351455063558930880269549450143175773639256975434779335668225621431319696392638382089183759312388741453217)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771663611641675229852597520712736,11151712076953426178616785884384918095436235883,11419310161540560920952526444180803385414960238,2535598632220308038011507197039,696978715322273232442685178436080498787441,4215745322583245938,680631866995914133150873128832839021380735,30830520495764186554722439661012097,36454765969963087643779,28964152526570973050110250131801220,2476148492572930182280358282373,29074789135630457390214,1393962748367875472442148667154574142260363,309521317301526822622413964,19797969284462346526698982211896461,298631539093010370434974862,20771623995141681014752196869375121,10142403245063541571758180453598355,1197937505223938101509312914254782700897437,28558900489821162807697973338227870,261155132914114519732602016,19482031696802539783329,17526081796417994928203347501466789,2416724948111604731999782225063,5394947050672625007279705527478867723193805126767714354345,2535586541190810320817108829355,2256025020022308386942925440891610822333279569670752847021,1257898213499503969488221258927,2535569614457565370476894110896,2179025949326851566374631720114,2967198743648780701908432003958283661366676594118611190969,1584742191379025358923307435204,205712376859095192519597106941899694737687626262777129625987728627,2967186769929948005041668577035514440941873716989484614900,2060145019929353439854069302555,303471227354577568151389477,2967186769931063053191960645734238139292786121085221881240,25110662966566745363730102612438198254446223624634573689079202,285335421148453955318236580,1938453072505124126963317885601132298519973,359213722533533138760096819493708905913824497625580981,1053644765793957210438111860785508474796787643871413694,3783443383182509027734415427010,3367337155829680722554127009229,460614315662265965831898576,2535598632220019807639113582033,19960030355466986186761991059457493,5136179220060322875998856272176707909839435258717899638240694078162418,2535523668635592042461983688179,9342829212262023143661583951001969869589223077163918018043,626962347688987880925807151701835159020914245987861504082607228412,302804980446912147524745770012806397084547570961044347488025069055]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 98032643390798636008781371492113697757618821644045996534076323888306411133121324619436988533591463294580534288474581915318958091143926337722974135000359199071474028689321730600413794759974539752843188700866048003143722918182665860403809919010571685284114460917308855392463771395387674477979406934477801493621029818728783953702848865200457920976617316569718684555169894096247619096405004003481655644853183045809270371183209070055485743711994534782593715292768076759447581969676701786112595870101358386051202600348313222848423518607618984057940259530893391010712001728708419937871696819286980173654057413903608052944994715524667542287757069991339608503145940276468806545946475640588708156832704432421862877688242516390910104202543864378056688965252797160836535836156357586890965745864935322591080840780757034772766329935527500444362006599893510329266924638766550479375601295576814762010288232677842983232060783323869252477245511064957974961135743093374862601296783709410287172649492177767785424744419682558326220713007010398913093664070949485726733520467949777493608967881434606576282694133423225278953613488740416209273292347488508907593351936002491026486509199410607529230791633055705917843102822744577946104762141308588065100128599908137184664551403112717035348863160131981618427968732408075774115182186893253574429848076633635750679556330941504627261170351322831388550819455608928167242151925189252112154413536083345335131577651663559255813091065663853820854933815197163598223892072114515044477408628849446596855386335879802896927181565207589903914063325790826744075040309255268734686992661171999254205540852422104926419401522642064062155588860945593569827755467214529559209535262764372506395271209219948599765154072471965170037174417559527922442272809456648021353737593115405113638284157192981219165748253526568284968823349520661249600625338091816058952675756294896446409658690365127581590219947612763615682327474123897001177837609960615926153693434741492166088899681384285468233868424633970482531969444840777001713750947335307829382589476157944030988650510647397983112019414340963576085441564465345651299798489775075827460964056916553201866677627709366175684076436296452324153843005146183710356717355356644066273444864876714821674374753780581365485736759789907069920431793039111467076749572522122099909916003900544180620569654340849203723150990020431915322522005904679148306298018360740223046954169989832651769146659128307401828112626432140383084057302890671242892305561344388465444076127989437918957461704034959665758246343415214590346679589547999146619146180185354668227640081567215051999207354994653160495234569805542856223995880782597182924735434340036825973617409930234138802831366022591514642560169124983895685060188622151809252142208736880089275832147003928040849148990053921692731727439392626618704760908352981155371958308549885922845802488287584376451344147034755279355947662603579442893880324472926161950850108620605378243353345604521762102580611968518358217169657480118170258748639100568834198378450575648494320483189660645)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535598623364970281461831845445,30830520495764186554687263879349830,3065266475410979658658459548128852206449188849783423780432,2416681425307079708164027467474,37782931523471180515028,19960169128078940508553665413695240,1339510256959229231974047556741453926680329,1739122272408075361948542070219705419444953027476265590310331042121539,387193603511240570957463414808648505296077889794097493484353035135336508180294,253228318989209752806562236530835998535,1072658424582349537143467203701044407617356,170159196122080137612975870623984699213,37783219707650662975310,9679220397535906300379796911529086679696295763,696981374021416008849682349984063517509461,83162109056878157738955196738203293532730454099079520978356055,730411027742252129627949273636943666026737393378051952,304443453767389684544033028875722281620060581365818881700532733810,2816230077724829059723452495164862329231123971857063082265088323133755051521492853,113091575167046351790083385717422299362432019233097670615606584691076144449419,14929596681308932978015984126216106,76335589549566549297405889044357019713593262335067371366434735,5709671416650406979207696902906889940396296140,46773628239739663419834078960440030344765999007695,13805150921198167933993926155027739038985968606756474216963874795796449233,1916577303737940581727798485243998382082037,2925359925762703512913890734048569169084987382068050779478889893087229,20771485320474856823082591473649663]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 67998229719953459125285879127483475140146723872007966545410181937777581617620525087055540783313244325501353069107037078798601674707546799520919043346977653469491532337883118972718355908145499288113635595401042740818296766680752253502332577075820250106874187348975201739278539511682040081301041915234315513789028967115220508303502719558603541535416356696326009009851413811723327308509576208341551763158735444201881003590546339984622291666994053338696827107457663730701059815921269059655121440665756136324006983522980041105059135282162374499801302261880624434922983739768493777665821313279123627967715388325370937718328040002628570277339671345790443008676356738688945852967511222121175129636372623802183788675551887041584589152103226227826111931622991751973935918597307565606277391406755412115979241502677592851247434796443247292028706302012731549448055714030139732157205351869741677543509724557458423653547723943905895801017066263506625675370401755318348286536113538238267232215196031238117636568164591582024924464054513843579535762954630842057802514352651918031814213664042696375278681015969132706172825671882562975470577998860491976728013019274406640886770990105460277751013838786279512769149366499601931671076064334712633479884746731548256854107076740348120305731842656077568609127273421537376801849174676121322313103266173918104190228798833082403077299409599396094715715336630370429827432923314700468700652054298148838940014585684742815869622143139787638008386511026925746510735547399250297558294124356474379611806336280523540101748299984956191629950694343515669518073452758647948271659426389203131061397883721334284686880393596773390927403235468508146060523068019676660245478048755625021372118685247316876612798479740575588570955352987609353448602874862370543258398146473047475390813958644242208563975953906439843139071234634104727885881293364696800690742043170756363743559830026517496553878803828940975972499110513244519794521892784215333693585388648668943031488589816130074085311217624579455968495733200634827416671002303254073819742378618499360313360243347474849432477169788353146856997277164327864915419777002460991030227432336579896520323164207907728566963334155213570725614661692115113987495330409802123726491410102913092113916548185632695027365393291754114767268609783103622132788643671235917191042564897984825734643665275896929045868628722112692482120526297827658419834582050611761745608177723533783334765126066223169747795669002967578790186743815805730750009322673956751724401865621178291317142674390552269465126730984323344290066170961571734002729675713395002093673797865287491229113135407199187058249193434776279713775125989448709743034505962991215527359906820694258543974173615318894230432188815562990801647697739606033437025264652118257812552586617602302119749375100889470531372174252016580966027225664337782191842768685860050690361642048081005886801228091306548610887668561322995613063452379152967694701218977)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [18824235340775347997534425465767940,265995558306801545015478292,19797771170528532677318195191367711,19797771156016109621097509833820193,696981374021534855929305049270319038744620,2139398573428091102713608947790,2139382853850444941256790132846,17526081856871222749514195301320815,2297877869816926798284115691632,1685195792033863409225694809100304390129525674805837555457442816870559,696981374021416008845697781199944704379043,11151712112845340789462122867077162191831746738,5296687758795051841809182444337147830413737544231387318466,19797771156017880778713777266510074,2139382853850444941245515843940,85080409327713050205361769213288434045,553780513980172237312431943498506340885511815326976383,1685195791229928508451776441116382406462690679552915961872902584158604,261155132445660990427253135,295005056259517751550953909,2139382853850444910459190266296,261158970233154638063094202,20320426440742649988435588227381118385491604283203587251258429721763269055,13805123921757783881047808717254274871619331145475955588779282505440578022,3963573287911125144437020170721293320601234217349207069299832493656743609368227071783687439176078618918275583]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1885276960804640113245180878843417550314349841718434712546356529216856380217962952398897986225171950646372322581130086969249679368648187996405088633832409275480012294548026610167017266997525394355690178373774342385117939156924456802786534155745343696803189784629287230747353001054753433954934943395731074958169870817088216574281023261957311517528036398121860129252109743420821485116795593110623813846810688223887882027810724668175458828526576488772217904623172081449951329022434556058741493147935770950466367031452785615359026491636335587652277766347573732823706099391122816370386802081507812301712031601766685744256075173442789562860481180973912582326272915047115407789780604737838507503374864597370096084929483682305365397546981205971181394321315546400926019577255799824895067479381629684893862100551783369806240994202583188932117807746543856725851458945934560294400662700499916513724996786992138135278005575557823568275117668574064384445761682760118711070815634886767035636459413847921889282217648747722844349798174463169406250603656154414854968572672749752654149011837199079509803746728267043611017987507033917667647068672595956871544664544513598224632746463310739410519496210376558689379013823428905757838571271682323571994407634070874093617368992837629419270556170982580337606106688767055686258157152201836102418604720457009735839194094191030920659925192518542257564681433557720327758313577826647533887114725591075645402090842272416047481325472449271646142362322337540606258329593311538298805396639582106797724236631519014021805874722671265552593961333994946111494505523316356501752201629577933711738568476703657725416747286702162844274352344980122722391958222947398501515420060357125616038846266055868892284270341045994365739851954030880086618831249447403642037492891899059713830955746852634024310061045086171319256473226346177087999282364495856014383260424803487120804493467867057559126590980560071741370300997448516274521594597753546397069624871119625808033424801075075213051725643238177431773252876166019978560172130581446759913382586564000881146295777614006616490665489934911845918295532973794591485977724118035875665879184244759125368837243284842767697831416865374089073284046787030886524847878380987223567858000669905180831720152958704023667477082762604406717645942346849094879191683962421675282162132073006917039443876166735818039740899525224114555812690327454509983028491456804381236087159476529847896415965638000930964217790921610586003235041466718942433658873401639869027509913055814842855984790336958560327333401698073547416383806077173103028639313258959213820675565587492888571390533076510876733883506457619579259530886528492538834028149917808875701486046549625359787695437000671504104899472848174549931931615723857734665883475799349495701962290446562510802656739017599954634675225315774085267433165629946067800032028542871423748164834251080001748669861777761)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [205712376859095192519597106939240995357212222398665279148181047865,20771366353693719840076122569886277,309521021757291680311757403,309521021180690184077527644,42388365009856058952984241292279078079973869374062,5174360963117194696409209141979780315047676528,20771326816993160454655685795007151,1951196625802976387225718541053,277818063226809448945831058095985019665,83086648552810605845092713786143034229,205707355177706883174986038307702429224079340514309707920570731478,83085918346450797260202215567088700378,57049365837669565761398312737659401241744655450109137404709851,2139382853850444818098602658782,43391839304898447150781173245565281021469847554370327087434722,70710570802779470904645047834191815100894105108380852022954986,1685148069990607457886326730414341525995853313335490791840171652697070,84416119897896688413538573676711005170,421298181349928947295616990784303775561091706646746913690253675519]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1360262156298201724627780189169281144161212367230570494778673593619006022575451445602396081512513556126843785197172226571891850881955660378267171523515797430872843654606243028214930750723844774720610132982615695881482709645793606177355591915536955938661730087787426094273653033269881627757743962542926354543414106283538809838455100293325011124053528476800206305869445452560191298921262949180526360282262903616610025776301197948157166040163158709143373903719315212724195255697290244483883528065948472924347753883601292223500155298892435497268160578067448691952546960969155899671558371651573873789529076536049021746376175411693176562865823525019747638019893117796453398434384973628237139807024767118685414593876946412561795038822719499086608430426095725410451793386667713974549943637109001296529115732836688450285379275812419611470494081722264760835342511612628647648679330175463744145664702923737890789475077490726714127746912133642131707010186650204201626317937257943609893789736081316826964949774833027208266304783195930927462524354765026310373481505575737582576604726252664352945116246191186066748249716043137008439694458057261204408591863575184527836825052894071070073062225224923506458028433104358361215330622827746640050974772748172999248935402175126153380246062232088009510492030168220308445981688786304660484561269263828874718843982067557919691614227546253523376234798064052816459958827108082938847027257483369609381282901795517729531179979157345175597471388108623575536466901613540861289363686409691537242265000765666207052993209739670678133169523623201718364083998560029131263753635403737816385663222210901874235120776776831077458128165256010013175593602722900114092024296255400095875098099222449094093609721311301358702452322681576983662520735077073658704361728179178352967186636113488929722001209248242456196585542789175546701388475872750679707817249619705268962518268216712706539551039242412149793873147159807017559195429823511042165576497448732815190939170735579333076801432873440611009642328809209975511506338816211689764054621113450593961951338350339216596593396040229388199122574949905681468831109991135448311263899616028837987050201731289119589855936328708057888012287867509380066261318566553973915516121328144380476128408214898044151718142073234356957421408954455564515025186577495113089606049711402967582497808398934214196838540479061090032817909542577146429013195401996624553851165940626466134422028880703120933786077020496472037832952516294665150820215947081019086058029601527681604489660374858478753374870628285195574725514511314962872922301918147307610936533417043243790549509624766902502593082272882524291585364557428681507580277721765006224991394340634091053505683842490634635863475511456295753469860508714202037030548325326132700746374902089474511803156533316809287042206161855592043859360613941768)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3763491271455481050865130687687,3763488851832612105955277458649,691536854203569667852945535539870905552231,8631661474948665881910026392711994638056329869615757544839,25110662966566745363730100618352815671500295964687626022571442,34977260815278487686580,265982276867214867974409654,2535567191292615268062612573627,278638077748482352803515799546302734673801301508901417781014651952039842958793,2965745536680262848133009947031438435458239784098236810067483105316299,295012729708867590521966031,13357456921051706509758544352750778548041161930905780500912123679658708684411203112417,1018640344497888114411917430110854259659546279471280151481736236703611701210814188517552082431]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 10395878955765976337205171054140902712008488331795161733054254153795780659519993922000696000161305178582469977609881275447000117263076078453508052446489907274783220659861971922889515628083833598798466468397901514454690226736934550225480623071347414858161391890192363616603337612483597586146376196410661958994893563523563139475428903565903109107786267751131740297897578417784932072704906584967455309190441075517251608691039485048132633064220333849524311019174885142930269791438983405740057061950285426473977904689986972308337361509437674522303553944257421205228403874838012470878270374030131000542977570266960102851394853052851603017313036278572040779235632480577395268655138622233857165745033775420495666670461723790176909869055320838830983446972669943382178639657240712303252461913914849650356660877956797534268996115700761667629804156418691670405025860255304745110055386740923391100297977034369993684578260752387244228492764765585489852706007735819745574235793872599583951587996895688822585489485568954608865929945926497936530437040547312511637867794787340799377179379619424649769276872816397268727319604519809950035771857327326617893480211683827333736436160888028644410942667601502901956866205014341803291718071909440543958797142601595575987626372799834473559523393150252266648520181956928199295876082744106754831477752346368114616218964151723986351425708428574715518035754057308168550072031429665781336911652523525527173560989540324831821079563979465626338752526261786910849361427924868372366770294437857363849140640442874515831144257040622565316187842988510758085699162656232263604259357498651669548770131090202154199765664281292537916141200198844886147501251772404027549817192809912505240857355958119202389313834545889088156058944755173313916707296381690988263142654427933930729366322078913576522202486248061154362633332548615422558392286533533037686899158615416942308940384522708961992536324978844821624740545136224633640893655217621603277104814440697848703615801111370848249922359659095536616463085366575268085631083669142313258845054739865263050632033834434237415883515461299798400088384174662124959485809258350780326746760261116474258670286474019028251228082466137014682775524849493768782611981685718356000653186798706740850037980046293353964440405423982183116558980400297026249618044995664328601872952777513042053935799394072220449831011637341443384221227736550680413710320919730634656657563065622488640376524302392174502778657006012618982763911604656155819539018005063744618334175829825262515881356966759056311011936466980523301639185739613569916286071117109118975541738672512330025576150022519837473982976557402105482729430887779992346018842087131341035671567807132668071339092352940267093402375170185910204086514359222721032548102079084848972669004374794796877814427261096793356437230205043995256335948919487455310182928152)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309519841453951931620281882,18596551996449538067999,144231623334843022827551643220410388008,1822400080781674364909269044804,2535603466890064579184571403851,6277835138839203726278978996409780940882912530005119094396,127328105266316606615861139350947321381819400874054424841988134158898425568662696128564864,5174322840856977451371709639765039052998987395,288967807336604443114196612,85080409585220295445897991634620665483,2480466496671551331829003675481420630868149073800437680032728155049685,93547256452272025230042140412008119280048630714092,6277850114117916709369285306512331933640334888129493651183,10223562592826918151480454874156792,23965343789137134188634384516396732483862861682982848222732419079415942942,421298181325325192752201577503224454987572307988636777183443308319,24795396738501280452388,170156112542091316681658199807118724914,1862084285050087471287615639365,2925457010531585464070377877230340052764781363484123160690827461021586,34536232504480978456492,3733749273570877078898041573293,5397422868256819770357688302587926526751821742,10571228424747354662625285058721382733783388081,4103816282623949518489261861678327824063549363,2535567194687464722361937252277,196317139360293838384995143724412857266148492189151544890976409320548733439975,20771366446794585816978292242796527,658573469710880480682140818383477641446728945300721663]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2208084538484172268913843227873978638870680957019805247125247936704655076130497766479021963797278486638345280222336015485393917769190462139972484414040968668784061302642251793419896554634701690088756307025581510746563966951893283099375284787273712286144832713081843882096546975543056755520992750908033733436196312573050502266020034656837292218944635140869173471515776454586451859857762000267172896040375313520586937159438250102891636413422521298359471569732663764566375654880745532175619699689476555681106336001436526352021369321718308554131256126418058228583480336568231446699843928363064905132298538916928013004142914888225537817022307071111250211825379727665231690453103587143561105093435895419823336389190454328695656140511606780143346348527750561532405015383388496110614682132117238665433161000574089324444443517364119357883643901536848139315217313672182313139615436672946827381515003416390128948811265608183308476530061540262686604368285265139455369796319890631609152144968868467977946035039453225912165452748491519458089373263186803749709662047700451775285918454767421165740894936081167626064914845965667120543264694755785145929083814315164704874155176996702494275345046691963448209251598075851990708369384001751827925166783251760782948522848626539730452841291989562420930641980639835702222234332832738913555933437974348997275399748271570521462845753090785186702878063638122590566062989909039030597147836015141872770923224986661423619173333833165103816234157375833190744086827325505986590722279806677765535720654276068351369324748037721070068872121944309409576045689430289543086486357126069547901388810841148855944200484116445106486487663505584567154912900222688412387395162110123548434360263979481836739458435048897434308075887321451229966956095137963753257939325424445958524077271216943171481938425620394944092928840414042308903013067032624941877714159256425671337818200551307557645032311909291715232452401386179832088893683886046752799793984313950621530436445617440722403729056617348434598260741394723268771661080332222124809175625387553925251016459378604346252768019629841883637602203373499479735894862820355937569957470497736091550372119213242791208647542736518900939577818139118659034208451640332906486952042604392669729712869132398469544901993641318117284672406616718649680744429604703693248083645143109170630849252086220863764684254490682065403137609517407959648179220086412763139120796558506569093132837722274155174655341011870941939272928457873798455912881033853116294339058571219976649063677999096478695667535016435191447526849989163813412299207538080307550470344593916531236100922326217287561084137093114642203313855255541480720367513480762134270466951353785822516908684574555174657261159218366691628317923958491685806575864858927395656411174303571675130265004178036703312251849333623146723426308810713549391543837578142793709811162177994121518382995895069230505029321590084207574527418865205378858085290565190120)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [730409567712768916040561104438254665990005277121859598,85080409535697858171204295729114796048,32468539656637070856254,20771663601974991489778396503756871,1393962747394131663924301275388825364811850,309520136421534974927130699,691534195747578101651962115841720429695061,15254035992299359008612283017777394,19481311094466365247731,2925353337918637247675222194065500792488969058634663493569767669125375,37045277922313553990072,691534195747578101651667040046919189451224,2925353337918637247675222194049165244953591169326732336959056144388596,28272518837939591423146157445378221860717458921809543201291264850475241979,2925358275236464863263072623935743988439378616833027962998735453442559]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1281630382962570955702837896086636348966234926476564868753284515336658179253114564262519387861922442044547074019432168170487896407032718185573124045010787697294370629914954786543571007771478784166215043672701340977724721361404108488115438951367630891154901047101006199366906365210949238685087184927606938537313382003724844500795771642674535426874895839012602988264306929848815592844458316239489241674784003538191827580947598091684744865328404214332332690335570760566024306500364629495179254124678935805839057978423817733499563316263532594694543138452368238544172917799935792425829683222999263688693054285346106599805299545051851932277162343275442326359767655367043325567955018164247634101000527059239066100642688799801069804326638517692801819230435006949499526722372700300334615753389878894922637960083954901068778292350754050938739709638965140424094640126051692563623753320284753662689530119567648234340333340003958549324196757563081929478507650632316741602519767725420098671831498362891432492897153595474227724182176181558405161219759124587389630642855285964949346017495584457237540226876120779867961667699744130560767847046547114386687327986096660067167474394896362329289695335949290853692562810325435678880423945905673282486441236508094949136342500193017953350324843717163615738600388031460074080626554102134120174327800823977767662614325315756986063916860373069146624020390048617413694622801395740458020943011694521417613185937392833026394187220261574336419404714419980165859997376547122592681526138195889257291776004618629170166845681971194626756129401938955972114410470286412130418581821883635832659187837127437126555558562893042062154636418902652981628180009980039227663969092927663382833594970211469269196062338810303703399721331912927780278765586385043218190004768652252510677845576114100359915999231593712992869778430749414147802704466012863502418681278764082469382628096370980454352009968101435728937420025390901256426058947042289758835910256821766248243699816188295547966910657149601902847077276173874491227347130240352943849452958540954885181143308815248081301751542783999070863139586691672874536556248529816790886335439663188292971236739937758721000570520270828680825311769708163724743145189332390343315449682648135724877215472223659230717938528412776594229234458874045333405296744832648413553109632088081202779490805987409048347565310479931860055013348332304160892116045756027238348465578759273631314910162928363690772782667480178119875657778868488160418914770592171276704143202944034840370259152088793276431959140015603641251030886519557901945513444134187912043013183242177149830491797408978360167086130485604021823570419747737404095972266427728473570304746816463229404163081696191139511834569835641968344560331336807015190430319639520861131618387089531363028944417071253096381401763118615516314658044856814824727342689820488781074837804605630)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [287123064924724095604334960205500666390,357098796132646148397854271734517241815623922036954626576253080238,2476162995254988474420257280689,1198462580962195445604309553843,2416720115655601801582084772532,261155132878006552507339451,2416720112407803767952223392523,1698675764563283137017873007606107596838478987409067445679553402786673,93547256359714550323128355225456792172783081378713,78929295961323048859411079594142278499193861198749,1862084279737208899713297306526,2535528505666423584736448107423,20771534832029731627527569276621733,170161468306633891232992272972762731494,13915551863306432901646764811050707278858548889030681773697916088086844413,309521906732505304646243327]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 35350348885329372668060115754645921020601117827490538989707872189454706517592308079194460447044491940889124221236597716085249469010460478122975954838641962894718538307590251391836133282357209987748003630303038139589951242291252293973194881712994701645095748980905908340467716178554448179287345844544735509669259115695156611884066269120029186735959765750634179406505666600508457777386849921379914309720012767754511589635403208699757819005688911402150558934853490263342977220105766614021767868156601016938630683741015001411933309338833766664442261661284845864841947282640183069957816755775727882037418649877735807862244401209621202179061681642312492870579571296844418653695258449885815243241328201256099305257956392705593492119780670917572781931915637299019412789207605773854172408289261894124389256062263723429771217087330072821998718925610372475056563323134318661168801075208206205271131572395860409741898286673978312719433682552431448931163865244443495508095273957810889368029060750693526388228358096679628285011219217037880356618830475973576114921870373875115818159453156716642949668112197152839126260114227947235636187621213449106525578439475278371840841861794501965136999999321599120884139356302186511602018808738430064895230248269985555260143597254766493301646290993270780196332228986790360320408107840658665609579911869559519221592997994945568503393313712105328993066266338101623308287839137291403349847130916971010292651584987044676383084995312048790072092111514442502614884522362497336307319027715553011301213184751123476976481703016314153486387331357761858870563951269938562730020713603662496993078661678015911893838255825231043888646583047964980094134211107279375121536885752378966251568138247424406580307410709945139634394822447584007382993257005147534054702808516039154349404892325893016331134471252011843293865906112343547163304070000673466510827658567578677293997499013615192165435032076346196692135069833110372677597939828691030512504091040994170337264988048173504497326193028185769098375127850241792483402606783140759215893937376171983412311371724989795258791892071834774974885485372283361733822566115069136000473762979470767719981543378941870958657419046015580180038188919483600937252751724983895027991594555771894582183930756478912918803526490613903028072018299676738132556853101697440410427324004165864455514841163604246677549021306560357624566636094299946933921225366056255933492581084387162258936164187006003646475397374666487593469954831136202773561978556469730092062880210025490501054697541554265305133135905686082048965058447950231692052841716647184160593809732506332476743603986105165871525862215762873063809686772764043321339275585417515326106896315510785562968450062486814101394543827615906870784108642569406604882609901680286748357224486547061059518720917570307548900991103037328888765540768744932524477191102665144008)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [207357881416416398561752076121798345862194958264298859011529659416,2139382853850444941243904971803,309521021829408666232443943,2416697142818636353835506488360,20771534851374907582130056791610455,11419310148911515955226479741719239709822768224,3733738388515125134889763361926,696978715322243508581787191930305257690302,84415795379343029543531409423194510535,2535528504486444453575875581141,309521022099644417903318352,17525824338742845138919611322619218,2139382853850480939254598358446,2060145019929677868381021689263,199124532792829953851057107535316863960999481080222759314432349625,199125336948422059006366161577473027204148397051775388467176297952,5296747621535447992238469322179803359039736518151426921953,14025979813084211646896010105897543896524395697990917420898809296770717183]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 140909249831745422779910408212678749224756719766576771110251991822866297128319489006121688813094351467544704097889404064877527243031472495067198138337316150628388677621561536529018844898794956607469940847575568793526781595344953699600229488650181192774910324498010132001137044059717417024485296351272271857015081302275135258490809504974394294350148481125000422114728204997180676087366684730621746709526198864714946974632830915803968948124506068270196770765788595817535496896516375511493077350604958305662766301518064839675915817974488645040328713710909347520535272228314645743206578195321383039496415253924787555313171290148097479082296226067944418360101074323458793587494724485821721627500789038688253086741959304195454156420758736209806122941440263704908586500153833491594605262831201210937194265483979472659707150026574842259259776111420635698264564258765676952777152941727546425816926570041147859662803068675251725785680719614469072526874423642083949980169338635723170996915021815148127484465561161771168437586193402871686887190640029941593504533014093545300245289655444416653046474164753061358172097398386609722167328121853079402511853104713099297006004443991348014255090357394985852712209392382573615299150396186329586619792052572103714645642895997246278459190345406686426408286439322056869396740352638797809588603700495877152979933502273469482062254372027996105800890511030413421117163735289898899462847281617772286623348175833119570835622327117305106913716260868679465456872469692965593257820609994716199566922453251407867996869476212713099896979961280232117574671514184995337718862255378619375332893614905401440846161520244589148268699712216776502359394208324239684629353251006251531190642877714860677919563510858017907874258328864840895840788178746451932993656769824742963098215043199162007848802771840693503517484064445948994277010591718064318111871790789743366128262858560931738771633750464556881190734299607183804285036626875349001352760514788680809875048558764970372192008018286896644186515795032605512240455672300115124466864546699584384507095855305397598711678474280219184570397953059834522428637618531699685678107341408794516944855492603054988933609104524534281420954763184682446940003760582498957750337036158872096058998153713982719756928181294916086012147677087436874441965991896787046345118560558928015091112979693810397899505751595544689108921341566410248876902342180709827329648604255113220673252269408649962949075195595216726406048944870717038372372188479185542883307324828317223543609929338174878168078280248574085479264361859348287775839870924676732985133851269739232911442538934888925062550590526434105589151134034253707946166310552645947375573526231242571218783775339796427706243835134768240598294005447225557912507247468697475109941397632717694635161519547040597836628968049529108765277137070998796895742436436017618001273910334098)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [20284588605422479766244762825152004,170160981271278016495393566037111690779,303476393019532904718554652,2060182498991701489093278455325,33503214829785167582752,20771663611645807696890254180505121,34536322565478410049090,170161143213603510025399855116448650849,28558890605644399850649522949904001,2256025020022308386942925522150007090874186831487970989853,79292039670351588735838439290981634215997428520749,696978715159736631650144885105955170801454,268409573888073338362648371,454574999820965605759801168,2771027330103138146648271595375558259103562326337405736785,1608230006081292856211938206059573016279329227837561843771232803569548351496410978,14442541524448822082642351305316197,213351479155282400882202658588556285805,9244779440161534910760419624682398889352559214151657871218,769327164731489900754506882359928206101093369373153150,11463922540972390140964912866163382660772059011,6302358065398380747788847981462787703861675893425423013779,7242982958846726491276441501134768258313858045797378669338465590256520127148520194931017828947967]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 15275352526958163483693166317612378670791350522882674112442729202355370547602216590078575061626718302749946660506298616348167041860644134522572228119869538883772082004145791848398454900192630890175129089242951326502341468777437951222342468275201473808909741429901061135232203193892735069380487508933008988851877776121006224635188779923175816870901429304272498334637249226682888941640403549702102590045099444341135123656573192301321898101515575609797580298460454235364305898301591959866291527918834843880584902067013034747785906515713324075123030316586289545214155779095454528455362478010250252820682436349293960629694304398603555981944365049792594033313874941504835045065647730000929130130476594575743710739734694244203186070482991892571281509715580150443775041647960178616775998593143389446039175609489041015354979399306984580882573508175749486910880319950946653076966519669429345852908020269972259197890104487517360903842441892431662832060915537589811343670180393963253803109984277517280387898116088080934395341916845064756336253637604726025685670122949379504098923318739062334352842546154148346357690080198997572415796406454038754717733506605278059709738139600798471391913473002382354553868561501289541801085456670988030734449897644723945343683037189489722094598415827361664349758688620883052415120468695640786781069357375765503396511849827978035144400976043738328821595490835663444136577908178434015058517341008370123648823207231369851830345448091771079312788227076993877030767495456206753693518336776517729685433303451667999307418129592244283226405061253092315541179356225850774599938134438886875094447095624145214951121292542355013998349144729769274297793120980121979915285175993045096991418978395446289823973779151110129338558082971826489190543539336680944559268242928592354895245919470855087301770966228411334934031712792703265987896217592589456963030735096959271495157765348030874616120847936560777540510407438320187142718556138709044105921144040352183950340092315584043339047893789639286073656318882353518188927905646687277296414562522312618393110953135121649820902623313291977131001475221845891260547897298804257763803517161317426818414114595809090011819848827822351966736549259719836074607734364925737520165200329848223297662947516150717442817188249087891162102808644165405252513760567868820534818898839525743603901678349691996459359851878973252657334018110767597613972735379455326816293989022430113874790611351300804452353439902922936179546056582745275353446572233983951614389706391660285043635733575516834513128885700095537304563690446303649679175799897934906161129122053964390467936631897345486474279478514387011239097171387054175822009356241341054551600204363211971938769399909404641224862615737087840297392585823311926504321078409435595452431129138572998328278937816266567317087914256600459695031023112751445799789279099538598271608374028137934433086392681295305310233384833)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [309521022117447692461955078,2256013046670055312426354997651497950265290174080156588047,215210639214477000028674064,215210639214476992512382993,280501931785632422989289538,28041284905011002595413,5575845144788105459124091946769296540402571445,309521022117658816411424950,85080896432364544363243069945636608265,309520136673969663410493716,116930033214322419607451976279376686899348718508351,233961733647573330970902385238375160158,28041825482103433353569,2535603468218554270909085997431,2535603468216824822681478060408,1608233626792653833289359179951874112588050629850003885626802183628051816185747852,2925318782322835416646679753256585803901199652005767870288680651741610,31878207810898504997297,13363129082706807786177521840119110483125438376894212052640471563333163492,560003725054974579286402637378782157349317325462961488053841196486320338742340830228642616008809063537151]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 452045899673909527998574735155440371069153586862244632980865218349360076268936607783011188076137052786900776127242039998949830878023617833865180249689697413703326518292656021601556923987709955571689628856719410163207436509193534206151779687981164222920433239666950770244286325144614458636655664272554328904545479746453360784297894547438223294222226990082658384573699391787190124135156958880962961926754714401365178097707677331256561883183014976184800100194158489562855012912163677051568857351388846182097725827970274896047937671482594775857071384070401045415954399600142588704897383103279978913872810083641894224204807534723148300198497200393998639770924226145253447758268801232008717455119703315458508867548368397544215591766375568882251609770660108163849067355842093921160892031730427124340630743108176332643286471019087959461174606017883012460577079936383410248162630389249440565095635025302653701333241436012753359855315312607109105590103186745611525305947819410537148681836984153901724183246238386311968015944668474789185550225919078703253418916719932027995578502526285202822830472683050587160857387573001659927220591689984983771095678732288678907761234292745518119810715498333674112683821160083381226365530633911616289488169158700637302438069860025465391627878822483024733885254751730863485245831993878414143535839079342133183196639612796186593771165753867492458962507459299000021022465847875023003189909229201573291213101182983678157287487326472951273700313465180368045138351729782823449941947843414162158331174781685149154103823629680712229858876148779874084056716544183493527900097652363308713306946435609025295032979334338096210434920151620385046793834949571683836446740185923918898496493292714390668884782690004887260889993028837324722546994592498447866733103134630131346046141261812303314787139181687803827514564941991474057587765456336377737201991739687290886116231131344641196048058304163842526701170324009216845962915696255598596337853262735092009172854816817417096232738892276943588605910970128496475136092737302464371573167595937297453105693236762856741835852499456954301352207746181211150140442820749869746302670103968859597112269774351428000344288308334672366690944337556938413521787811133534122663453723050227221111994659498377817981214897182393047358672115475778792756677474959789784929445104155010578622726345479747171434358929460323028594337295954924643602315994936047095270118944297727583190544981304417718880607987721842371426068365499322794942319561339362028432675652938233135254030992146905206142728728267415983476868661843207618306832059009661273364058110392760579110327275131943118150304845955383623437285398091216427231552384865239125846359088294341806846656330712104472215952643818859484739688568864929684884930862448578460768685850935439538090573067038876824121148177053146883946318140358290186273276182766917057594658055156730011944318401647212)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [265995560090341356329392652,261146278008532001342773775,309521021829217316310243865,2535562346144171509243148294685,2297877862733449157974850951784,2139341745502133229442694798031,1434212590959903433471934520956084987828656425176882045912273199418277638774489525531137432305,164568936990998925308616314955875811569482160115756088938939702038,838177044918550883725201525376507799092232600408447839,13805123929986913507612396261118223000761733046112289333815504564912544659,766334735400812271697976843035359838875975578985388955,85080409565402373894641550811883789213,13363290835798364659508584632570999845587728163850182534234725294755175419,46381420646223818261292978276815217556968726788631019730533497828832336895]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 351920726497201488910217479866261517447013606908770097322007611001468176891450669740668726858074583463026527389462322839004588242077271366012366315994346147942224519329357781870188289395013502142424556216805923990346078952167476116272621901394334864836814706950180984282291839398889407807123413579796682916288637709973808742474727972729232237845833606902630457977102902802609454784925975641617397777600571650575632970282738587101746134728153053627316683433074786729635850699131262006411768911513536542762852829695252742334834488661240445137231446835774047604347558518216586856372854666506404266579495449232468677888502078096944637448471032296919594098076719381479003980809503139795977773692727469261552593540168084728519660262266803287311032272689671607147827301387146287801541855749916742186300803419877121288589094044678739390100388709818960487636357558984521751411796669984013011408277432840156652985250442348003894474439412454896161926881161072713295318987927346786707299099118262579533193454471020458507589378293210000289090966940190701172942578053499106714375523958361641118973515037159786001285416807097011477431454456265285568081845459925925652671530851864740672253101466065757195029314378849691154662165694466076703659497078721466437082097633577603685661186654442666452504515952650718149411311115270528741376576459559546896021766018904379420105567126120339763421819373524896911685716205601616283527556830663425114171882967354959453286376012395218669448320022152460878935891656441758956463174784885714665320907403923484724801070568310542941280664222753996194223608614213675493198369859408685827173780863954988550290016997476877933890169412463378548547409634092497259557706732099086023864168022243808503965031239296837453851249442667096639662661042083830690131733699192406649428036977628469068977211129238985093359462511678782031205821423741365156014590310327984345761935817572260318707443843108100921268299061415731096501607950846750981152479207608172806745369921302443888094677984902767798140655172756050118678620628520331274667768046084752695610264968661550232987644431066166450191397575549129723313934893222671846464774337074050794221268916062698538345173586529546831636679435471970223460651544006631921082888542480296294231166102153339871777398603205402662919514243656343301008254173965227715959763063425471553083920164851197672018773159549724640920882028635339121265600338658682464435111913844080375077997012768782949638175900708400523058683391747133887909445701647132772807254789241094049562281016746035477690394331515534911076757294232638785758661180980646996047448145575649964999501887931217820196033610610957104705459060605300720116387199871075962654206154267867112825368533867626486323498123280696458245831686513822903579458008322886294263364592303987734535452024410242122306195206145813352546167964864514090900090225443544952357340)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [199124532694744252193870667789580172174119613294061266069260491894,14026033739559564079374721951539560880537794742935173718760221539230440586,27586226269960476249261733025832171,236630168396481928782963299904695983392,157986918761714101139996438225646409549551216653221769485545266466,5122595573309545590063095357078249637565251490839465366995208602279285,13915430543547033227448584273649704180568453670976858381082926423982104002,13915605816111465189309032321269367185622555638696898584346765109942967786,2535603468216824800691245506028,2256013046670055312426354997651497950265290174080156589549,2771027330103138146648271595375558259103562326337405738478,35557648372566340411780854028903475163867474042529301123194351,35557795492138263537111256430218081593549101441485030749003248,4103663826154034421427094035245129537986092529,37966167320638667568065797357082066964404646758887962970578418,18481356964022750305852781424988186450475996560144555040988659,18481356964022750305836445877047130665787644063609478890020340,37966167320638667568065799351167508987815863598790125333929464,35556250736633070721142031216414714081892013752449869678009849,37966952042165402385115779157555670845038573041035518182579709,35555760254250182154752854218570323060621342250181782216793598,4634541909257649849617406903940682002490801604108394847743]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 51128320114250166325024957533114519036605261434365661691913414176616441073931230473874076598431126079640833300658439055299278059257013381890309462422823724971609999100453808713202645662013359305161617173972677160131532919868290216070654015259973459289374993178056187134299290124224193731207427838484472642209137452339338358549823775061816650430715736381463339723709760802860642381225755429972718146457782938518950377593620775092511408427631189426181042972385865792880082892566688372793565862955222885078669339969177734741473720335841124472317598210882662343648113957188470375945671795765037190089725266984191696265778924056083245553353758555749162481644770310759457115238738421123647036902178239175912653232112783079954394912320763401629899132384096082314893636038343611253780793119005311784136019117905749493746704605273798689117703021043125639324340090372021773149834807915654902460825024997988203713035443767948273840419466258102817036293459301587885348827170643739205854037369215783820113997638253645712310431191118502420094864745904296864293304188622647274156070511962482219923393312262852997399294165890115331996583178237846238698043650506617961830641351186238374003418158377731430247092150841620207960715615943348118946608212987995980522623283596369345146961871155161798932616311879331029344707380457891606566851971216182955143485607056825468357329873207832290937804781436811992610446175654906861784575828049789766354395060992732278350627316684266285989397449841883167553760989440506834213212632989951174362405502173474308733820445818775655812000348308230239056767944682598842332052452343398531916006854613556733693620188697040600469363059905257658907365450372675801592324562382453618933446350445852377043597909354075628426687468204896621756118660428222860063369830831307825315507124748093059352537581839706540552536414633613953001114392329231227758927762587287225161392354972916109881429165297585065623550166680900048872150028959648761503778563225188401752717151320741554161506171588067262728269929150472544157266161430298051576658352045482335035739112350149746747872881129284368002311541963784667239343298929586842148727091014832618581149544507801266543234432866797651151918309432200418379750110982401166465975125664521351769226595776867845773631812575802168207167735715750982458473287705238506149945608317254589010903918486774581140987744658460334416730303037172027072957930476524279552916687351990331018191983449153977413339127635620507110067636204366064480950519660951096217862018797155526968920197986024300820022401599548729948683372885521401534708646796725892416041032163503631610083955043715338478931702366675268199899738452026253164620518014971883316745656891794049994505436263998611048002191040113585077674845028664633044920298714735772176628140405668706404096459403070099280878243056117275480374840264220089724)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3163444974383788396994888906772314207873873464555838266880,2972677039846907393,31879288692395890236931,5395012901552255146586024935576948300530058513870398021124,28927161102461859159557,3289501857780220803201178378566306157271922895390463832538415326715398,31879504871771583700487,34241048387993196060168,5394794401211467627276141811879717885353487873331492937225,14758908595999746711055,36012007788691680157200,292930747850313065131222577657679057840195881893520103385455812113,37783183533699854130706,295006827147074182463675924,3723874771755891354516119674389,454574852319145377717313046,20983681632855662235371114061923013104744547702705928611966612481971215899,411052636774753270959332892,28272518989348911035119306330050192658720033163508199755441854780763692576,265981981647278481251655206,302267466641313578116734503,297431761831604795537120808,411049685295701477432811049,265991426614281858456247850,261150114426746624975330859,253896560373899528607063596,2480604727492164257284023210917828861822771978774557044009686352158253,3451162807508900648079916353887488699809842917139842970485680859668014,411402656064056803900597124956786777529105400358823151401171312175,309521315283707463119887920,222465965307826231103479345,3723985993964926137249604329010,3723985993964836027870440349235,3367348036162075268630511246900,2771027330103138146648271595375558259103562326337405738549,2416732202847041974098887892534,3723985993964836091648558128695,2535603467923406563660082732600,1257898213499540007081870253625,19960030464274294592935707227741754,3763488853161210035830299450939,3723878398533908750318340202044,3723985993964836065257055870525,3486192700884326153643471724095,3367459261469784698387616652864,28559781940611000341638938524409409,23123214749892437849155330336513602,28558890586300848794992708804435523,30911660032861337989466492813598276,1916577303656969405683439996322878686453317,20771604146999492466574563649805894,38873021591048567799452243912483736931776157070143322155759218049746886215,35049202246809978369700637818117704,26043852017422370708912691553787465,231604498887553668054203896691911824242769996824453074879002517954387417390666,10385792185695836846416494389255755,16770857370669050137290785313487732704216407628,85080734133484514815455886989712055885,148219307371725046228104183661603020366,236627572248052661368698637317915696719,80427462394501091991190860925938228816,249922448552422044208484159472370605649,2047282288028295518681825068084712668159570,15879306736797751089067906475286580788673011283,11419310151569972006240404144317350303599648340,28271710039540381059610272008006246475835998224921374530247009988763868790,3289422874163997592122680106117910714147867406382104914650571076951706,3763488851832684163550658059931,3891376191272148636,278120000797127632466595705095820154392732250865330650217967935134,32468593693245193641632,32765308862096431931042,37780733498543997509284,303472260372298475667938982,285339111073832814094212776,411420332382543652793628086539802530317733144591754762122359627434,261155133040171328833478316,222464193483615634893594286,1743171918268436964593495236272,199944919295821995597658088463291046013594490781943511339077613698848133635762,2535582907033158461037272194740,1267796893830773849479407361718,186766919199930102154062224684907028151,252565327623696039121585752332205448889,9817855000187427831535869195476667,10385792185696870026214208710008509,85080409377235487480055438725952233151,61151384498883296907039192653349936833,2535598632218290407786259177154,34805872744225563285568462200528586,295005056259649692946292524,27666464563740175296339029747851053,2060145022143088970226807103355,2436544082131896858645331500925,22717170333582096533880294559309698,28558900509164714133658722028543917,18481258878321093119396700140761071208573552398102604078800814,309521317301386068491067311,26946116418575456012926546021662142652431329601849937907801455540857888688,295005647204031172940554163,3451185854617733360541469314625703788210421399929421227628155927682996,2535528504485291532071268736949,22499486808170313064815849479303817457248108030749398889029560,2535528504485832034396907986873,20771604154251276929176833787715517,223678138060719571755392959,1344958095141238919487567035523473047609282,696981371668339543485387276937086194048990,231597541765474777658420470581952296213561286146228444979208479354773517524967,199125336948481923940397495899113946654796080756356428056752676844,941271192896127009229726614759512209143729951283484405985850819649558179312197615,696981374021416007636771961585315529678833,282920816586862700989276146,10883972486082852686502793218097122847910486014,2297877871589615838565232828415]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 8128323332335280101013636072706930581435267241818202249845405938726880732319255272071800837496400177693455893832575560502956611636033826823651148598104590321642863118044853376082247347222576019954342081082310830140726627128387711668487771862012958129523915238650208290195670685864596476591351286972882709303740099999980192035651272329473814678249269325591641036558633078757476733054715999614073645358507160033548577079397602305398314167179483069311595542529211287838900263028585760556209472905601343707126587359252085652606749502817817297081605209315226418279147323421888747366446216418286710502786541243923889589296957783860243143035944212986518832614235903073035722345379898671372124250607973776389842936538256264183412019925602226426640142345474630724656928683010520954589230679322267012575969283192171190416901375625870717082109406836119874947940185625630851672984713000975091351319752035105931624733697205883717478488254979189105765766649316857029433154738498784889569297026796685328542070114142593075715276651432930788186663801830136017341952788026942129006423255205581931042085021460755216760483392767766270823131454560594077690478995374522866437767808975832807755781388113130291818451400475932890276396311700201190162583570699112542439818197489112645176084960363037860625778916897783127758559154291781798198753684817929902133850141346862225921044539356917687093246009845883774782307349073884227633797547116308930116785053729682034559547014964751070213420189969810004299866534809363091259273881570520294870626865085534047444264304335462629247236333803758163610495173781908357516522837884482956560178443887277463819908952269737547025570754029680754277718937118524030149040768091129076065450729527365788582373999257829606558759716834142943096260868387682945278484935863815397620182827092767761231279122847009180029443155968512344377519538509869605192681436332755783835922303059647171480710126537148150790701167657488765265938276248060935156441118625223769039681359592076473746840423303942641755198379031560842620874856407392569386325002975275449834508580473712515387958457408759101643439183266721372952941442541796139036291096050168409200269192160248570584341859436053812711027552692845625318705326079359545833183053278386874945271955452201661926550742115757912091690234508362898229929428505231086761395125414884444558371245248955357671869244284954742066132307611918821766821532435841888005754165235122540956358665321426965674211750676309418632101493370894700435979745564412921702148648922597104521983222924604130782537711438577425076471306098356545554272541124890266198071180258921875448405693576253834923843857931874903976869393355264421499157782156147865050809475413475990012809939788706275547608262120551036767484818770355088897680051068310816814334500405531008924157723088428201884945123779810624863888210747005545283703219766590912822871600000176680380158796067180927489513878876805269704106706921752441392108315852934971968047020947270325551676435719038595383070169375095044760128961833417934671891257713313732115129623492842507954757210395514853021639389980634813577081882383786673883282926153647236655181567641106880630569111731021022440269530740493216542486881948593087035468399831623070446220726111626400481996670325259931907195166)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2139407028233919880201621889072,294999743326995349807456306,2476167837747515523350016712794,162183340676215143111669282402397380711,26946412971402758408998840054348101507346027400042989945180844200286380164,83086567383558109981278849196071117051,3451080531076321536966454465161066260873112849725580530391514763124991,84416120086069619604328332739973505282,33832327020620519832999479015530757,7710893590493613948447073526616692524082702213959912401541766079817475976230030696765,19797127383665200780981899996651838,421298181325325191290610726300497506259541867763778021522498019690,33945450215193973842283,184314992267337672548746819566971352376831143500595028061386596758,49016220539518797602840351786334990237672444576643519497003425,5575850611240753618784298112829738450492481961,309512755958428471849017777,231596658072323170115189787332825812803434056342973893051716445512163448480255]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 80147549982145300479020346657269444328109995745225435313942980145901426161301583043937002857459078878696405948627578650141334554478751353995978042703725872100596569400621748696278503424318213377926998202485154472986011156257128294546229325415489407549150299071953119950878902923628784308400541015265383154631130068868207812357763947997662685244237550764247705900762399821391435840113152326962814091770922127980418698992444784138738930748295117180333454787997938653662186009549554821834704622506866910495553483342087573705941523054130516508660362016219981628435057260575086997755100761750359912244236686828234063552726045488587555221088946969574927125273395321725595205499721727108408828590714330060984767302974858936622493777778804760728584716068350356634509813083016865544874817058228574428336710428230519918457811165927305542196669465115598410934855729891841291203453212005843463005345740006901424377440846026182928635082307550884915577819862497233919995495612916761857954033780039186519427848615377561222099601957649203955002916440644413777790949357148158540861279992779325384745243534419518354202868667668155442906377510502865736387298004258937837169316062056418591758918018336659810695133374959723699654513664229326484639691628443895228135266694036066384138860435598956806638511932110489255398067585071072898784001729776831521203778270913590153630729146351812236569074036626058191759809947727186248904331311035377831669613081473992264503302083194698829750756559755246239594049299893435454417314071756388389526131914734452875581266715756540760030797426389984384836707593250346861595105990795802394616488999649063072413525910290509723285520994482636966596288129944916512026617654375321654471982682349741043295779523614561016642243388001435330734748873052669888225265963293509119923659677026669404727718259376644582169512707636244270896233889979215936623193433356476654592688740699737891747255085052138218592469534807897932615204505302993456176561125295969326309100035887228945291171118298260427229760358065254372366194988846032241333534349948441313192412668721767648995295922619222860706456724440222641593393383547971995654244074518797715910770074320728489919432716647354691365765461193724813207838387683837228770189253631010515499246604597870103358108379209367733386276051667624550570500533179042202256644029308619700770372293574818482454102390609826860547440155246106060123821698590877306750490863641455578975449952480895298986922238957449433753829346228190798121291827447195674270084428593034924111819372176095875644666453064788878444889813270666583870825565119778966184308630396492352409662032204201378921743837114589062476413152672793796598629130468568725889435324505178042402614804889691415248967231853105261934176721066699720061405123220946527209898154671141434997757238132515952353440719158528175398498721942891456909210794497520658481798631984176819168365540413)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [295010370146974807775404550,406475182105233954713832303992750408920057226328445283756285518344,84416120086069619604310258960319701527,9679214949694722147363090755812320948532142624,1617748203322730858399659192696792449311750548758825077595213434085993,151403293692470719638287459279060952426474965226933128902826418874,1832367668261582994059498644313,151403293594385017981234840338734076308805669475762617663365735337,157986919350198375874267312646053744297107369650457750247808852984,46773628196183520453805372608677994747825241089018,525619979150332,5321207685985932506236883348279555496895804456934339896319]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 68815615298690689754229695087189991273110026089960318215933690962484343246512078420613499219493572080960041317359413133937221292071617635565039529032750950939652055155207083942419332665032105659472833921109110050634110679163762638124897752170353582613316201232878967136354807058098382168768324828728634472078888502001981860180111267486181265727225090493482154688163754515703077350582610232296680827582503984414011154310623977756250096659189077737347964254173425482036474393546757316593019675924288950488332934016756989664923818419565118329018703366011616207906047003670648062375998687260919849801188103406215780648437415648911307148901671644449900084893310718833469961009233104580999448481120481731835410534702338306482000156072012880697078260493838885184822350321678267896864828178698005434976802450765793615470320653871399520173771024726436288220215369178864175619054230055662761492416023107301436781498396960120510007948745158262366666309185882359425846605423557589379147666389663088124353475793781349497421477748370715916957524347653762439975179373665138677773857309166861385707920442588223132218440531015913092569283183660213061672150362619236328578017384393707776430870486631596559428209054194306668422284873871751147896815140323538356495697913194989272102504858386562531483162202208424745097654457906147428298936407219342675990499509776391033574089181676026135076334056192757164956952512528379650818242611820246276558635708275179603010461746955844711849295304022229121050399705001076518861888307626470984577232144291456807674838724569288369121063579353237209741758801288418385377148324154467196905931348816776502135104426241232192739199310424846120851493263579719188364444544230054912990200986210449815722893389418468278277676181642818886691413625943531076238203247565766315453729258300064658392089663277698178758188013649602294712048885358225616291567125654763933236212111569023466886538259120601680171134570431167972165027625168025323740098813075776843884744908868902515618600344802673136846472997448820137655690211390155345525364465017760735479847916529501111192227703118588468679730896381983594375453698202583494043535940857479929793983133105133466852927735512994201453977665691967583247082331563776627233091363816083636747287408210190923804189743772783178109554262603901497512571773840563172070037322311081243298723697905894481471858872755616348321545592193999967347805230575277793756522540281094386076973966098164173814518302018025994212809878711714680558500403335659720003380866400155268895394636868873790554335518523594653964647624251468940945291803011354984340168875192984000637449636969077983219636296200665423591949763009832816963982558370797376472548762537793501494605421677219503049920507666600596776450917273947559533518618369573527727289707166724819822968062700539671096648447049405540237986818108535611628455325755685489969499309657)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [20771663611648759716404789316117514,4129879201086446822857483117644,18481847362595827390271120548095818764726549634083366342386870,19437474705775432067700698833590257641465975928847410914961805263495390393,288967807390610255246845151,261155132878085723250517305,3763491271455138766296455210304,10571250204810975675878742802990241647868667206,1725587985973890221229194511554689866336179542406564916951312333432171,1698674119058725815811830852636925039487964101152887529057490861188468,28640030157249989430477396732700024,211704942135725296040028586753296835306699862739811011638997872521273967797631,919034585873324001848921861747278905714785740166859626511493498979415217091798408,302259497341694917129954700,23123214749892438353622262155470225,1725642293248564975935051589934581582096913081517841303326577761084849,115805452312472426075357575987530372962807982594083725120353117256843480425955,315253630729884548435183949602781913135611547079616134872815146993487791117048443100097882191528624834556269208954367]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 73388517636028707288089442822850738262237832753094835627913113841744371851303871660851501462536885538840375755571886927910919788918801869325099224863410078069701039617124467851441698201314741179341399204384632869606832614712467940267971833777140241171563259755162067089259355405273061722680877517052169461634545046816693479420356396264456018759673741524044097370998136282782931118957073467951339690644462438704862578813368964107542413545526517791904195792768285597781192200247361787756168342773560093996118666851749511446665412476111692480788492674519868989196972662867871357222072352341117216448241553598524275626091732314293021902008615008787572465203619608800833798906241344384447167833933131170452146295076467405530731901257143687136413729712866514255177370769561657618414024605370672892654181305345360176833654057866095829584962227598223206576809190166293209182637810937527097108413157065610737089194459721097543948539097363838320314211600697918989592934692639967713939667137319905527589282658569639391209211758232434275830060334476691551257903720955898857224831469677938630692970218110556535887822777988932144465815994497849679651784509414524000066594849566416998504900108577030146882094151126308296583995792587236281356331839916034182970644492844071870887159852840153124653934013160997842937281237406530488662539066671908912435299517514580781464100290664668336350885549662710923704465189871714247168096704888066263935610403023222244748216376593665037866565224562842634218917774588430848426895088010634551913172662372586252908550274349104962478230780370814145926622608080431308511139800719482961875668624543481703018707342041576634221340714627435211016040523411931626087407219298720453061880859376452358323818457900716628990431102954089610441878261565548197634038707563282292481160839564762459071746079085733502332014027091236728325520739484684026685897990451844958377390477545465366630722337123513507827372159588533327645524972799029335624594786923741151076658956459453213999084526539286126987633643717830685457006944658292582167938229714501223194478042155105533449170446730456079094167604138587334614484331476002176258318523037710342144443777599254171770725750150830579125549152299314791094346733518314550415135218189369028659038156577337754401072990011695825076638625145440366248788279553182191730152479171559618348638155813869700111824617289053168398554669389169546370954881928305789328514850580727415416362066354384835890364235225986386056476750376986358501628576253186333884259158351025909554004162459913454256626559436664593569788723861668981112132819995757840309118831777148424869362626248244609996666512935013476710866574753700945672765796043967082038209801282760302322199633663609518144464908859936424047808029923512538377566261551571293546513491485129447885128816677162171290409056607000262338119969059428684561553613581056799950256640698907495020)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [309521022099574049157309965,309513936550057976763147881,25713264721190514463983819832050525715651966304713573602322160,2535569610030743232707168855793,220742916984809592150994800369646150125369603693138409267594235362623248295722,18481258878321093253217505550171012996492040467053028129007492,19285512544154553361815971462685875305563154329582402261116906,18481356964022750305836445877047130665787791637564267589691391]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2137629347597383366250958728740607578838032533997225098422479637828848895732854362846440730758789421141698492534796371730386598959656234795510272298850356616106537010030470653326825242556890638518102559921432986289744636568068988841898753844923065623843356276069549459071432159703434118074247353638435138562621098945085576313275217416879421686914477725848072801980348226805930050878588279771888579235558343554550494132414403943828669899158033890639512653610344241619328189976758626259447554963178450998828435014112656768962429459216280444862155565052855116421101450192681581829047140311779090381180282351307880090617686476860785017593722181619496203090001821415828955692183965105773958899294816493594202338964795367117696416225648719171783170966751359168046280254275013850530744238218407214365997929301822583393835581090785298045567465792867937507691753991233144719772146497364207973614021768353641969655958579596524805725036266967622906766223108920443790427357888292370865880365936673254797717679907108998461616701994611425133499868501342032932296655603004377116548468794038956180774175768513013837971130704278797997443051902661406651135622587935754129192802413593344534745428061859724307834568796825534581566296170379368342207024113097733538914379702242334341515529083999443442493667540037674809228081412087908063074544067007615026833433735948897237257362939413517291573311205827858387992084604923347079769093086109545562052640778145899134567367305214102040330100735054179372277212548424878372360729132050174813962002480941558092546534665006451899591710030351949456809697557825422728678828988098761112815852156733851391637909789213889375972040112763481617040535419891052891198019113009969682394841297817203784116644238441280069903600680864392580214165055096790990757124825588419078893810012142458902555058319429957963896958397466118985552515429093700968524804825227665945855740162146300325392510554974802574947925253991414556648621260971656141144710209215702082637897349247209768756701516198848928247147029514990140680269235733002926930081191614364856776087588877345122124002373155082298172448876756931186324863085845048895826570739385146452446402034052699307314673036912264593800996819985152694742389527437027098536150822484019166540343390650480833103138645974751740467938336225854595795094630420933118817520699238370894164637913492850509559263753207570867387600289268673805888864227273474108090766853857035925517488782806977242656556679579578696501960896216985114088272606561770034386029172470949677621903262842678510456126406313866062122901982632618270967593123091673880616431236535035327050594289496924799250938210793694527914979354576305730126846617117232021113892727794153039422021483630221936095821112913473917959513174566214582040402390445228149285613190896470122923201340068683244455360463196032369608672937682475193897370821123025)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2256013046670055312426354591924075296718404188888237500424,207352859735087952324206081273789402610282862059254311779565987903,227305209928726561501767776,19285512556127905614890488033616051710084036974177394769684718,2139382853850444941245515852029,2198811229291168968606778943801,421274277337195313537035840835300082041724608625023085036041562432,295005056475738919154772370,10304702164988674459927425531799956,227305210361142496621652429,2480520805754717956301884985112745262969924971822858195493073099057615,93907056016448662793884005374365296480387229936083,13805123956314986522837394592784169667415627185293277423192241842977925631]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2018017730164504541618762674360561267014251311428392548263187532607070440619035411866052064707099928996897624024671787980826874575526862084948720907641166236595598940147756513068113043201295917035228448058238227341413194272045451001937835726962510726702652114675254498291066281343049735687991380292890316794034411749854369456913642651697332667236742159495683393578561258879015500551411132126649491575381071858858564797098193561170363097087844564165226825068959905829649157718042908848981162028358901756912426372936240527135906208763910645636714402117281554875531186000062583144522844418824894624669758096546277205307426942582647993047947456144168969517824682540535451827259075854422210106696981421030379326146197355914609310440344161159696340883003576099422155750474152293091696241221567342715012963802168296782332812566705422388403404564029913483701387390988547938652330139781072399819628332297853794620799482184048252810296515003722116689498848266423551176483941615377137224196784948274336390679016071230194035328192660097504992735966455807820189962645243155256424744368324987128154176985004694962744488958392768192097831729061461333950230125508020732559622022348359304141925191021769445049340797292884662034502244373084223068263486056864899929578129069759301804475868825042479684445098206077608958079819679218256570729442584276193003954171741418062702384645046170242541248757535062553823023864514167331257007489309017926508358928921442636969591755015956889413500662420099269159317970307294169263125107069589759600843332681334691925125090679443852456814588625173488023370042317993366350712132796248128149712623771049224480142977013579504074054901412245088704128245324441584695724214116363740255080339832647753484980021690254356107614056189957449293012524696979734667329542434085595238387795031394679706358465201585682427719322888879263237531104223662412322761839979168722089610802092479858118367015085439251861541386186460771632837956950961246209161512919296400537459255266889080140200319405909008991550105914729415633367203970168221952901017188259744993289106464312747825570844621043747443687266606106997507975852890036689820746463155353783555326127024592170004286532022078780565950218894051483891956617636847804499521818451236731808511983459276713606372588425807061079561359902016222071336337472495489659554270535974489568808315180785950149139713509553546609913845450374062676797677453236756506652045246371074384392065412791946036281678097712336568870047079936913278492253294973753463445190996642987434093799532024691846301866577869841268939589152654114264198236126366419063902812804374110514850572604799516033752797203793333062094743066419416568886990167959781300761910407307965712961735298510504686999710862468617582620069813076861276055522300381488995193649284161988476296903517583839043437444313026256864097653011130399032746)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [36012007784290412423817,1176154114070726064132913324680281995111120,2256025020022308386942925522100479817601048783880746068803,2480514218714807343031478819241167024624702656056463790709389054602068,113091575234452801079354994984418457406603047059201129790890417194007100025705,2297877871588480788506247719813,261158969836807070031833991,20320426440742650086575165949863079103955436902044160682204792931249187788,2436534405707068896059181263822,19797771156017879625717491373468628,2198845085706867772596064840664,20320372473128880055806920823466008889997932612967035014400712167242755036,2270526135761755632660531070170253995207650,253896265442083553451731939,23965343830274748710214659722090415621954494735110589730218798277917567995,194653733985641593872083964,49017054432633466320571268086411718606165408905607399305407487]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 996214219708970437280212440522581927303404795675656777782546635565451739219954759640375144102470716215014384017486121391674637141534307481727075150848744401483086491774725503512080618390793420427837582330934321557051987701944612640946702556581413402847165147096294400712084270867233849822377909489630177595512667681876964186349538520887127678943071966125563897532634934674723088613545421560742762984044284360918631092851264308764201041808484718496506515766663285184774931721144218009750921928127696757818932580743736109692012335843594170525983073645413101698077814725952004787011569996624925595956391784412894807539473010621914089523443686119446792909761657103729996129073315518618787707170069789897622755621101596467357435164247037688836748126113344584794369996955154344334046590214506261616541561184589266276358482974976767601116061705484590244233416428870425576205244364282059663727058253925707899347174001976220220946241287663125572301572624048105268617465626073918133992613145303112467317542390078147400760950944492735953826479135134234835818997196265232731740549650330080946518605913338622867837301453393771987474354066000046370928206070897077846220458413010468782837936365876092282094063402439234265734763952765542509823684440193752325082081689276662463106793025034490060086757938886417351157498908424803499257584820251990967445561059657692686693565747039632386746933322391394500672614220718795257338055985338746769981821989165463654791460530577032780571151696547059825342022854937935915873855697919011574248159471977264134127381544494332198632460521976134094828207958763374752831875203387020671267074086263089053560918800249384141850363502664393688461327201624715493064860945892733752503690492722363003813062761407557580822037617725211384943276159351538967607482904701520457157264817748398431647279016606168729356406685265755523584598043344812504088036739799805472036310787606676325134547970792009928846601701411195820520918554016681277529836523828244401920807919760345591848183751085448388177731725510612395766368482522353471506348930321577639402943906828474021721133055435945888738980982808829825219676333355685050936295645773996454142527127395420687072737990747579000368330023011865034789400031506828894532071062539110135012261179100216515637825662608393298404390778628479389698885423000116859958774606228094677186965651181754129769491513410497349015742351818976345803040613251502573363811471881000241221834986268027950855107276717808589770509361368961113775511565209467809993356520070111625296692394440879944085852781272782386357393590567807362864253502791232220082842776095905957760100729415525182773109413572772885636206998713852936212781873604548701989352536999050803530695378259616684724883389183166560390854541339652677150317841972382380815439077306709047238881892804743187982493229945871546783357100683962194163285410242922186437931460213343059074028182808775342509510315195584271327264)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [664560880647328664751409592097961353279272134013381634,51427363371383963800421232875479525411967465950562290834041859,43794064148685757727886219450136389620883598299103539628043268,2198847497065253061516075756604,1608234531528765461403076317084207821881913276472788867444579229295574151680388199,2139382852078620761446905834612,115806115271080438360263921477501860604542851281247070983021657385351395044490,19797771156013747356886596829605034,36962542204716110309385646263861541128572002479890604893826227,1465886647651482605460778872055,178940502578043981342207336,2416712839667407464418580917612,2198811232538048215144958815597,1802643815333760995982570384796,1725635711230654456170424710688730829483976249080775978546644226829787,2139353837859670687442161921500,18823541949264540235793133170355681,948681886607315245733018679944953133341927070332775140903385872915828287602060799]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2112722901302296718442931963786175700164384370577723896878204846701763712928524104970729281663689027913217198786120484447647198336473681917454489525479692401196131138682696413756461105000297313136944759980940711099122965093685867107869719454181472062107390671740466048910226075330623443860942631545041093092609800279386539187837747354252640387743125690423614698362554152871315797265218064336175373170980582159170249748597479283972766120992022703531220900000159325315272892285163489944692340101556045945831251490014152688749666093845965277655220067158939560791727127568646576216093941957146741389989747113285696442830312651812152147038472312906484092214777385150672309654708266047103851860338962003924192090000910029246733413875282095118020078848336191234642477488011534585582526554309125586235231376173225563100668817989244132269588207055071242252572955906334652727604120934318038505712665598024007105644522686148104065514223381136669651953986021130279029377591260522229692414422053416752524846336295405791420611512839939879889911434698034023598613892619510207616883589617601624853419051463846509835101575825630949749225748476409987533285558440437560918614416422723190255974432758461609310022784672591333303863175571993588204577069640426610850557389797026771259011553423931614103998210631610978835231891722167648808428406123581505092331506873533514835800201641820214396451166806637154089532503185454072212764966280703178745306628157257200860164992751185923079942916045922699623373061253862833960464301425158603266862858535038257126038886367224375625360687154124324271197889471430677940966552477647091393125705492219689975478170389391293450875514169872672204774430588907508934643905004213476542278987526851286128915437860175570733700321291159421360422316179274901267877792015467229341781293466664880999562301628757812482743882614617934387428300606120596899093072823565204351569513075913850115988418954379202184124846483092448619189477771686278435641226218783748074819764886969221913589890568645514055467908759536828910676671816099648008097026729223822502448325822533221764995065443989089699551697498205445566171308357088886196750249646186513078201919486705626892320359422681443755886616043924919793138686439361658822576211379917742889588965911824079196802859119810091097208123918170828327862116896983795385598583221551567490285765717582733157476092349266145228852055101773218788593594475700909671160230343253151463117621878286453402384226222719576951508829788985034382089363685169551888898894669152405854442223818521662111984366814012405377195965824817041228073362047009767574104970319510589029837401955050891087626806698804760810955822173073825977177180075272761285024350886813104080164312285702779985364783338272536402977275984893591957167209252616761208389963943717640737916552944649603723450093476160477957481271262279415124044325)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [148226447592084869775325148184008683010,17039175239502735727575826860633668,2198842661361938574202359803812,2967186759333971920518140014801270561333622886369681895411,1214271058674002740981753396306890189205497,3387273555357868333020803198970,195416820784261162895939227623857685880275769235898209372115914427384409255935]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2005419891445102232173322432055743391700964327273922603990731818734983674805004242169805812036689589297995724006017475174783618847033752718602316562838082592969983736366496465513752618494949960961053318768907095058032651920377138541354695393672131966665963729770637854366789749844540433480104001128569706863695352532163519560165911477305476315830872410443969405251410128768659099236127755302983512410041694950678294038826369067463860438384825783746048066472778998111167252948321048220481173132301416409780029818738577164684222846797609015081718122950911710165128285167263239327941656521991940661462175279777805783533977121043150981725231396828279506181492055391550072037949886113340815016166047755166448185558419831867904801510795976710899346970781539716260836468045413739775083309304286892120597303191678269748009870541916758733540870240127204527126056955451341574486461321275896810903521753274922420464781055534592707782741056745999146445528700312479280793274496763317224624301207694338154392884942158940678272012410536966170866166653194099826363801401230859564002883861413599799761520362562310601191863710648278041394671421588404441992682448065718340555227842215059715925688981213501878342046286546298729134625621912895846707186983507541111391494435713077090866068957917384448699385614893336052648355746384493637382519274949310900405171747383635727803373088445389445565975757342588840109576613437922785375396180932358566985963986185063456566489288231775823958665503224680834406166034360708728542167978611114287318093215512898629433844924203889036611511863518361087659772508109847491686069231593496580883843664401509871003665033466542989000957972140336179024974206254648446372975504711797483101755041405734423256046388103944750990634542468296187127676722276454743985097354440774061218586148239686590487825469192463595750589781457119159233578094619440605549279668996491511095826303560162255777975252545316247246425492569102323989561598144386539399603042154994640854800144687774657519815102682385307126706304988505922630875892869752096579346479282148053093775740472167540126893418162308621716481555025606051946926478380671354205955232932981568169377966954580357349532521290289897921905244152774662535307983631130937916117412083949769813971805774816659985683914217671990274879715322119448562704951331850367039904244170381836182942092041397389798771963262202516074239876989408604460809626910830337306421859425223642399695278313952853823345138135841836934462378288982457515196184130830626688445236798258544669040809163648273471780668452850042630225509900958286502853907435018343785226047841226464345949002662908787506301222007346344646820908497355625917349585888359065515880324022905762817225344958902990765826770924270205776720190111500614195618473134283120972035805203249047357341132732898171673228792827833744814435957710880)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2476095290095274576570725331007,6277832150430876276745770123600961868708724483912465281157,2354188542987616377174801203941146887886127237496241025361,383166273804451405027224727446235853621009623535972733,28272842301351438436062510974884892556857815627420450502103603551165379032,2494000773263044848902025745257180265464368775565291139329527933989342,28272842355654093237499758196483754508758752821692151258582331152004444661,3367308141019678125708656177654,15543204033798498027709856889948426717103640622195558626320218266439190170475505807871]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 52958422627179331380629568931326271305471793459727325812978148732164058994095038321666011667009701240555119431906069017646066095016536748270421376688598263292256950610881926301717687980062518557050989000982654477041197011187956705961609860626569548310348206122698627589726757077422134112771572377134864423954925383808652916173721312664160726145840301228090041764005280321107404660779470271193736313211991827094571183872435346436135151469001275922239968291689483182936394048146325195093609036845494059858962263916786174495672863899357308478833391614429668940295244128974776055527342571937178792686722272799775617527833018514936456573756556466262888115802591868638847272934861062710819774121718292038446015500114230496312341936364607521515280452899675277645417484573877893795087144398514357626902102050432963524076487070076655535108229191352366737023176535003875169308865539347644844389768164925890730189871951520206698635760627854792746146890603309528555013839897338044032933996135922664853658701945557629112418528904474176574932414815844211711836818315411944125808257496047708147585225411191464999129210762373761388929222949982283846073782132079213988997441155010533012518338965070928035868380031888143617855917702406032138522824234009129639989287261650323525383598018653081711838151408455146640770865789283638369489942631444131731454451520228820483470831197467587621168734700510884576566604062868425723339326387171948592644060709645713645959763326103318301340514992606129983179909973925874114374894586108703832855094456591427278169031264534001516360905713031996911295056623772460641465186246755332760937389287333288705637846260884365245913218487543957450837912613461695331098733953913903266740867004390264100679318293212043563602080948503265175280231841015325429415971305112571188990198361866334954739536177878480743500908074472467942361770410657149879846218398242207024339543526997349986943736746051516524297592741293787858097792935549124977329152839015035823408336621519007981871437114929052499857300253941534165592595440258378434684602027974594361266231511395665284447325843278108524484910046581183072636302996685681368302177642717685271896680134795027800069121362947252069263701837278196299789908675185414562241987998261292794454574292721296307359424711347712701431351151284266232284338451868366473107301291683912751359458977138074082251706478718485875898603052809138775395247530098044391619064262323581575295071046211954983189080697183829421711409666766545564090968831837630946391303377134890945266584767437946390331279064512100194965195607754621603711934737432713006726941712188344765553142072743580147326270136029788841644472425269736984781288333623604849636634747972902662345528580969097093553131753687376512206140474140894536107937677422357966114569026445473226884735523524349367239594194753778929728)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2359219148713592679190913364954813540379082086967481454875642375336506,261155133310233358740517519,1904714748818816361855759241451926561542984218992133218570270556813738761246896812,2480522445433634456522658053733123993604851016956097335483026482033384,2256093862595433221793984588470840085396406656927250412392,162180744597126237475716571027415823222,85080733846266708632088552369308889985,1685156299120356628104181635007614590700869922522334200753353306567603,11414165476275812440861161842817534886859194455559420934516018024153664201912610092001,2416724943979443842336330511341,220742806502908657053298885170331364983488042156829391617863761915289025278972,730398605023099661498440813532308928488679669022651391]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 60479675816982937747105223678920343989527553391110765118071005501075642636398938663502952664273489782702569466802319098627983304027098716341767420848068075870119954151777951027321557783010075474342702852012665756901472193294584678861062237025491933887705075235014430617917092991159057446455670410152650124536220777588922772036176162768249461223629074162489249519127475721550088996483137050579705388606863760542163001735619747813715131316749557885286821859871128731414620258014700140326560529377296135229337127130576807452165574204075346352475583907737519029570798618521775581669931544612369197275197010016363545846825999339439591845158989599661525619229365862396410523643991715558700626820789487197396152255807328194477237964719846939609430335966771040715211248832936489333202263725229514746985233520157702226823261619587146061744898827289839987265915350537579785150617403578713873325051854949489955872410370964438963055148501635608590607135697927863953313874263286184976352577308768903544784964215506877656373829849529995405762572540827246260878244311521999375743217544271105858440215768165467285239255977113521263533124098443268570419657046041880098187114675409545041335975044151859778813938432028364994569335267098933368353955022367377100804851378869074180355112820103335871632124799058926673521140806158612882969221422625084566736132669824731830932297206659752873532084735974822174992823556312698096567436112946031860345034068584662432464565436249344108086584981139789902323706833852283510780692677320199531861942405427534537855646328779367128396706772041040398517432635955590093946363818771467401061947647563566796285072215181009226574841492121953707360712355733597777076002987286696747494997342533905141427869376074234418432657311290143213121959463114386847180682750680910448934264233267373950964540164150551422285023643959456133622099082617216027689670511850486495559007269247482172900796222824244346539747358552538073956638295363241937814576412499976014980330549002122698451886300613075362080479195051530183356892460594262571437361770259188779043752714528657212963675207436125518444456277784736793720236088373042787970202757076686385473596355110298965666179590931853180319202239703019930499397183952570443575516558753310370993393171824824306201934849968751226861771332753054544703078984760397384099359899952539730682933915348176160624378891835967370430923411091529298554828437130867331943862603450027887258711326239542246653625380107525868130117096596371203957469710351551267110581850365636758488547267235139018135465735267866821099937815424980068118163160886170298116142480563388021078246146010061519126413533942306375970088119288337898174430605323520286727456955439057372545538580124813368833683845928910137906182359567094642706019895757150188831573454571449268477456932582941357170047337729839986957651483125441435693569235422019113212)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2178967915869959563756218250470,2256013046670055312426354591924075296570830236298561091045,1552314918446217048925838016817180570414723012089123004940670495349226219931886218139434120703]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 65982940328340521700065171995082524171314547731850402714617352618116310333263415159424350392697684036788564137658009018223179502428738719454634585653247014517993977510582516328815106114271747865287545779036649370880023556319165862720109246801299718384352874769705406316834484960406931341818316129785753987762355264984787875338177263654802137049840459706833626222133601065054483269062839346389207280837066385714765369145452996697613779197912165113269918428653695828684022242174309004871459721665457806971500190693324473611351576082192902322817110518868600103110770894115973369671898984676461939358399283044103784011398955475384071434410977630798284420204005286329997794089835200453761173856377179841541225896434016754565769161750234931429882735734877462310714474513337880134976168487545136034348617922549283980645492663509212271894061424866821177898874431170914726260154768161575470738814041448895334544256125220690986012144607243760154160776945123162752165011814613877256512985831586046860267641265608035462491899406855966821963660006208623437014508579979996492770757588665937331892775512254549175078872064546406170133256709832646745463430991501445271465870849195432048192509947811496265599933890927160519345962716927945247374876015894593374359719091925891798378350444116092564257934819975148477957064673364449275085587853975967602147901433690524769138015491041010232265042349018237104992807388055395779296171905823730177003904520339554333354269168202284977651644797785203051344424761832792212159543987640350251772635464670485669972140977164789482198511913908576786548543288029707822502474670338931219653836731707573819827121734869190079057620701881901801323734260605227748074684488446723865086418458951613088037549931146723517492570033048799777253869499461682107800764016929569749983882388807882838847373655894108254142128118995918609428992171406860911753921353837510394906439583804830703064254557270661266406354908154441186911521917912500457263786769177425288595384108290492155972355341462330692236530257753240058020316391836333660843482414184646908445964083540867068990604147591414658353860425670072153716371035354154002897111404447476403776960058956508548990800611073226177835365820778114301363615600744377582778420620433279861454149135293750695438749196246880892629951799511108775563392236480135926632634144404439546545073189592052494636393916612824355851051533538347091668343772106104660300874544473254184204983150456439268548694592922137830793494480896685603574500820732640963654937951303726255789799671005535851522711968236451538528245420108031737750098571939390769092143630888015672729667058290539770829406113422329664815345618285525450130309937062820858402064859615290579530492932015861142834108158270243368947003835867626398570265799643687422707085666180414716232762551879212070913908070832040)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [275392217611090736380170238271981847725931423718602605,275392217611090736380170238271981847707912627162609518,275393679201941941765493838147031227734498625181874031,362205414957760244203874513525545722819041362302105456,287376531126418014791845850090472032212657616101734257,51425107202699791910228499114067896717635838470226425682491305,374178036370775000909799099675157513316062761694164955,733356678761217702087536684163511228226704743455946717,275402082836356594457273509334819346361861646793996254,23854915936449950162340657278405490362298326317854034370738241097150396400,36979417996479141531786015402711148315980323974640978790527269565407104463038395265447481783735407962110724306937,209896132372225926725301266557020301843609701641699410680031204987771640248319]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 3519930281064979818347471060607017703366561745879363184881421609591625944194261060507519888795736641773677857951663441167585586983014438416616976044597671604688740836492755832254205275600061967507243849452825933585911822598720623457475893524256137064924194924579691568803934679204400148628324823554403178542156813734431012581022652689973856681365122175426424826552140312917743574400803119504373069106981157520562227209297053604025043688210467936828637440917885708048208145768452310649417860053534910484020574988975070256017764283053697938782998892283552080634491996977073803669447965776704277400332011297749397392997232841611216952847498099944210674143612570400848330142128907572548191695310364867563307410328252451716781289765803077421446752937806756107357301525855481024885203025261328867694466793172018084994831064126353910992722554276341876995981070369520914123291432007121665109027658574135324372966323567640568093667614603377064909510312991946409725077121917599881182123552375803899891552896260505438317793556476556242084643903189684868359927320753528386821911208415877367416972533356947635771520262751368258721778995463175216546776904655206093660299393896431017660540142957510719665093659943309751060586700725734727025712045374057530645875856642012395005030344535758712572312840229024842168152298092918832511768608528997808946770852677284500453151369211221656944048941558976913110289606675094637467582061809626412860265679753583291299123343592874277667755852990255325141965678312014631670379234061572228198130298216777660557141781428755409901360397168353865469433996307459486602592631353616617807277336206566282436154516753302603220595901228057975315837915330410992136853680124425392004072908133898896385378490654646298131846717383160787453866971372877278722519760716213426563492010290410621121197462512608476345446882965020423984673413632285516205478256311910421666367148090970700257024328336193157694154029534609649186055511287157326016775901770392573400807923354753718136182751435943441601044176532327344390456315422161301942545282338538624637684079610276649164607481457545603602075255259355439635400723702299682507905612045446769319970325088548472705280556055242126472569275750869381008927728011847531243269650640429745168274884517808975523975558336765667691888458715540462732816499046041568767596913248279726756179753406787725916498888133106006876408295407334931809235613325900451081685659566353463507462466622889989476494197351159773386304401782089511097436631218679705838127709054179362832526628752680338492675638927410592964277945295816135001558982195798031044547756494019810020711755199566185762792237220452180975355718335225951610647406623688846682886296792685992400410463929215965200445599705975523633003868816810073513005911932772451765588688865951175512529638220762048945676125742575259882212733675796474081982074439328680510367993836416162557016981329673247722255133)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [33617214063853849655782499789060284144030692309120]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 129 s52 30720 (Replay.Compact.unpack 129 30720 1936376556570377464059394435078170031818643958668862982368072287653230324223593645179558874580277712460460333812547944581855723434654439783223769408440538942866433537366361674519984081325352659313995249122043961682764257021942909982256647131162534544147696275589006085885932010036556990138612336082114808134527473582308040695241699566174854044965792655018247404091509890146390945118970128040423375924146760831654561884478943314220093493842885341573196656187133689848138945207617438644624164982242274921607133845832098142460747151403817657803297335404824682714525343433036245923892135663358087251745259710543944933515107894160948236763224393770925818061099645229352868941888102526869065301399634860801646016)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 4951760158655364998105665536 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30848
  rw [show get s53 30848 = 4951760158655364998105665536 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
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
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (4951760158655364998105665536 : Nat).testBit i → i=12 ∨ i=19 ∨ i=27 ∨ i=30 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (4951760158655364998105665536 : Nat) < 2^k := lt_of_lt_of_le (show (4951760158655364998105665536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (4951760158655364998105665536 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=27 ∨ i.val=30 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
