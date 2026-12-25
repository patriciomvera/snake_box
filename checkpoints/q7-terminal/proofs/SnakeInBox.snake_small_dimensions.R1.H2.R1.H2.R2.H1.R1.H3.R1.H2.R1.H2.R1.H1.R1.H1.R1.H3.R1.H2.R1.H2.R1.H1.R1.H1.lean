import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,389272486318114,512419937161251,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,384874976874539,525613539889196,420060422705197,525617834987566,525613538971695,125359091191856,261699070038065,420063108370482,406868430917683,420062571368500,420062570450997,28725121078,3268289863133344099724308058167,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,178141555494975,204529834561600,459650896138305,486040249208898,521224621297731,459650894303300,486039175204933,521223547293766,450852653797447,521227842523208,486039173369929,521223545458762,244112790097995,459651433074764,490438295785549,525622667874382,459651431239759,490437758652496,525622130741329,455251237245010,525626425970771,490437756817492,490441517404245,486042933760086,552014168559703,486042931925080,552014705430617,490440978436186,244119232548955,512434434576476,525629111111773,543221297156190,512434433658975,525628573192288,525630184984673,521231601340514,521231599505507,525629647851620,525629646016613,516831405510758,31947657319,33021399144,31409672297,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,22281818227,3664450022650534889795930886260,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538822175264919,538817880297624,279308438048921,266113760596122,266113759547547,279307900129436,560817778692253,547623101763742,547623101239455,547623100190880,560817241297057,560817240772770,560817239724195,543220759761060,543216463745189,279309511921830,274910928015527,274910927491240,274910926442665,279308974526634,279308974002347,279308972953772,560818852565165,556420268658862,556420268134575,556420267086000,560818315169969,560818314645682,560818313597107,3723878398533908750322635641013,295011697808224143180173502,398064284766404,398065358508234,19797929666750622442888318721102030,468440545136852,2416735833167861125340178550998,468433028944092,130083280804198016664320581103066182614669075943660,3763492480381300689685440237805,16950504684325989337030410764894259761806741744,27585315141255268490995351576252657,36011917996005155180789,28883389355891336869634975299932406,345287726633212,111413072125,102286266622,3773396000105323967916475683071,36750057930947762262275,113023029508,102285611269,112484978950,99063206152,468434102685966,111950074127,102285480208,109798592785,295011403236843491831714066,102286004499,111412810015,3773395998924552176819246731552,696981374102783361978077160749058582122785,101212262712,3733781917667420008022474756409,696978715322273238487904338121409338806587,236619865813851644096680911161841193279,32470161148251430588737,1159807931250959254224709478323100382433702,17282603826867026243898903331508660,295005647095979992025797045,696981373615926283982748220930853237166519,637615539443009669993906192645698496444154220746117605,24738770931670282717418878785227054955248992795960681244815098835807932927]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 173829239819075668441275430328686205448993820211921256821277615066103515222448026110349476547014718120647017215769616482487001028381606418771962916558901356026792686947643455864282093217783203079424348876895256608513039066925531454278953171580667633222914044743387276617731535641062000210717983667892341942808305742879413036347638041191716772627352079535798116709398273425869275130954412846105753114188277570486765848745653323243654042269857410407658166131194738130111701228944306141710994169713229188528806151532826858436022391270989081164451220697860599858345750967330321334243605156589600592254480942660721331851719363637341439988881255674160707307871580439263666738113542036778534844106280371268316095985073112570927625060564286645058393137173423172229433272991310388430984085953884957485717256920468501939568494860604405461696302975241934192022508924806180841375104700108837971673079293019797941634503173478759779915247253434734860166773528065043662214420603582084513298550392464286123504098387006726535244875522661199218898314388060714774161122757018931298286367461630326863255858622307254202996142066137165406496805272574993861348519254606737002238022259122899401570099284389387162801179726471695917189275956532342605320239430911898460632357457709763553054454510340058124626231677100925831985960576751673367767940477269108980498408845486306815034703978667742922468506687218269661586402725779223849213904324106253257417165506058669001349116247159586388288877008499095933255186502761261204078579576783565435563295845137941909446281172192060152424806365131639056252676632183891996137597271642469770518873729740529332548282328044584705241106410686373466244758045276676906040860149425692809728670565109313330542687249210769563331759894734350892815899206972540473378012097467800757082333532361591286713228945695050183421911808874909488031115965904568888384857031744869015160041026867149022527008979784367840320266298833863450084518805608174158205172284050426500784571892234459307341469053244221722107061195824846581140854418164100250102757304073589512961219219663736314529659334936275351984003859092910717442252090150972326440272337541505079372780345037380735167259396228771237839998420026423889234908795200632817860065459621835608819430533673999455562074352193452325391507252475767739838231330832043602349893853225865157767494794362352985786903943686484185772427222564749191433289050328294036781429354964526390708289551077786059548959282995766663986345847827203204012448426667303001786098969331975451460790912644283099158840587450913534516884168695010936451066002053060162584881199493249889412427795684703548525795195740041706775811045206049066340178035756577245119460287779756351982881517493977209375934265538232346957912885804447395015880654384466052036677950430925008723234202994392949984661798881686684119662520146231648889576155633087205828720905538492934162491587475593192225997262006135029839786305310405965451935960257517942942474107427552972673754437021445699747526250520544524128997742920115384783196977271547817889603164394055100335054847773776823486369162017662235252389402995694862104891125385823517270629216599390363760773591810884023912873855682545480592651236074227290254858935660875127700613622146566425089390319500276968655053074698611846558187008955187569840838157210561415575092532047974105994038882799232693518571836371263491672345516554072669059859887383966836141541729020703462614941223802282360033124496724754275472116677659595297623301821468178810239294134836766147812134904624071629988363947374219605461134479926206908799099502401200056351103323345754059422355163074788687649629267849853174856810498)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641553941,2416739461273719718727813075479,101210690084,1239237936830496404687966318850476083281439999691231808,1125505342520745533426926613802541008070635031929590341,2828570663971066438,17526111580727840280683157539951177,112486027850,101211738699,3733781915305948501027127824972,28558900489821458297997672529564250,3763492480381300689685441286747,2069153403848387370242970064074012760347228,110875087453,94768960094,3496085338062165424393195033183,5709633288407771148861822819547954362205278816,16771341991252068620764123024893310239504110193,3763492480381300689674971222642,3763562598521722343127789736564,30831174205481346995383677681537654,77833928154670248612746537212404986072941634196313,32470107067667943396187,3723878398533872701730917684060,30506011840789485334709264214954845,30506972598331164416485742591906658,3909597323735077731,2047282957915789238776467919638220951425897,17850630138011716246702509595726713,3909592900726428539,111412286332,3773395996563080669823899800445,696981372966780231897218115868670190162815,696982703574168056091517517974264265315202,159525534553754731898718516881628861317,11151728447728343269381986394721140575955850118,5395021917558844538289697241334852663936341540814390498243,408124504096882079150958496657418152625595165339947898989339907026,123848239668129836258817623269849170915084288185646576754190543448975427239175007226565631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 488259540264960769062951507013798481813373964187895778644231861391627550892223844863120792623018717333191596741020551570172439132689072150107132884014650109345946650569414987014197297400572920840113822298473525909863337548419525386512564652727308028364247310125312491099449549317368085717987737270988162043637037046455779608024532109176020976463651092017069366353610115905188708558679529342782910078589437015321175184818114997969977410403000344135592419213251977778872115330104881659072732880517886331761363269191507678662571542591091221062842197380076424828111645753245418588788337847740777575605466510085280372329027013196675006046069017197002271593554101153062356360667954282108275806557263386966844303756353766103370401046799728286768400302383052154136117585912961410760863280421322847450573406526259342653871201699871178043593946016274677083104614941203392541073840782506007900107229094656609255786952090390246720691240205767345984672792594161855627001783895528562564883380866569251102329698389091164779258612770102717230558980307498144784238609004874736568726170207342150225544251225952991149100081990327992623642918496981348458621321553777897204647603583906926323729068274846806647038159236302101640656000952872516110900039931810880899440736425023028946482215894827415107355413942331128628416024252567200659187224402558682933502514769241041684210824950479733422988415566051675044895137640332464370259789288135339732873957864508766152440132766424349070868887498929641639826390749528589504255649612571671939998177863573365332105259436525124763380845243849175885565708147221067416771746783285277840350498336511781778816087767754879359241026628122106348705917739021790568882408908452183850742085155356579232596212307293910699728010234340136381097387977823435560116363077251764360391800643504186591880406285196989400865139573306716012723244994793431864341219703266441846368792998411313712205959630395549976208049917841143729737745137204663955107311564719116097011663670162620639634997591607340639771770921393592935204886285265155489309016266254862765486825600834342703860780700793017250140581163941768114660127907356588881827586453799801457911414939565276348012947297530098382159525946607075446403670562466017150874541823445872127971310096184269316529692635050419473403730333968658445226589908203736258064573285706584613732679801675008941244393713635463644060830947770634027475410484741186535046347717470559727165194728621131789478488862444718910940484574461735063924367256659079233851678912964965344891427887298985631150246228186715844589856617997426139573991819781361481425107554717286145811870846042870821557377862495684056965888252153547959915650982313842756741283061661659167376625407411299520348423190134193443120598909511709552556856162236805122506262419747758934565222494782285265778096134913990221579731939767267477573850639154935452460602904694862650690288783960914353458942)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1159807933198179540287940340107671271937084,5223331519821880265242261633141453605927195000323944092918,10705577402895226992347561985749063910454367480,4179440331810156906986159478015,77833883553200457425289201681381470127200341595460,2228558062140731386156382590278,272039746196360535196996941,309521907741522755330184526,658572011599364819281330178414218577865889398383121792,696980042846328713859728990309547556672898,2466237714718169757560147809684,2972668251002508694,5223343505963566131415118930689320945713636829695218226665,257530126738967899341624811,625365657038286856141274306711205476448263160468151029142447101439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 93895441309752352692019173528094042493524238903054258555923605198932445493657959924492701839093642677554420663220763024293633772050813618431619160127379733346132744455466382970325497803919642415293647653186298507718607619650122878462014947805342890874449706297589101439875427870117547768871841344765874649236120787847823027054681316235601358391513612813128743924574827346494324668686892369787598601445606768827434935864619497475888742460486888949021615753142501124828991337723288699450804512822568645167158110248149238162860855716599508699750996635994130021232199186449222165740679979786769279246072466555279937993346146537859838331986535814605913002702011612976072120240951977019104058721503465203902184571799782305744113527662084288881372129495560744574720877508269526449600811672700772274502844579286444793374418882487322442984098565651907481250149552369804134115794025979994102714991635586951766098273269586244697939529177688267206461386349438969471597775427842784998905321901354379839380110452486857325482784747917973448481583127633911145982138651388398819485876342379844603756198476736077718183951608168914344689477847208683650932804164865768561002228134837647901591293050751653348601310115348007567765771114092317846820439159725210650999100392185062582403267403707945222806630498185696892699450418351009049980828544283984454052058824126825366536812607787153400138181514523294603490500003115019672808458936410572457472535380039480652301338846272377756159026425626917409703732984594974309451751818523288303138768603752924026790044262746045879028745170086714627757835507294378281083977407175059440048993624228069789221883493008886605667610694078441363785477820174826575076603486579696337466600107670699991527468716715064865224508492732070686316560676059678520469778804018179257252675967468402269774394916112554049370995193139909688966645938044370673276926146566957022363801476885571972123996613200432879235591121641391195361129348869508750416363647174537770785739010024324346940693853389706148799748443474786825155545245514726355015043515552173795563271335741295729341920326708147008919024476099233512302952949027616344113885483121463294368395225333099344498094266523907541164743843992375873661989507237603779434476748711452121977715457485715416400606918495773866503691208943531106627675590368330031945496233049117941470888931210900517151761913551586849290771163680999777176623211215246581836750797291298605741473768318371742560265164830264302036705950044285155873103552249103878742504193341653901930724162901822731765871482868879050741904138418116298283448249891273115989533885017240611800501984874064205911101394171083192540058028903868611531400733513425119816515973902349774639341689221557980326838644409957338194874229535292441741613969348348397001410781524974220840949623248090259915386245497912)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2468265072335001162,301055737060873274921719428,114097165958,2828570663970150023,3109858921857390249244942472847,295012731510465797989471928,295011255230437562432755385,2179001770368223919152820295355,77833704934874752916287565144334686243028721604417,4107722697297139523,295005647204097169408268100,305893801522573226440169309,33207976830610420045664,162183341597344095097311435444065572712,138853539469905245913234529062049234633521312438128,30506011840789780536686226666985329,30506893365324092436534248543590263,3783299521305122734864689207160,628658273287132962658164722570672095061970316180500407250855958412,567352831907728,39195907988,29517817253581004347285,29517817271173190391702,29517817271175069603735,324003335781555780356020120,324003336069786156507731865,30107896891158669957018,30108185121534821668763,30108185147923100735388,39846372423455736305566,3134852824983639968,3711313577287063458,3711348765417248676,26861305980577678694309,31583672463447323908006,31584104822205959608231,31584104822205691008936,32173968282603196323753,32174472690159777060778,32174472690159508330411,353021097515452191935174572,26566410312165588342701,33649960036470056163246,33650104151658132019119,4143711926126647217,43978947499132458473395,43978947525521274410933,3351060798986622903,4215751927441758137,4215778315720824763,4215778316257695677,120960507811774,129756600833983,129757137704896,402469848455105,411265941477314,398071264024515,411265403557828,27452034198080779261893,391704363136410020340701126,391706724319651455163307975,31289353326164871092168,33650536567599693699017,33650680691583862577098,3855534333513406412,4143764709665118158,4143782301851162576,4143782303461775314,48701314078768254818260,4215848693592889302,191337842972631,200133935994840,472847183615961,481643276638170,468448598136795,481643813509084,472846644647901,481642737670110,32174977212080062011359,235322603575264,52243088967314674128866,508035851196387,516831944218596,516832481089509,4215875087778289639,3486349876588567129161917798377,4467713782164789226,1393958758249761290440636549219833219946481,3486301506421700763513728800754,5983512184085791235482283689141114991861198765655697790968,20771713134087215073809799312283643,2047375332365407694500056957029581749098493,730409202158910062925083458147108763654931484042467327]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2567260651605801212444603916994541968931977949608229973548601210676670591138100671016543934969595847758090429119453367609916322174132002262480388124339094562511272048452894361592917545457317686924807741756050141290385857196356331977167650509244722197321362102374922998558173658800569777759969597428958215534377026619539538116765472464796876827012045672454104847892446841439732209064575442447793258927609108760298441595166235297174948561721002930349994225265143214570773893862026984716744855199111293106606249781724511021491329679339445524042688646687207620905634735688105913863380986733755379420235586249451508653988676584289940236843558317845871737728861300731023262618024480549635733895244263237663471368586250696231230047714795891814406799921973504841256590233435450152261450265231337350777909276032487992871293227263840881599637100685635247186828105405066530178506624705306980177844890039608543690703973336051195102007959730248067585735426916013234721519478798892064938430698178626725892916467393178567411672008709225632338638291747064400594541051634857958430222153273374742119523705059489722230238675536493764154412779505332430751523754861437906004170623703810598440009703711883186230823627824314572239582133792284261734309565117884130770698409142803292533459190139419367756993107558892039889568794575463663633057702285303167199179930817433355402257802096539571960704449452529000764815295580874367352967791198067216933082682924943670085104012053126124603081273084586220141700297060773693455107552727108123332040260428599219880784693964645179479967311237503191785052932803145910103332471115419066606828238881873817098871620107869242123824751942203825357183477245080828413306243129266889685716787912048293615483537289286785671940976233664596919129199318631522985523389618981813958062291017346500343143001782843345253579198018659001863396629602342459502891781081212304125998150946655908275820936353722401549302025517396782843740976909536726503322215551960205476713863257075850428538857191532191117554944366659837928833226498447025152773842944409094977123964164721710129614731574305792021327007217748543432231667025656762022618213002969405551373822665044673717885151866905103903416600353080056581148312078376432156416200033251274940670318855989009489316414889148186443496568167937476622564435881800820955914565972339801909792184425198380459711227778482395008445564231326685522662203035216146520643232056603194193194262079391814842189427550104966264961787437792517109956732603242762157877242483119389504425195310561713501885243430339638472251205736562587407911705438714395026332388779789108777813346114106207238698212511788658958649948366435555278765151179232019848837670610809098953380394525821680294496368428825469532598746059673519725037118714497132661905533213774435719482226552889677524372585938668015249419432053091866700062963625682886792319050862166705428350957780123743230248988202449070676430593703050232212746580542000277895094838203141260508765194545208521496500169628936477867092835964230887312857208652154032493936668842464694758022720731311427483804360494273678632772456668480044)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [249914660988658786462498758542601787397,4486062474086586374,2436561010782828160068721875215,93547479530522019664624067250888598668719336364388,8600633093964356975628342196836713,3763488852275532137509664201066,128627398491811972173559147576616383868773358836084,295012731618618168333965685,2416739460830457272853517998455,2535609505025602480425011157370,2386981745581888718978416482687,49016833681418294042576869454402055838813774618336312588114422,899405343496695,27747505066844585657975389919943160,102284433914,104429885947,3268270518549306768395345435132,4060585995976298829747195681277,1393966071762472664809245691913047135295999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 318932943144810513263901420495929027243851761449174863001187065309372642549345566748251749043416920851490400390692410313755636114009850505919769908265707350009865579941484315939939914096405638158875908411564012862326396087108255290898929766919963004255217554292389256369891617929679992275296613725425296316876369265205747821396400917891766777028703989887483865995805956106602495792106531274435053191524523742146554975471759704960481600523729909296870078689802574039735098295767260140440104465921991089866199454771246144346148598512238374224222569573691442297245830535830355986130336588180374719193559058379198564163529273927660343006988955832700737369494730467576992970295829254181499697157181804814778373511183179560510694565353481502494915057872138965632904313742610192128578734756508840136938211351757441088876400819828272120553372867053848401580824036220869253220791823250991673394408114504997195439948321848992002049692248922180815812827269479459778036075190711879627889714610237898768836321029473047374795189399461398666873762710365725813396176417591805786102424703164302416014268046831588659670032249176528564180274202486293819015689137478553573271362919900658867377560116064720273228548111893535813758588646484302156441614571238665779683597828786071603810000777610420890113392775207048399288151538180101783812606601792750623832200163092435550617734543102478179724682875978663985142392397591262182230403745683644677606661792788731774532254635009706454622744443139237312964778150117723627592890399055658585727181669130214913595493690477813666244034181142903202899649713480972297434394988347767045312601927245991763155338568522758079325497644505470415935005810577777885031213437269120324964515697587642089419403512932252401298752494411446477097931565864977409453860820387930113687757218412969944285058499836294086998644574127642962486889525354777354107152616864057534910730301515470086907696508268775384896497336997449169955901238996173840871011996868607728721995531672801864345969003580619045805804959460568267882591078429462683813846364704885524718311625765694936055764015893122522045436447285152752694914934176458835862174523413209234580691507978902355963073481575646542992420570616225835494131595465256745851668170615422777177547590033646512581647456104515009649986449473134797539930637966094124033380155694157422768255122902685663026811188804138697867795489519494280961060896338890627514871712358522800949586827065273599805506928885488242791683164190910367983747698616317884843224659479259111655311919139796835902580055204390718369594392268294889388656073854690476202701035153250334774117671039406178267058936222956910130995731692376559010143262854461397242804567559127730895297107605800977332038055248719547980035013139539080664645547410053319963665495399945017799737817325022)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37635699906033354152497,92082575923,20203696715578226576055978371226166,32027385062549857802808,2416692306082340262381890443833,2466271564641497293737410828867,20771713129250330392972684065053255,2466271564641623431916009691720,2466271564641497324523736406601,301058541002038669656857164,3763492480381030438512956447310,459410703171527897864084048,11374692338253528000999674354067571808320526937,393640733710939,3224852227480263261,2416744296976998177242364418654,547623098325602,4060598090105047969224826231395,3773395996563116707417011788388,3981650504696470122,295005647258146966304594539,2416686258943944477469627554415,251482546378110312668207728,272039746142385536235870835,113023687284,468448596138613,2416716486811801317281138252408,2416686261453242209024809802361,36750256177291491482235,309522645467146318597036672,102821304961,1709724840527343379986451813412339563960968,23762234893601007639180,27894593875670116113047,5263504047567463250494465372472766643711974096,308312834257907733994904276,102823271126,696982703574227489305465317472948042210008,2416681425749873643331191479001,4467905097188940507,2109658994280714175353414523616,1388496958548881500465190639003944322734820,20771653702083816029053481523878629,49016833681418294042576869454402055823097591389393543640521627,2109658994280588074563848149916,1334067067910812081908337646999737256549313,19879148417504506129814953945111529,3405101791461776362,4413996042078165998,4233764126655847407,4630230433353636848,49218387545847945083517004899443025391292146610769629057555455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 243115552537336515789524256526059023345418447086158041611830507126988292457538160576882647029101403848443966995039725877644264255434246158882758119517817231994084297673811255900602120970654601774629747685926529541377917047376203822747745301194085596481443265598630703906097703772193781111909656404668978588151800584629352878000984956884407685540729216578993234561716795636206765716350035552017274680451517381695877203838319467564796583925265433931570119951871639798952698346781494480477897953703000198562912910779343477730817236548198987255569331244093429512260254930539821093343100421908387123058041041630161158733439053584759994210243429739781805114007154686818189576377663225525763211234053419697716333713625089669687428484481879354801024234468578434098550261367313486061991995865751204808092125509235909787754271866140963415183741123124162218125664279404690442361989066117067742229480005988153129315139285279815013962879598219237112585824510822571731688990761263142349721380463084690245849761801437537224767228365120716322918565721030540252782096760595022576834829169223912668972452000088419414131091370433983206850410759918970065945075929133919675918529231030099380862171971667978643998758118324987757100596545424335078031879971153788130126004477936486532157237246868164727963934787983405971722754045903966162178872893059797387750631309357124206549403217634637314496962477378915514503054006051030242151535704042524652761746803394642551970935633391179689030638820665048594382103622530080914824868846672333618261108965709515650939136714788001169316307619250631624130061372481883181696517485854114565823391721857395925793800176744604952489001747319624796023486679958311684115098417603251651385008485118999170322187565079905964034949222994074277552212527082527903719973240989793562563399492024793008990984078966347077768002778394741143622039639036950141625628549399141469056786474842649675715902340020816646154248279064733439226782463353598299214405565116174875236843631602444973167735595119141574128622591184247459937432211401083517580332978390116976117925064138104184037906640642956097400445402685629693365746265354937709254820833721770165086754610115033782600181627449055515538884176264301116994500268461426022776585123432698757815146477819057614118571841592929417037823884678810879951695950125186317482219777951533761143984034509506865280413724824037600253306302826179388531629299937772006843432417649496375785918472500967414091517697217296997477981624345023742333901672708235410332983256825875256955565266101243110239094021637588107013698261029066691667218638422244167300792360425225711802707294359993768422634177730181423522927970236559623053930896191327338703873657967153827611119907593161179257299734712483583970174845529119677607640370314719603731379715146718940258825030770357140139424235889741983046154570074076672638349228252623725547288613350991508423873457218015729494674611708863017257914443826030071793596429806403984323385832)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5223331519090638547025637996596446170400079018362163829775,297428516934245611226209296,295010370129103360006691860,20771713134087215127826616226356271,309521907705489559727774768,110874172552,2535609509748563508814213520521,102284237966,2337513710559841927693408279724,165508440075380148787892417523900488904,309522350427347328759078141,114632465792,309517775202462680950513025,2535609512109710710468713061804,37783526058004213341614,114095857071,396610794333890454909438689128439783898494606804742919185645051323,112486948284,3733781919438559667069225147838,2525698738978848183778019122623,3525797111177821447951516573129,618753105612784674253660750348122485715621224846214418320229965264,115169598929,931800531937278711131841988309871857906901773009840073627038219469612293809529984506028966228335021334008,169496123864652400272451007261819346431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1167951987352874490710815962854702168416238402193661447083748081107320999146202313303971914442378701774913985744219311311706984567286961157729104131617030955044249729325585177560290964870812530040267348393509003647081871610040717700248776992922413007303594002631198316306565012919522458860813694951747200945156720528204720125313342744599209963457742176201437850541383631967824694639311881748793252708601074463789485850409640132277931915365833543629056063653128355869180450958204432122526763470322383819455954876207876893998105459618798701281384856366695759535123815973815897782326558421612018597175469680002038723777316142296562655767128098069318955270373414375573033224809604386342565011237678480274518842821224273418979028564846349468273754065177712227860384565627222796586454872135072091488872160530043747339743453259157398176062202036664715239824815867586952388450156144760171786481289304463467125223997144577675607175527807944082368985807735056363725557736561083039613290525552839243896646874899965059921185034356047851005089217342965572467094911055955986904801388158931301515365359793041910098372612007133794898694318660056851745725887282859300888747327274237714223442851716698957788493468267124000881194087221384216531676716937430144089083605578767491021373371400409569609928008013248981810314390257239780010716603829468717109229552224144296761543480118702705035187326053036889108412009027004191419682913516598679929303500467580365180499172469641205728725901172417898295500392295784192159879754891122756385731353579009946642081515778934032986555029731726933740252505834592895663924464123860908928259213547291302647690906516766429712251478128128270524745550278285286883112028801693230348230776037887045906304816522377652738835385722360424653975806225559878168902297094250773983254769612689557040568676235483804503737077700870935428407684081411131627545426445002257302047024888108298100302497241418226127082767117965970140956776073378028920209601461979954233012498174040424684706190676250947687758515729560745219894835319063266436305900330405921763838483186677887458645320947253381433080494857643572771242130384464002219541430490502962370473455586600478924465473005547772674680658105089726602978511883654069264931833792478343462889213529220908536854839956516364250774277144942377492469337503157629811902663190531396743866565066607617626650194017532138282226336780284757836980415073630336451911741922519110456285304514416612980281151574128538510732897306823984381891215386720516593856662630493906143387511939904697689545185119968564451448414451834803173408818412979848561417765035164668065679576915242159197276378444771311090790975237586513617245800121101784106999557317663846492280704373203524967242567673313134623747792624588249533268009250118115424947361916267753910095201592826626425100215485220177340320089288031653984900437688845962906457556746775849564)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [48414231845978599564413782610707749486883969908851949822942844,169494257635361510844028435956245077629,170161711675713076072135289223885758108,2069153403604909313643881680776333404282525,18644816948055354893141433898491290912512155300,3387146614605051960193750605479,2534754000470304788119242347942540315270222295070674797215154705834664705710038702,3773381491076774974126438883146,3451289530244303698507900294531615383838443521581338108565804900556647,26612432974071876165585884099518318,101211873144,3535711512562530955135843835769,2416692303573204730794384957307,26616005465159791150458465075314023320017043940692034133737243324465684479]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 373782470759316230317539171357843061951205866648813580177953711402661752155971105751932688169765749992142401646875344174640335168127396188483014542119180002293813504996953830333462751638261541028249626928084109084068251397004331912307442483207738877705219929815793516992305880751323465528835244337232434589503037309901442802547933660771427595128947128844429444181257381119958059349314664770955538817296609336647938860176280039963490307672856325412670819043183842720243078103021201866905766934373764705289607748702813552182229397033454059578604674417525236426951317372355775315410032575970466703844570767673377995347591375144847094742397267759263190619082715592435334036242008845407437659695965603379015660238693335274576324136653885406135741377125350447903023310054587406664438213269773765605553755790317043446707611097170580684039359482163330898549195464182371105369159303462689007595078403890843612793513362878502379218946521511402784495169268795796311056801706476582159169931606572422042865625195576661956225278643491479070171336950700625564660624551593324399219222758787658608660728543322417881613798962849027949907136011124275834672949915568521827915460769026097706186779175461524889277320660111676846346621233543353963842782609780033454141876257699611619890502060870212575233232974407883888005742028133780025837782428536068044728018139283389597869499656827766703788209597657728600494785636892145003094386179401399756164718221570481952959666408579619881070847202095185711883001122499005523017460037835873505790225015185092168143463883526361094520727667686148699066932177545183259951379094632323826390044991117326115901173094234621244833934090125242874498931315337726087025660113674627473240189218304109555300569429918100962733919912125981596657076498586448967403106113414715377566946185386759521225766777579358259748331592078269479622547709958256321797157347997068985226721521148942524360014596752409372319946702970572167943434272999584675274298623411726435839419756733653051032412994720367776408895173445821587635031793157700921549739935801092245817744608853709484460043045322793147118399239954925024664129204758049168507595853822407733562464387753192976546251564949116056357906249974084613792308434250487919387105680352713405704338487929924883845054334576113776906966334563654458751303159382108144212908367102574223214442888025472568159800986200669133057064526518947513061394362449646219854732640582234039672287936589729358441388952938525617852509653333123597426082231670509261353669305353589470008295585079243045967306230775593232512749631643279911252780812376753516181502135301334874592158342183122800181637605937079260422403164472697006042923194972990179147813295586400226807492548208044270275098504419901993864233127573327999230688983556930346730554829455357)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20771693319789193640304440762834952,2535592584787088904005767176223,261155133526665655663468577,95841591465,2535592583753909079911220322474,113021460651,309522350427347328489660588,3783299521305122734864689209517,30992779768962932714081447766335662,111949291730,2047375332365407694500056957029581750149344,5909940405039562068286177644250920534770886486047833858339,275167477691614204853775309866681639211,168167139277537778100984269539244155280,362053791186159568442466189691022596271737401047666955595437711821,93547345720604979678233852334039744453839502746077,28272963879482374621678994130433859801861780795591896889139682977226301951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8433434818585294302334692002036173998992200135027314726637015429184079328734060782980274538504541451881321695663102561178001248366802539999859314554844606270639118357289962654201832882230611756424147311527751191787636488377277338806715845902707518241016888175783919637231246460756748585989455190612186443705177184908079612458770710079698505519546824994107449361725282733740646644163340012603226293079014527358520872300779371142472045523042474258888360162799449315489832039057181228511860016733316166265808400561168985805456417418817388159835140873057329012746907571262678049851765381549641429503462207227930556357140914884248824023571864178901554870833300886202570697621860268982593810723489980955835863729726538963355765209969355476677908908191518072523307390572427050630540775298263423312054968999639755915404489386215607365334891299350670827049238856194499109263803878866850888298563226459285284773179223770100860042665579266517407577212608080749572091135649409732682616303572252611512376522193416406870384368353396057656861318683582547538631189937488398738929588185826161077370056012093127832527753546721209355187781247927240415044242910903168386865319349607863979410867729284463957009871759227958660366791096665492021164652219434537061539972739165539527325412531798310216242984258281355881851284046444664417249428924680775986547298583096652174178115351203891415558388118562499387773944039331995319444815718881598334210940122266548052053264576559720165214512999049163476748751212089826725472503401872615995913682180166428313928961243586431616963597169650656212086262463816285519147983988027013340869535771727472029020734960651884830996350278830089185169547391791515930258560435330820455527612488419194064179395936451616316478779648790798225159964505739034877416332944182498277712645508913306711565574501586588837151465243775239559076017460568751200820789505233816589684602590240630997494306468815333225072940300431838177158433599980362772848795905732317697549471300073737375952093550616462268703063812503446503845807374033640076169644685597546535705464910329518640608918388012709618843163780483090550509537022796536159492422809422433414317412442655308949014350626386014724559623928245899222878534798085099335332249882222767332094862027725396588410937400838334539234355244306686412033090822951276150198583134022796725667032300378469158795360510506988320698889955831699127166250398028952580237761140639457505973733897537873213526914346930134294885714107242656528708469765812579245643648575924294969250211862744562158920382053403688814055451462486417457221008055610958433377278591600899539948825537696230978081258866084887029358344615208269135391587628384227498448042509884988529169182642109102099096328719349461311692112284464605592242026740500677146817642623378694028879613672664525384583925778815234622520)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8609116764865172951459556796577227566078403088,167502200840368185860295686196086317616,2900663432448320050,637599460694630456391507559328322737028430907863868297,2466273990020326953752115192715,276497354882991776828115888354920244112,302259202013680962824381329,33752118515990207132296580076413845,308312096280054001072415640,1911588588438081488895001273242,220753850550859029701467563077493468631606096596577257588595964029414999729056,3083076573937438993984316810044036377251497152551033435502107936343291998075233270,2139403405146746744934171714552,1328613910382623035126680547488981972526079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6581114969391172518788675063815601852867028020445867074001925171902138974531333952021866462756163866836648796917035959931821397821499169016460019794238386294420084378742168783082114117889755060318957497323460601966516798700935352903856485544980404977716700458500572673199005619452303679166462024658111107452963486082612094676116340383036598538249425058538716110374905966423906126686048833265924688541415764566011384340613775560488484657452581635611343808724179150072878310403666148742841023074998123247778813897898392961553238246811217452266864684399357395606361882238980961550794292156277417114203680611717351511966341424405433212257301231817998220131510947522045141268197521070547584016458144798255993415436148753260834404135336696963468121216076059896294166880984093638708653666407826798142680164858051186825634342951737872729942189046090892523220878231087623501941364977851176501296523988081411764315755249877708662295678062850021399122024525424302200638338410254527231700158859219922140242968438588591261702804149512197414797284183612230344552180249051025408699545671438185598613751223661248929735870679990182841885204022348788191597385080472898779879330154770053258163926466071570394812183747203268551821341083089820430038790041612161837108336519216510039771088422195009657877349259060162587439075275798961332318796301781049083355832400528843250479764683567444594030015846227444750453190157669513392058349508719061723213073512677170069612832587284176729380317911438969396365426533807518874170913177406097226508182576863967111747954441372512881669289564546519665425535465412705291331473106181179248896893991781212663772935496074463688383988717775366651109896115815766262814329293401536629851570576952114579309477986577294019186500217271097827466828493010802293914826504679437017049630589587679228133520201761896767625193445934363667100622818862382273536102052235601277213822839544061266988907638319152999059387372378262970714295944331110395918238420569191813023226198925934012544057611046405070267946305814100856498987314439949325533883744158094805563462982302766841349458237885258728161462778334717881783638659094088047632791635909711666516909457911615805973908632977730070384171398429885496456482535415242260980827910942713847077714968419907993488323332334982881093854622383924375684942566289426380565356850860792367066817708017378905835360576254488592696844108203206993423097534926665657392497310057735481344799288203506271980819809770751513778185857155652053900447981396596003071739294705033203762739435356534183657738530100437024050147343399746831839173206888449247530752246097123660049154482968463063790298306978666048228858614312748096231976895761991460176042090430130464774265618524654307628589938656305086146019393360219429470188588365946683788781361988031167951674796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [376352120841972533445351104253024680273919699945008428533160901806910064436339,301051014243997462827770996,27585552831790244359244673040819323,3621230590160053372,8656304126262166553413382093269658752972187888434712126612,36750112053307322606742,295011697808224134318662807,2179001774795568617424694125720,309392422876734054304264939982211097184409051785564356659422307487,308312834257920928134243489,3763488853161065929439659828388,301051014243997454774674597,231611678348548056914145419072022524978248376397623237529386080826825489130669,110876402862,92084544688,113022510257,91545838770,110338548915,3909566521305736373,3909566521306522806,94768899255,309522350517476503427228856,3333000191993849018,4558164037853521083,115169993917,111948768446,101211350207,309521021829358088429118656,111946933442,279293744178296237845062858,111947719885,116243080398,680641835962463888170527536750125757375696,543216461882577,268413411711560621195207891,413470488450011326327760087,538817878435033,2139414284149948771611616126173,309522645665377284733543646,538809288500447,114634433760,102283257057,2822658050524519784743469720802,3367343204000553657863777166564,4053725690921362663,2139419128709628192471013139690,658863766751302283940482779332308317644013,2828601454055204079,2079929089491877701312470164722,393664624469235,411048357058066173695501557,3477168178373076214,3477168178370847991,4630195248981484792,1916638458125018507984374061391177277515004,94767064317,115170387199,3981650504697390336,116241900801,4053699299419366658,110873257219,305885389230775280165594375,3733781915305984538622387299592,309521760131528172884665609,547622561391886,305894982708713084797330706,85078462236202976420017857306657694995,4053730104537195802,2525703575124884535462131934491,261159709220025824889742620,295009779743183624014013725,102285092126,3377255188124370147898277373215,85080734143383198393100473984323560739,309521021829358072054555942,37340551996459176797480,4269795122701575466,308309292032646041167406380,393664624665901,327668424647984,310727143257196645975893298,305885979526554850129716532,2535602258555117275268959970613,3763492480381246631094869959990,3763488851832684163550658045239,3783299521305176830838654838072,2535602259293131199588933608761,2228519375481486008107172144448,301054408372735064688076098,309522350427347330101257539,116242687304,2822658046391908618701372400971,19797543371422103634332423969351004,20528274693979708235415436524561758,15659604967093457588579049094686048,301058836167914263832044897,301051014117890070554486114,301051013685478532941751652,2505891698054791874441326798181,115168159078,3763492480381408725489834435945,2466273990020489103136084239723,2466273985887697764501454628206,11107099720120176975757126215014334220005680502,17282524576943847496705151156921723,295010370147111160102135164,114094941566,28558890615315806443604149726619007,15254194488525728526929091183093121,37783417958417406109059,301054408534926234663265669,101209515399,4125695326173930889,3367302095947641991225313731978,4268572012277268817378808964495,18256308055159443653868521228510610,3260977809439729043,455778612383807453159630228,309521760131561166825891222,2505891698054629703074910250395,2060181287704392399250813887902,3763492480381354750471275685279,2535573240645719407059767666080,305894982168248144163710369,229723652836803212342011298,111947457955,3724005336778040008708385940900,2060143812922481758209747199397,76513322406,2505848169197843091267099698600,538817876075945,25070296340731645169339422460749232,4630261234711537073,3405119383649789362,4486062470865823156,551988664083894,305886717450398385488668088,3405132584231773625,34399838300349620723728113476445629,4630248025539618238,301054408372735060392060351,2466237714718043650172706366913,35274390528624593085890,111411504579,3773395996563116707419159274948,696981374102783342633197795423546388784581,276875892503038181134443974,272040188053505202720515531,261158970233148043407828428,464033369695693,3405119387944756686,32470161110855148250575,3367343204000643734258934490577,2466237714718043645774659855826,33945288105427861022164,511845829367529386793741775046173029705173,461828554846755164491032022,305894982708768070848751063,3763492480380868238557358761434,464033369761243,227301668694507496554767836,301058098532389076026009054,252578308395567444243251493329087112672,459410703171492704633398753,305890112173789270858409442,253902021276796855387792867,1851340786573205404646491160347910930572773,2228553227175755047148752348647,261159413819881673613485545,631625224633317973171051116414000811091435,115706930668,4630248007016654317,3377240671420984715371491239407,4485992089236022768,2466271568036058467073384293874,301058098586432271553439220,165507141783267514213567019254441715193,165506411458017094789034281427580102140,29517763210385475905021,301050866615940073560909311]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11830896266600963381118861279224627868072280719210793149528211763181688596996462056661683548341943261426827385575019485340150373240035244958042555796772198763265654042014197576224860371113471759064329402757462279503300712930469681647670816783938765653753423292268915361078279475863969708879277061868518040308586895543144759723557274206778010184832764567610646368876409673740776476629535262828408440821942652965304507677096799119619820119206173369407074641173352908706660865060307893870553207565844331749318771477076387789757531137323312371985519094872232749523962667834143914140716968570851070718072603563405123296365510842540691683699095363736983103157563345002979364208779489891921963973448064411872283615504356719954215032304058950050987175564533204992818339187968800480724061095334475239196822289240893920297904376963018917671556238520143322637530859590082146999985920582589244884254448533189638128517084184816486225665405918208271117179346401752597674214306069489150386565015781701117022863118396214554705249945642423412042167871592557367236581286234597525983087740870372836335971648496306199961436411584315369792077209055138338639975053419869482102055087923190880319677374365973594151497386659242049596081461713883397413639998967770730311007358655112937621499994206022525669483310297908216223491727067593702518126745999133924340066177520904649909907183774599039896675307241370821938230651537297817411382834173527593606494649301351699984866554774985038785707186372865739548005395360551716628301520016600803486019212494510105118653143817475631801430653469743092426549552176756283648572149531750318521780927352621637983282567141383680634308731442647847056585260314558079424305396194255058332214810471232670597033728413544517648322027998805080146625119790647927875766344751174159172115995267579093036249516076247231571360195701238337757218570332049291052936400384517183389058639129879524819006949939452510372486810496808589376556838730215182446987234761818149680672621690787087533571380451440687016847703814902130422705101246863038331822044154209430868470683601519967919485197016082330179901793715230156574738156417245207145051740686072090128244917347395626293285322009058838674329942726120156222390717307460762563019969048182305407894414293240229863910943946608484280802828620550940891491020789378272991833688175659537637341303772646593365996459523087240153052982599059279773136292929910997098581687472728781638853756004310806751999080589722815513317064392961123178740845717678749152910293756554572906209668838345877755342704582084240681390358429417113342385952211516948905956348468166540116500997754936035943681528385433733346597817964876173866123672463691530036831073386570532819170179143955077397168973347804755374318380702544708729083185651406639496298513210306198033356667832804583018962050312885749300817223153583640443438839538626081618464381540398733052989464618357258669535179419750219374244995777995138079946461188306714461092646435784724997902806879233129616357551385361345545719480121263309467912332517008026078356766140594422375789255656943428001755888251323064239506482671252770785253399522561780958002588975171462964566090929568787456014978847373657692885466821412881424849551587784581279552446331642306083900584201493774137341384344391300648965173007392109559653247863954892996377648606517136833372340428129657683532240782325430706711882277279866492772802774131397633319166747821615909126045790048636717352764550325984818976488578721602739671513502196086327450772230004588)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [36749247195020614608384,301050276302176912354682370,4179382293777139200836807960067,696981373615767782922593417160451519030801,4120019202840080170389483824669,15745023091536398202709564798879574753651926565,2525669720921750189614031709734,3981527350535792167,94768244264,80757600544266084901756893431337685036722810922544,90989360890887612697430911022711485025384006821434,85080734143377154207030551772196120125,305894244658814945802495551,241813648884704646470444609,276875892503018377040209475,2900654636356609605,23762162853617411597895,308313424697861878548538952,309522645521213707139393098,2535607095586705494855033202252,309521317409670403855230541,2069142770024421090913625362110526580729422,275160580959274943605189786606227826256,27585275527173273435013798521611857,85080734133502650473727616095751120468,27666474501114692461457323891500636,3369037809536083549,295011108088938316237153887,20528235079903912113953252200719971,309518217924320462598317669,170161711527160271948743985524848076392,3909592909584803433,4125765703511385706,32470161148255189771884,37783490024808610932334,2535607091159018465829089355378,4486128434318419572,3763492480381300687475947513462,30830500685096632955806379701872248,295011108088938300935808638,208709485307637860243042913880676050561,3723878398533872721521858094722,16771407327461332594139393022149968706108171911,16771407327461332594139391546356399613815596686,33798488866542830003860,10214966459026624975600966478395274782433781420,2387020436816935488611519833774,257530865419563517665388219,1393964077190173596047091837218573157541566,291385068013400438760285887,199393368086580535796344335724540634818,3119722547176363657377157424837,10304702164991478401066422056658632,763324407358723901855680336061854126754101702232254166,4683680561886510293066581441800860895649259493887438431962,2535609509748473419240485955292,3367337155829698741366789121757,2535609509748473419229479872223,37635573774458804381409,162184477164676966329528653120705013507,7700179592930818284975712998420560121403154125110058297094,763347065763900121180263931021168461154624757411161905,51227354433116864421126309330204534840809147145461989995489092,251480184870609704674928458,37635663831053085714251,20771713134087215055784415351220046,302259497341747723753039695,11374757671803687619100888833689984823156615008,37340551996411657496420,37635807592157880821606,1393966072005891313579614427823081800902516,25962603507745050052967617268819831,301058541002001273374517112,51428270743479997838819843187676236007865879743506146632542084,35274444571820121532294,37340191303813672118154,6253339161641119073017726549254834245643405591741278660579,83567056166547389323397478726519421834075231157535800998799347,83166008213487506988277429058761358695451108888095775462664191]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12506968422349728040571832067112821191273317091411469613086402406075658956907990451020446108327412352353751407106499529816238874723996020882817697794003057956434493469811116447768143855024726633996829861544463501210771377960210719636870958903236602204039233895417502962406566877040994425065005926198487823336076093436158951001086992962930386579578629761632771927961148428697459784572322693310543157829211672891485717758167229343479268885218937841338679904935207423433109871533217860912703993132380137343769800289127227485535819982959296801504884611946683280640482364586754370486954649622797142808900204590713172774818791323419613027824290203659159907587076236628687883720806676155417884607723286373000683115771781190528834366745951847393127206468631485705927354337317771141205362969618818134351830979296647190531062902591884578621346152042791908414487327055857264817548895282988953856013981421419495980255595380654831155177772548465546753108437511289802489274388091502879830522898360065475760379541169125419838158989610700021345106369719878444489279733872096923814912712727753973688241813554656762089594265423149889295470215113073360770840265900285670128046628142270987184609888457287240052300804218538535112308862277227686989426789956501187264793865150187052329772571404280353760237368129364157328979386314591816264304274665719841640569688759645943353352974551760504155685429731565336326615421333056342393557493646640936948170765377786779187673464917492820920258069524808154220259376936407022634630204201120049466802226131401352869232232033696607135556175219881619156053785499153233283928335304505627407215375298583104052833907630564848404886507882834257958726087174254804289238021890878199516264403509875282338254677555285090383909903587705893641386822701240595697827231003102683512121242474961289881816549192942288777846263207838066053715369996284871986376620126171959646580087502481260777297360653124290333300414974984542459815423564420921150662903151912307845788782593168945201920240257476690459384436781280579749675182139203556249235454773117321928284172664892569353437038392919957791652399033083012026100564691352779800881490595116102558083589492445692489093179976729915771332620513881147861014258152717057148643050429763334714855223781210085251548292386324013699862282783518488844668464478309020766615850250811569912402693061227261682896066102961793735477430006417067516336221592156367438208135706205746336676237175907032993250189077478084121704879738562184669440578586602093660589677941574989470689195937578468607863984963364570351894858132591548324957970346847933397305706460695116473710707393869871616192288954735919788942395805034241822053408875599411062384520363655321598103422489556084677579997468087218969945340007121138072832941823385536489303684134063149786455190595609009480920592747819580766953747268209246152250679244433619889830498522191079736545651338120187703173356064468778159091809927376532962865646782674760888062282734880918917274110533879949131081218880107617639638737557835966923974906356723318806625391528)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [170161143768255052534732516515558238221,3367345621852282965716307159054,170161873984538946456008863840242542608,102822357077,696982703330798934589699265315005591988311,15165884363526664913933218418854405305583413362,3367308141019678125708655863923,114096777358,5174360963117194696409208404110017364249684112,2436534410725430145578361464977,28558890615315806443604134694005015,170161711725259698357772349279891401033,472846642587978,4269801720039975245,4558164054496520529,20771653705711036570010122649643349,23041728506159402222755218484406614,4486062439458416984,23041728497696921485452814261463385,305894982114204948635265436,4209277832177764939280869239198,757354908202952226589705388857783535438080956342938044,20771653708129330787032541903137215,1020759521600683444546581951855624732242258569739250125,309513495017344056692615630,416360263961308282166304163627536896801578985149066394577438190079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 110445306379388049595120805262305756610073278081808550505691648926245799295772422214264225474867752915204866877849668775340627588256258310929968036968179187843429438571333988337511294579651704309341574639025772950080747496940249461292417679483242930424017810143183261629827159033327240014879291185200299564231470293462980581758761599680011270010811215436205925493782841432725079063984159907011213196869435464777004016684488659780577526812777374846341363636667621775371135686680829629510712204567118742726595011134859542054554697933970169327146906397833127822297734552716272944208989553282426960936496613389032335158633946504345868987073867771535375480123553867913600694490460872647140158347388759899334431087868846108131738934265489047877121891229832488179931747855020333528607683263482465445190131945176052852687799039111938318064505820644827219256900340418157587156400261906217664927484441042361851465143962427222471029162020781350028099022209894754858966316130442738978258622624039957521825712658637550480288257584920561665039802916426607289543825392370794459660420185602531327304336089338973713071673271896387949501552286645131946820135203207754200936211633628844356108374446368916215783638300913056445832858195389276991044897343965045788629313497689060710132580649794150773408719557894630365402238103997805859361636188561201483037769669143443017812460465297822173818530858125746186618314619576824840317700437943702631765940418078033465070640808712155995969473170650473242034746905320715768057808355500085371535887809273467683598193048300001539304154706195054238068443060657664707312388683368338277614293143476892940926638871498414363716667090252842260829758164178197265461789868021075507543579334494034636231279110837534834501993697120562515821396384477814082693427821017553312604019785176078997048435298674323247840533403490817146879913109274556230219915454773132544935433210944196532610504713008833074088233392210624214003743298951357230994301121701909284478189061153574869045444946501862498739296987176826652765498708270290143408016368162149201271931017985341371361058178235366594979287761552280069320499367181509104617046934438321482881528745039052444011646665443557290237600331959223611860091181471619300289076075007701559701187334082358779939571739233373460883074761573997065924640321261861580043893247710136867707368405479707133528642845167684811892167704317534705127905831159461241798463940611962359694081085057341307181970950851752862191519538491000469525410786692762785311473332898855588695603941836224056010727386651187075388015353347826223718408877863803643917609346676150566618007829532739903784165802563443808533508755994168386237370940761686576885149587149898198053884705929306512341116361693818649736932553129470921229361938165668919253216842333956217259337025226872307147134795219547220236587110338132108496374542796033149546242068570870481908975119346016787109373)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [27666325922917665504982516741220872,3050424506805154581182138690073,3387157494937428491864644463130,3152895787706755612,302259497341747719458073202,92450550317743191478670312161706779602466531650165,58441194949686898076278,512428528085625,5040556489931438519799631004124939291076373118,2535609513438380744113234324107,35274372424054317787788,50825227534303213242103500811527000342481417963775240503438161,1377623212498373719080254356883194757393240,18466410986466946747482953167751814855688596318,4594223630059449184,4269832506096921441,51428221706615113706693948881168258066459139146190130831371106,27747218134252147845988,3387150244924393752633693907814,265991427100954327112657768,308311653612226236653710185,19797890041791246993900453969013612,261155133526670056931208045,2139353838155034741221621410671,4107742508908587890,2535609513438380717723344644979,3109852876785534289533020744564,3477168185889270645,4413996042079153017,2179007819424666690570567658362,4683863145459184996104523980392406099991551334970116746108,2525689064472805861821340199806,2535609509748563508813944892287,313126546044700558807411586,120903798879048162997316483,1388520222635273112263164740024687335877553,2535609513880561791650951244725,2535609513438380735317409573817,3837508939080608698,265995560126508718927522748,2525703571582568847682469276605,20690563683795981453724519863495619,169497097697633707674127224990917897159,742390227964739044278760025600407528111622956007992268,93182014885527433990323958689519507776358231747583]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 266595130497655084497458374782574677965622375281892675906156340168070774308548779175600156739081362457137633411811445231199336754707930541546320712447295395465726724381461782947653475824270840863105510447953872280979287350311717010350782758479560337372527794017114026717572770728584927458779407553659118917058098788071902091584969991170591183318690224133520948146034409742759889309665125193380296388401751112956347133043255078368500542995581442487283089466614840182240960477175736249272146169492274258382810525817529007802324400122504984446855890052772463500971523769227092148000762309942448014967886635432639797990867840508022851407994567791778570900425088354492396260874330791374376382655011383890341558683345813857893467715635524817166687643682478005800352264554998866339052900333990363737972936510104707822962309289336599900282408625870857075015738818960526274036157424615275522241927814333338120186947185699232660209592215873616389725269319090301703111187086314839779412263219208244751023113855688113802733854962529095193088324381019559132586949503785517542173979359603587541654496907067704064279472589506715069612038061917849510605701362207852151386860656383316113428280634780498894188555254699176011072949193590984298507630887717172910026101698137858568095012160405813391775416366161130571530232523814791703713997850345404590330823594982798073361151685227827225286493671997373905520844058300787571770208997243037808153294753744901603308037540828973173354670040093115123920628944805382109474422120140478044382494297574693789204484937224412213622362993096677141609805904893713209902312669319635144505939969704002674396408074782215935058854324650737731417958063019950778231929423396579859004069444515626159906459719019988064038537307589870278592174401231283413075328390720259478735226523014372890588106916277100839405619228454815579243701675419217899551713128982171627626404477443695515323859563513097725365665129031984864353310409770041758379997644290622971980321010165213891170452750187121298989370458820238084816306333786245796383279169860259921180589054865918522923363763066275194111027836214816227688333332218861170026238941230534197929486705668225549248719313224693886892215353782132106523410548571152019453385363369269286469981245600806972489983406372601116459109291807831547187201350655312599108398392276280875999792017323397106892599631822066388776254051029265452808570110675298108038858784738157345407370796285705211479478071289426708841527144397725338654280060790982374572884161238226080115467881429290648154261934398360616920509311776911468791480335796030471126399922782262356731142531677166493611934543299958758566126554216557917172453566152235056531658161992151652022264642716843117664974554455174079026983731820709316847714665807632136857054031909658208096084240653676259731928272634259426114586975302076416332913861334120651769543592962426815283189471737417270277186164915490888903906006928498559467904528486965400477720865449785)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [272036794086725628999674914,15209739850620408682285936955627833637412154553,308313424697795897379826875,5397281291516832871669747691206351211077643454,295012731618618159744036031,19797969284462345950088678071250112,763347065942240736580378566510382995678495300995722501,24340010744287881665600222415858964,6253339157256301770884598423588577691625867621488172674495,309513495017317664118582741,230707494349657871770058241533908785595290001194068668350459115900559612915199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 257485684672903740296179007356058991484087720629525367792908269149965088455397733252029209743910897412998500008452754523073755508377828058345638623534328539408070670017559570889262743772949152885813809883024968849697530881472920068017925754966028995297001881503868665056846697004561053922229391758742581413495497812779081956156706203877729106188601395227973032268069820725668739016636097781865870314628829036724001180339081855418405775205296765441058434376210171823302001263648694194312111479338814128156840038434780066198544906498906963481989897167749443572649520545603546100837207715140354639743989590441836437685665464555011706250986859290483029852182652967523918586113212231538093109192475144027820943305670305556233510861246281798982725165244987661086242646780551539519672965155331460205255443182150288162619855490900648162062575774842485360945847476562698562705982932947240766891375862974230191139636284226220108887565478427995194506026977933937016679918696897646483456127156252589386968626849201318408440419677156860403696952768853136568777623395874441796371075829152101699629744268617465612281106017289838197534000735730309877944945331393786309659237662318681082618489113399140391187172068926984690790518723028350372958821681198862156161521819655052439496994904924423573208459068005910448292903253046920039634031349557346791736577727370158413974255470011396774672622240186896303248139791420709922705512671172739661450731367199720129482066587967272104466398477788138658740539467348915043269259540945536061367458240086824926591618877823444533911224912607285073648441169236941160232061337170786823298597287652194419812698091109070895104721787139431391608025899343772672178839487329801668810518331545652571056666471167078747026517739431560300187893249065199486059168128566224871233811913228444713529900018198447388407902014197592499077377242675794708450680128603398527351012500506599011532033602374558988174372471245251679378749257662098214361011853460394328905021074353569425386008210782640408868665285892645850466111225614378964366373680153296986908235883090545696780818321865694198636140301446874098518749140845070412390132722290377482248755111155900761756639853634730841985241419883141373290398861278892707231623979968335829016347800757224922979435576357385298231102594302024816902620577358146499433391656318655869662311651033593794869182028528001476295305722913914978433411781133872617453742788482214361054991634816307372652718585349748662530656884546926318075256669127800117347649173811588583439765447321452463470286126773806015451658966640312577952472767996191393481380679984799376756565759806482324576709437494901866582463921849292333042096230675336724861208124256724570706504075835373082668022408535650774326501068570055320548904673711253767170383471001525843091801282425069321759748735676148)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [763347065094763337289874331164131891373451209566006828,5709649635920062280537047598425715604206923312,3377255186353266526451082473012,2535609513881156660471224086075,631625224633337783838457141342288332074801,2416730996873926539914798477138,309520579431803472500273060,37635916076618324094945,37635916048028336599012,763347065094763337289874360877110981009712244847226862,143573987109859426783292477270082629617,30506011840789780482643030870503410,3260969004756774899,295005056854177621121871867,1393966071762472675690611536538784031059967]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 747713639547436431299698032602195933147140938596612255576374335658517229390216521768154285934889168119361859449608365959973926389887560174602638467870328415098775615587863094702015945957658824584881801835093643834910319477945970128216857934603767824363093914971051185825875755268729861664213505102674537976885407316176306218359030027904122688413223162814965658863821190959701206834410649648579225528092790891953779943854168500248349559634057219292630113283458408442596014524971623258070546841870725874640787330398249680134002678094156592454356908900170182613134753313490111032439963862526288979477176948749809146356157935384242241587323523807781092028742077284674996917321234817545881018708327987937839354488790663625898164879927343215159512115495910113063172182794628619326667713177469893607790095336077031874686524869692801690833961834392950033673669529847243139134946692215446007710778711702113355892139626330627951019487319128863072785446527924085354235824342910321581730256197601156187343762633396499638217921205206569323886602011034310994239092344744959060297793317065783276430740160569939484048368244689691002205581862319977093215048768058165287758356454490814766584996810321092941280720501064937625577756040078320090637154502536213292265957572518407005290210829163301294141617827834803116339887638710574764077841956072178593503325701670479040265770000510568624320876368919714606733179255844759081028369150910741567340709466878785801176315881793025524320206683332769370878423243325310298275170914915650373299593853546937200064002968763593087154808978057130229712822608300469306573789056041789736076069211781868398937559063980683140055233437145398923682544870229868607796027306972711129842005854846309395513275378446069843049933609529418578094035231109085162305408520741384587249778347574697403999632950269582955467056824757164831611903664547177385359674434009598494675516923251739121643065137359381449396017516875870764931261565907078631887419049639735661460943446190001428292839636437897530618654266201411131828101405019202847631999227665720177259200659865534528612859882991517161814428927490554450254386949407474869599834628768178322272700865648817013423895599291918873088530190964951581324498695288666523229675455368707543737682687549244340650956789424053146227576499783422466226596450247434210829644337887428016363181143113977291278029597888962489460105408229279977241307681166348339753573031063980979005294895014080287545463510520992354168520448839592278312282472442198846124353461198944890432758135611131124131784311127583850041905798569034344483084462193174514425932123870732095440526990253427292512573530066660293589479379041218215045088656295003798744455326972218887792608995531142018981223954543495471178520370395291760899672645123005185370032005152587503717597878492799024348126465097077170501506477979007760994301)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37635663806857926160408,1393966071762452872272037522319671197085792,20771713134083672740419935598293090,1393966071762383533127007692584784856625254,93182014782075602696517862690933690466604178681997,2228553225847157128276899803278,5709671412660369677701887191893852305970737295,6423311598550435232545209456174082343740190864,261158970827684766871892115,38483200917344733120726467460889668455654673567117105940400194579559808726258203680298488652967121831696727224487,261154690570570116933529772,16772022499487229543104469770582475816322150575,25962752021863695313028309848731824,2535592584787088904004961874097,401548312415811247080607826151473574297346492370275058325970366648,20771713129248412454085742837117114,2525686645587860679074663116990,3693384937730355391,3377386961038708142478320349379,308311358410295443220345028,27585225991437814779633172836823237,27585225991437814761618774327341254,170161873994446093104884662605880504523,631625224633337783838457141342288332239052,35569538438201992589518,37635880019229707382992,5709671415985387214280922161650049456648630481,3333000207026237651,295011697790203145453449430,3763492480381300689676313407703,4100212171066924124448875196632,4594197233455870169,218001829662727834747721229707197788378,295011108016880720856887519,295010370147117771401081056,2535609512847940792173610348771,2535609512552396497619817050340,3405132584229155050,37635699906023689302252,1393966071762264641311226637231107669405954,2074530805198493423313047895227225816641826,1548316447457829835764179431199458260326709544275364182971981404211527643015878569628049027390,4090296556919147956344774668607,3451292826275394037226711548644579082066041594506689453657917156438509,4961051487149672827289581685616999920591305232295047796482856347972095]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 207465653295515543546173343834436268348986328178073036073493635526906135714907358917263106222450188744843040528509285541493900743075226290471236358212028439124559837738895505741093779926244690991729832889839283872298924574052594025605232771896775334422962127078200455317365041273458716035836531040508887236664058194512935498260954793843646878964098345414767325112180914982868834280453292995278359903740695050647917287429568977298491945788850230691037493663291841553640212355061111243704940078597329310771289328014050837621813467749049567700561387917891537978456592384203333092557131945237957181395449181124610167789599832021408802089360654537684835939221719452224047172718596141409252723798923185486974531577389619589117689852677309721643883512633197249884791650072493210970933481538116778948754620827725273262607686303778266244425499130315856672910106868030443292024236372521187443673240229465798397632901222848132131434011758111019128409394373639463735351445713644940391270385192385019494657601790604810339525571366851776522815466035617176023320090466743998385061889904825409752155136411710849511131317955915908419832576975488120357680524598334432433203662725833236754673283313469209828026146471824583665433074418074722381334104534694708794835213367680779177375862451077240895002814352802370875851055890545334344133975492419511497363095801804250445982727724029232128772980915093985989755086599349287230017906911513666655893273306982832099812220992604970859876898259645939931661728808918858239194056991385756976757419516382526443941211545383900666277052755143063659581857817612226771030730717470923211062885735908814509893224238534067494913367844623703934265032814294917992549520431742097591818055549623711752495238826062888258460686423124502173533407842448021856746009934111140612424285390503406705735217505252105213475811682486641990004395960015399684076260737752408348688179871421891846867149325096326327480994093984629814863022900588187425252444983469247117412865508079951552360497754614384555229043397724176334630814371481249526343959448781189315474952042400715714553340261277594057637395966597872469868696563816883485352619847627793675994469356791261640646918186711239860419990329977999958682757868088911302104726642731039646656710775787524603817261142162677149627377033197539144637511093479706031530007855124529874713665347502277023523365382579415287383206407310253083568409043982549636213616216689130147202009090471300042798936544541925331557397078929233980972271601482745385594659163883928177694102765189702506000778321323007244261236019933236371953205799850581460631580641152792397727803241553317395789906368972553790210318505195919522018385673629613592596097127285010758794633060000323348708170542700101840264826119548346627525806474970505385608924389787061812717333743329159508085649923396840407624837503484965424597648325407816855661582329914647156985747825967481493503173892644505629229236)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277865072220862521832580435270712233718323051579998679783,120899075936034172304503530,28883300214535773545686455465161452,3367337157157936372267916505837,3525801946881099906468215403246,25962752079892577412450061631664890,421300393832445561184588796706798759488045609907370305730841883579,3763488852275532122107911189436,309521760077484973330576318,28272990841080372289459533175021322942480222592663676973421834950115406801,1290433822012900027748731151259301368968146,37783417958417401951188,4697625009108917489072273824110762260527609001232143201540764053119571678490297744587743628586732763346514929,38483200973347375119180787212620506528297757929985389121454630089404257955543424564100210653864728228717645411327]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 371428089199581839378926656073683606531923903542798713290156244779935440963695623754016146148684599907296947994375920522939826501396177282476713554051249354536531794074091564418744462271638797790075006911856604406351774516463553139031725873871016907384938492528243581022112186771390696302874919814952343187907067978363180591184465691478365774407366116261258653349246482323475869597428789419658949606459901472819102041062736286466440227014387155025862748195674563239419934965276568486077039748024184729936460421001198895267507907567418894136206979996662842584948260032837398345287857644029795410772186054479209805263292883821816148460401516136514128640595456854567825350915114437513210371282804057430999840958257248569097716529407288940355615997069054394240572998427475191093243312974887904167923652130816799599690579313669242459784666407307607133512091554908996510615647222091812032754442370299882605703255372172587850220721390157336725129030860381707179467242198118341482613399131023962770033834765324215010594680413687388847271449643944508274054719646601048786024061155575930618668639364042387363400791518995769411545090295231608314648284887365411969334551205214138022488635413971897318345763393589135319062865616920993969004303929619046618546530029571357355628837525353456009706907782617597267314101609738168748575662314048579140284379161797627439747554661294494494576564099625279598399685266266073983857104521695142123493698753969760970404672038454454952517637515728435383801683843785722838293602274028300544069139308171274336063090618657675411801812631573128061003870272644382430122917401493506890114520031681630967786589907856304559823038066299971171572115278710336952264393838100849782497735153331076207841378603293625880979870215551989473861487740240643636834960963480702899287594093480474581488844048509387211667869669394239628469073152644317451877459413307272028797205118764752533274310502662776912977709120913699194921536789413273661483310750988493546423949140294596439077745860831986379781428989501999030394718557100298378910630655586262652772596751269802770087114096913341348652231017041788208813900080363038761339423097843693459285249974578466231974538487620222883145638475778622904107741588604878408464652802134431198919670600117681470639816032701530194959732127957284525432322994529805330380928509850470782830857946335532762308915968272456051819608766513116480957716086649516599319292405401332938483456917315080517976617228523579712711010328732388303098231953244369511498740379891737015276515082268340978423033860639832125314869954405192787899436916261776995887841838288849068351298057382594007865914187370896486658677924101289629321774738609895247419094322604126388217463032951654046717145639006585466623924172411703525656218000879022155811115511961358333)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766340951198835757052582570954116101442373022948996192,1225162753521036317641282079793841608307816,5517630546505467820640978777300755036437322575954562921578,696981374021653712680776631060793294468203,295012141214655439283827820,26713858069393739002991,130939343416618824950044408346765571189,308309292032646025866490999,3621195402294604921,327668424520828,261151591571659518334743677,93180765891327873409057378961509633003461857195137,29856974738309073029393002677154949,538787542873223,116242429064,20690543876752105810274801710052490,36602664210315654476940,281711595204945775912858767,265987294813891301225673873,2069037098021378679838680594260784024794264,85080734133488141592878647091749598362,15254164748946138554231537517638820,34831632655246777529510,332092512810151,433248119993512,20690286353790977679462890070586541,37192869922289237243055,37192617700917553018033,272040188702045547884983474,19797969280835569518417393873237173,3723878398533872701730648798438,208709485307637860243042913879870747920,419648862546344502947221479736945216821390069037008129024999503220,51226667791301817690652562420815824491179971144800330970183056,419652076643139349367378179513251192203627569725442204959974831517,33208084960996975359391,419652076643139349367779571126820998549662439095462183339291260350,35569466310229545760191,20771713130459698934467073844196802,573444380758802874107700294645456351512291161272515557248572062646467824007440044726179191483177902421503]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1471829731732304913940474984265304657985136880645841322250711760130538814746411037541746846121486754817674240124019135808100171617421832261683628231136207459682886844389483392974212230891047197577929075034138806608738643132629050941995133288915272924918958852359491921503812873274009252282989336090086683802279389950709282050339492074672913831478210223627601523619232775503505162229159524840990117145009536105393604338229163059718640388044875462537853891542580010064772668053525353945564053947584193174323758511342865532299631123749533227724299204959097526994479932818773289239623531793676405091508137333391904993010231774851162338327946793496518958885734243939559739012266172740447707371531569948164916078430027836490363639272158396302940357852178270724265124699694189549442219236746661062045603671958757923462372880987406027430959802744971635791289087566378987737013416339431637779380725324747522004981322387375998960857557377590277776817900041227640382760564486368378479039097845265798579891024037963292559442180427681607802788186172443786610820121381293433317179744226036343716970815605472917571595543593940560583154453464870993840989807616289788483976063037062951600981582570266680514390009472175169477822473150862908128566427837920719021107462708041668354073379395157999499476752028833955935837700477158266415329424434490547782188747933245944828255576214311518757642695231047258014039861622692966963104946041772823030506923540309312144042407089037641764920264513705256008706642007602605457430906159111715170077793451922454844733316663889441507677294843883745821786009173932137708602830462941401630096736858652514033103026805768542499164478419390947800358262467903036618282918963056868729639627648124859580600990000518025141328948051688892780186614023783290832517749857831477005447467664641115251142984696816959668820181076143232018438193201707147240681329693429863827535904441365407560213877332237526198429132969202688283053774640160850616748644152848220309520009999082042006721182666437269442058618629565935918699456427511691579372500532521220812160920260819235604710518547119109224557841937187865646775634497162451939868976631350117134270256296997130435915120860326704583037137034651608511356975072432157031775403491466550182557741845278793489092656292210176927774375824392321283069544756005281494021060315600711459883242218369577064726299279437052490400760230106489065617511221934910519472557816176959804836413121822611635512909633731704433642551437156786504164073460960384095253513215990445533496098155005313902787896994446428047621052055234565014224931183660440172468229529882073471748043095191050990901845496926196815931533130221824012766397125862203273439594257628822993418501652673396256263270151959705825980779872699215532270483619387262810683051698451766752381188963760933282765622509589253372937812243426083481223901857819584178835001756094577924619327250678329)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [696981371668339547112164735780973986854431,51226667791301818895067028377946992519859942118720447757563677,236971303337042981392004894,464029343233823,464016995137312,36011575443127452579619,295006827147071980487456549,3909313615108519720,3909335605877946155,3909313611885721390,295010368921859365391841073,3909388382436472628,3909388382434506551,3909388385120892730,481642735679291,3909335605878339390,4017487970317317952,2720464469087762243,543190959208261,3909313615106946887,3909335605876373322,3549128999011891020,3549129003306858318,30108635455094245341008,3549129003307251538,376348697252125282969011221502797303349496490890505666719696890817125726435157,3693384928871462743,327677014587225,398124011018080728039160861734953839348689238665344860,538792912631646,538787543922528,464029343168353,309521022117658833593448290,538793987553123,4197618765568030566,4197618765567113065,3332927621004277610,3333035391398328172,3909388381899208557,3909388382436079471,3909388378676410225,295010370038993982719670130,295010370147111172987041651,261158675986180504375539572,309521317409705596817258357,538793986897783,3549056431244457850,4269685152475920253,538792913155967,4269863279803905921,4269929250501572483,4269685155698980742,2416724942208124122881864775562,4197601170159843213,4197618762345887632,253900693057180352771143569,3404994012745971604,3404994012746495895,551988125054873,309521021829217316309448604,309521021829358071515527069,393660598138782,2792522055609628576,3404862071351162787,3404848875600492454,3404994012746758056,26861179837974454253483,26861179837989486835630,340889142704047,393665700837296,464034445014961,297428516934245598341314482,3188794843964258228,1822441184408178196353467168695,3404994014356584378,4629973125887440829,3404994014357370816,4629964329794418627,4629973128034924485,227298716170479831587108809,2900529283439933388,2900529283439540175,4630107279459366864,1584749446703605406305039693780,2900458905031948247,3332927624225503193,3332804475701966810,3404862067592542172,3188689285478365150,2436561009454662877050690353120,3404862069740025827,3333066162691520485,2416674169685748197033971169256,3333066177724299242,3333066162690602988,3332927624226420719,220749432961246611762333063088724966712902475958565897046471908493831266514933,26612115992504192394536138495113207,4629977526081435642,3404862071350638589,3405132568928991231]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 52734690487412109401706810147217622375007448896714431355544220188869985812224468824447812264272642247909629647951269855769437994784961281467805388819456553501551797181339731133985797844852988916074124319439327238756003068490518461694567215644981050751191143802169565448808294858796409812681006073722986928397730920316171834674970277669795552461116515872808292234895305839871007618935490265972116722488811149627655351785313604735528909529592988259384929302461466842968051121353020272310976675057929853006310258697722938952391735831396200234495358139264950852235962267356339177300008804444789922234349083116467349688023377462067817034035792783083635826399273221259568962050368479127264869421551594970827018293675022517144416285325025527592033481347632546450132174615075031140957776387235714792722670397506011315265890613297203299013054923015073260469861900354313003449995970601318597157084771506092669597992688198641483359076855780118348735678182759032839658419051687967003969336264192381242157780222950647006685316645790655291180319202202588835567683020801666853359714710320605359764512810721156820093115536061716494071394913135125390596147874583742101598338176882124214041218716598800934917442745819487744452053150314776554491452393333578579391842807638468632152864971674214386281270460898107011442808161716272005704083075064124206438938793779997452618805348824808935140319675799858128345156832541561118674986536507567472941312199777660116392298016668458001689976533084650109505113232331421167657233311765343170626553734148926036925058107969233229771215286301330305485112462318371921190956076015587958758911369483832010954474702988016025017371247480797683621383753722612711300888697874895942613277830649439034323795046012743003778725066262247372689824732892167055129195882411898284356947708615185897291987972774136106227892771550907744181157318698172752866521745158316596324462606667463134135813921169192396139813069476652298909718675886892932012448449601648832547980105633009411352027074327960172969676622684249111884620566861239759204499816288275895724845499560120421433949595340043520676866586663060315176283112055666873455020583701565316951583868252057738462719701295961401830731732652942171870721837613728430997247073040464534447330938239065851882166305810835529101374585979686018235009180940253827644353912821093746068116273803437915941318503250054170431222675266503211193477124421288536902773796540897257713970604942429397619409566024692841336979352862202377423951151688190489398469510570641264731778449111961560168430508223362803355633234222846744515688967973610216601149319055351585986766961221069492282898367702989694838650443156295282926868331837796036337434109915626589888509704259142916742889793458146134348420483982858731131462286419224330546547765540306710003703569169622838249464906652127807861359754778992873388219090231920740338353839223632429545653851211013868340793187327819368676083138736792795978097653015578782949516968324207570192320493290734698118490520510177260052557188227606718690814494327299542147488199276477070984835915905113194346734712538555580429747964587424995874089018016049490549024624943019197804)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3404994014357567488,3404862071351425027,4629977527156750342,4629977527157012488,4629977526083008523,4629977527155177486,4629977527156226065,4629977523933952019,543192569821204,543192570935317,551988661925911,543220756854808,3441027209423042587,222465965343991384744146972,261155133346521670568654877,261155133526670053709985822,295005647204031185825708063,295005647204097173703243808,27747218096864454391841,295005056800169633320155170,130083280787847178787715108692435880935307416844325,37783111678449780799526,309521317409705588227323943,229723652944902799149250600,20771604159083880686265386021042219,309517479982482315373721644,309521907705524752689805357,309521907705524744099870766,309517775202462693835421743,309517775202445088764475440,309517775130387494726547505,37783219778036588034098,309521317301597208548685875,309521907741557939702282292,309521907741557948292216885,18644816946061349412150711904674956044150126646,309513052187373504032684087,309513052259448690256656440,309513052259448694551623737,309513052259431098070612026,309512757039468324679858235,3404994008987875390,4269898481625086015,3981597729209858112,4630186451814725697,3404994011135359043,3404994011135883333,4630116075552389190,3405128185109559367,3405128180814592072,3441165773926578249,3404835679313475660,3404848875601016910,3405075402644666447,27893656907024627021905,265987294922175630145370194,265991427100947726281357395,212794558642941571084335188,265991427100947728428841045,251482546378114711788468310,262354761052225871796811867,34831632582670418065500,267204780931709796950390879,267204780931648221076174946,30108635455098540308580,552017923553381,552013628586086,552013628651623,552017923618920,4522104459341281385,4522139643713370218,285334240503034159461447787,4269929250501965932,4269929250499737710,4269929247280347248,516831403194481,4305958048057800819,4233759698275678324,295012584026615990945003637,4269658764196853880,4630221644776749177,4269863279804299387,4269685155697145981,4269924872050849918,4269863276582680704,4269863279802071170,4269863276580845700,286545526587043738820196488,4269924866682534025,286549955228785302863788172,4269788517574785165,4269775323435251854,286549955228785302861953169,286549955228758911361661076,4269801711714318485,4305962459794520214,3188794838594631833,2540322667446679706,3188794843963340956,2179001769039697793960267757727,2468265085219911841,3765255598414248100,3765220414042159270,3765255604856699049,2139341748600321390945778546861,3693261764239571119,2900458905031686322,24794892297952102758580,24794892297952102496438,24795396701117885364408,24795396701117885102266,24795396701105000200380,281713661005989281802795199,280502669871779273676961984,309520136601859309996357825,251482546053851139497539778,251482546378114710714726595,2540322671742040260,3693261792425687237,3693261792426211526,3693261768534931656,20810305314711457544396,30107626648762680129742,30107626648766975490256,3981522957050460369,2540126954376935636,30107626648766975097046,223678138114762764062603481,26861179736819384498396,280502669871783687829600477,280502669691635288582142174,280501489100014571170838751,297427631382417280946878688,297428516826132819005356257,481642737187042,3981663682461055204,3981663689977641190,3981663682459220200,3981663689977247978,3981663679237994732,3981663689975412974,3945494157615577328,481642735614193,3945494137751353587,4017692487533476085,4017692487533148407,2535564777426914143719394916600,227304030166014491901704441,281713661005971689616750844,281713661005989285024020735,4143749286165002497,4143764709392562434,34386910944130993797382,214005550966207418919860489,214005550966101865803593996,33945342142012089973006,3134881389465745680,230931693140550125918075155,3711348761387055380,4215751927169661205,269622632606906276981487896,269622632606972250363509019,269622632606972247679154462,309520136673969689182353695,309520136673916904034285856,3134819809297479970,2416686261009979831313793169700,2416695927988831702742238640421,23761586234516103379238,32173914026069122267433,267204780931709796948556076,228505427822304281140050225,228505427714204695943625014,22286062947366245022010,19797870205722967851824703669188924,30506893262559937046592414670403902,262354761052225875018037571,262351219097215336421570888,538793986373961,3981454772028717387,3981632903649835341,4629973128036497744,4630239236962793809,3981454775249942866,3981454775251777877,538793985325398,262354761052225875019610459,262354761052221473750301024,262354760872077488655481189,538792911583591,538783247907176,4413934498418932073,2047282951019700642847627651852289485486442,327677015374188,327677014456686,327661982071152,340888605833585,3981659298641623410,3981632903651670388,3981393199377561974,3981632892912417144,3981646117386991993,3981659301863242106,3981632903652063612,3981632896133642622,4017696910007613823,4017696907860130176,3981659311526525313,4630186444297615746,3909584125302159747,3909309213839210886,32025871844267962448263,3909335605341075850,3909388385120827789,3909388385120434576,3909388381897636243,464035518757268,3981659314748144021,4629946733313407384,4629973121592474010,4629977519638985117,4629964329795467680,4629964325499451811,4629973125888489894,4629973128035973543,3909335605339503017,3909335602118277547,3909388385118861742,3765255604858534321,3765464512067811763,3765460114021300661,4017688098882206134,3765460118317054392,3765460114019465658,32173914188804359436733,4197792511221316030,4197726519855430080,4197862859297274306,4269924863460915651,4630212847609854404,4197862857149397446,4197862859296881096,4197862853927254474,4197726517707553228,4197726519855036878,4197832090420263375,4197832094176786896,4197814485347744209,4197862857148479955,4197862859295963605,4197726519854119383,4269924875272468952,4197788097068677593,4197788104585787866,4197814501453871579,4305953663701498332,4450068862515034589,543207871756766,543207871953375,543220755544544,543220756658657,194651372189866627919559142,194651372802360576362199531,393666774579692,3981536154948090349,310712679785004512639498738,310712679712929322119510519,310712679784986916157438460,270832296512522607349709311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1252380449353219067003531800399944863117032484235225382429810761690529092187915618475153837173133210274112657231936305808306707680486082646896475204728581777457592666625923931668117218466485508616825152384464157628905892922811386200445612379802931855140060647494705591316044722293294924115137257878177564124391145150882361069708372354173005813207426356557682631093260342638453307898443054503394905061278852782912768922147393170061165294374406841248859490132601566617565898393079899045021825716881032080215058231361555085211479255345459062943004431997656429681660386505003428070831651892015907065598976284770541350169198568532791808522837136101917408611456696956674638058697949041097199301475726944987691315374373218131177418094509172901904244491176804343281071456079690207551328062643723091657692100193937167889545395991576865962207894442986624181100744401027486327639523631993854059684267780631663444878962245511419836615166100332340042446533169282094434645036247721473604213754916292506132284009261625996859857649642159121519642641633781061270178494362129751062909123300719872539873483022976345356227086734563721935705554538693569027765982670147964928205116280450479842039839151997222563380417261252813871760972536169981627716125273374226729122084616899360053471801441824741600963053293499808772701157878815843733290767053588630759791672335722503845179184454529031442014700997991530885452550564715792173415509522465937760886703231397182088207946010422898509733976296599455010163232364798874694493719254757071560646590704803328781373647423144219060822116196713221649060707292850088772225990149966210815630698576023519011644819870948128314866064908505632729320165989832031060180213993271467151688050920637097998763435686820113938640747670636290145606519268826973668450951569836118857060642301559070835424755239668683262968211033441277843060910808183269718548156166605777526214719965967250644373671874968547921286088166789649466839320705095451302003489345241971393351552724189303893616913098173150047860994660163722473557390051091247035880644748372212069696510444090652015616220384467892384695367822699710329652301531796240023282428405562467871908607853315374906672619051554778757869965941955747478174045555241329648349739003413047866202169947841554051265394745328537507098261509912557435265873191890173453556268281281859809269489902522865708992014644457804401512762539716596655370017710531976844891635244735826739802012668466444217316361758247842146102897863931956765752839922224182340185260308720901219420170802888112769550532687089782204436151971779910190001782372120065500385023990449421332943079952536764178047819593112706382000189288200245264117947556927788260544119779447504322764170788495827898081809388740770250039163283419361882971239750621602042804760523574404877673401268366290931604122933140450401026060629067605936469025348585242581477302270136320117002148454421003134194721903279703133437824206167663111587431665568428674331060860972012735574377666825591782341852697996372184715239343418789382996002164611583634982782169246631327874891577390313829871713431796111042660602132394439291261511407506564956080993009972279569374235187055299193831392296364348829636935877000472686077808212483937931546355030304369407319086068855335207322547570521861773406664718609353712368003329008360091024114155082000113577540761309431153142547452987229549181062175089110088622338940464949998601983727063075551267555717916857633686323813997388482439405591220009261319323103978998771824926262885513865721682882994451790881211936335682490709293872409509438732502492118853979933705893022475697035149672411769945282927924947310876440930737234293523137220376899196178346133192347269101418909741801311191227026503278096329800067066969997993053401363603220461633105264073682930349568436107020229332981614306279474988481826556532856306974590461)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [269622631183768794732411392,28188912916191249414662,3909531332636326407,3909531339078777352,3332995813542214153,3441165780369029642,3333066177723906572,3333035376365025806,3333035391398722064,3333035376365943314,3405128181887941139,4630107283754334740,265991427100934532141824533,265991426992848141084932630,285334240503047353600981527,285334240394947768404556312,3405110588628548121,2900529273776126490,2900529283439802907,3333052994590620188,2900379739120744991,2900529272702122530,2900458903957944869,3441156977833556518,3441139385647512103,3909478559836289576,3044734649991182889,3296967015181072939,3296967002833041965,2468265085220174382,2468130931916421681,3333066177722989107,3909456565845637684,3693384924576102966,3693384928871070264,393660597942841,3224940212033043002,3333057393710479931,402469307431484,309520136673969680592419389,287759176700890805498821182,309519841453954130643532351,508035310172736,3765460118314433090,302267467199971058545211971,37783183744840985623108,3188911412866333253,2972668238117616198,3080825021809441351,3044796222642993736,3044796200899721801,2972668251002780235,3044796222643255884,3044796213784885838,2972595670350182992,4215745300034665042,2337513710559445538330243381844,4215751927169202773,288967807336567059718388310,3333066159469378136,252695900208876776013216347,252695900208841591641127518,3044734633616620128,3188920201175382626,3044734620731456100,3188920201173809766,3188920201174727272,3188920188288907882,3188920188289825388,3765464516362779246,3765464505623526000,3765464516363565682,3765464512065976948,3765319387536964213,3765398552374164086,4197814496086473335,4305900887143365240,4269872090124401273,4017688111767108218,4305962468384455291,3765398553447905916,4017666091201018494,4017688109082425983,4017648513778924160,4017666099254082178,4017666099254409860,4450082058265377413,3585298547746290310,3188858635233540743,144901349133823219849134191889670355595,3188933395314915981,3188933395314260623,3441156982128523920,3188933382428441234,3188924613448317587,3188933382429358741,3441165778221546134,3441152570391607960,3441152570391804570,3441152553748609692,4161781306925267613,4161763684406016671,4161781306925726368,35274102256442300447393,3441134978205760163,4305931677227498148,4450082049675442853,3441126189897169574,3441134961562565288,4305949251964779178,4305958076243983019,4305826106662468268,3729365358919301805,4305896475406645935,12982267467400806311717228552010417,2079920626715704056644019042995,2436561007091750084027724610231,34979170574622059412153,2436527152446596538720227441339,297427630913880183925652157,14442541505098924770530442886298304,288960574339203587943447236,261158970269240612908382919,1862017788374426322114429467338,1916636463795692325614072309806430837291723,309521021829217317921045198,2139411874859382312565744089808,2535586537648440792181857598163,227302258882196275537263318,261155132968157723046755031,279293744088092273029692121,34388009956585591945947,19797097653767791632988659221412573,20284826289905448847676945359846111,222468621639056402794035938,8656304124435110795894499338325936750642453065284766644963,227299897410698060177750759,227304324917506126621850346,253896560878381844193491693,295012731402221048802196208,261153657138559822728280820,2416720103701300881718806067959,309521022027578026697702137,297429992673582371053255420,178940503226575527728790272,215210638998255837792582404,222468621639056406016047879,2139341748600753815682359769867,261155132806010540784630543,2139339328978659500904604515091,214000090081355298722167574,261148049256180663871879962,1584749446704686358186202905374,27303343091059478248224,143569605772624238988365413941470870308,280502668286327467560155944,89161457982718273548535276255307956977545301998379,23761730499256014093100,143567333845580147722294597092966447923,24352170440183073258293,17931472532025100451799034669972283,2060181287704068120257170520893,261158971134057100184599358,261158970233207414619781953,227305210361248067991780164,261149820359863701973777224,33945288105393228626762,2179035627817570763241108290381,2535596211121753634608466639696,1393962747637560196879402538445858148465491,4413712368079190868,4413712368079190869,295009779653006064391699287,78926708878842813841770333590321084307782066977626,19960307770096206695849335431412572,86603829616416443156542834124597742672884288666462,267204928253599367701543777,571738715348881167388466147789533839202689903055485794,32470161141624292916068,295010370038774063212280679,19797810808792143845019493331155818,261158969818808070590872427,170159033932141251440337205470414125934,28041321078955369511794,287757109908769475543448437,20771623968550035493797628031810423,2535598631334360073257549314937,2535603468218824695829374122874,20771663611648611601989458031819644,37767555988345878157868626388593411228857068303035919899966339,261146573588835516111666056,20771623995127216659456479262948238,193440528647535644902177683,295010368723722972020095894,32468071220708540955546,170161468177813165923924059079623654302,288967954964510066754927519,170161143768267149908631502665356950435,2367204931050850553443844570020,35273904049691459271589,295005056259511152869817254,208704292347160039917607896424129575848,210371393944979154694847405,295010370146974803480034223,20771544684763355480449786313718711,18466410983133816078737676939191716969706044345,51428148128861814917894289132888160397200517691645869217758139,2535603468218752640433017273276,34536322565486465268670,34536232504485276040128,34977260795473318558658,47610958836590701757863986771334510530200086026225440573242307,1290433157317732867077861960576318361451461,2178967919116730649118830902217,261147459050506075830664139,4522067079435598796,34684058707055683255248,2535552680641041085551484877780,2179035627816958242905461046232,2535552680641041085551486450652,1393950783449644545547652123200559959686112,2139382852079341359376980786147,265991427100947724402310116,2535567196014765604528758209512,2157001440928145272649184610297263847467639329737626163651620483775468,1393962748205616195613820747478534190676976,4449939106989620209,170160981439526634759410255400004008949,20771623995146403237001125813042168,20771663582629964478425108410547194,309521021757291681923480571,2535603467923100116571523136510,2505885651211345836341457468415]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 888089337973167235833077056727683306176629147280057708798691747193588566521881352829378225017741135495724267687116516816473981087833964327718340369939810002072319148533176772883651059285008301095777258843248750571041546556158730361354856175413744882771304048060164946854309294475737361363243686996949086337540733621085014684894795027811737492951042665219699847908759156970721546088861317896074603974975200416421589790829875506021408125896382867843578246810281383992326818625984367467120315551213100762193109259365932238204359899000919823583806578967574338490880969868503187379670178912133483877895134867623091986820992958191918091217038198048964644334999164294946105265899005980079243135266458929486907620124768526710521442634286365730488659164074065629173452426616527930599716321035640213775130381805610024550135598963174984420275053802745268988049898783546550470872189473567026934492585515660907241001623820199478816089777554797693213421628642782729799394038175618893467811284941592996722529011531195250776290905649831879615784338717392328450774071746343738842261529644660072193490036256150309217416407593419547729448398521888773805975864549140814178750175689422212478932432462991835375866612915995224118651694731297518944747229306336880297104928353220790628188067599742361282793790702542393097921800847389968368045851875113379354846575290919427363424336804592319716364331766696108354325771157210134814351329538513541210831693668476124803908279354086141400766661295953447833397823069704965293596969492577797885298551609287911931694304910343395643889475027967296664635042435518189523212984093401870092123828118872376990989052328565228948810554459675107716390066672282199339285814666864872194142791283874580725715753745385943714165210279704589133516286921946130430821861260612913104280042094121946842138469851307940518502390799218743542546445601727121708355648248983601443167574931965435990993453763785644353614173312498939800158601775500284393857800471511214665577968329230647122524120880906200501497836100084709878020136292312118875533538560238775425305018429199496477333950614705420020249988899635787235355975016430102289281270625440183698726663756950428175973783835814333071308820914601653001929819169173341791698568843400083951528405710433147331168547656229842438154369029625738612773577058381045789036500733389217524335182760246752879078764803604331021840391722907616087360351777842707569423788751161068248133554934572885744983389178483531898911918946585585153514440129072717791542697884636758989839669704163876354123209826458473509858201777512838411417887155155905482420159131669171265597615901946361745200546179711434613585792466830487783427548336615687380799415895612536850228815238846400799428082718138075033748011169804496527754828639162887504340562138327309686263341238522594177464501928170449792660722635156488405925322726442039539035479691541982338120830656524254844690751421796703485323717441649855558278281489379086619985459719629633132682378639768778997895801126979539257401775137374289191861231262353088284541234791748298246513031137523879159387131134544226000395937745902652469939972306285065235103268846371774407709649752181880966327458077770843113459067688339415773947512542391442270884697647710746745238176937060812436711603551998607234072905812964078944601474949037777209543424650187316864701026920888238589250212935420274319486588223364580721421012829469246921410109929567784529293792415715199069830829747020232757929201699900771496783786080748045495635183496531882859570225913107231253128940669276066358521629757117952077331840040576049717212970374912087204112336854098331615761773575658082641963527316575079531911205483528513765051355893476)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [295005055701117575633976326,35124870803259837332490,2198842661361722366229431204878,20771604179638571621174652308569105,309517479477901026290973718,2535523666421370264075031690266,295012729672812405223930913,37044827386399963757604,15165454163532204073131578925150573191020297255,309517479982480116350467112,3765442532842060841,4269801719767415850,35273453658931121896492,2535588959633141468272687070257,309516888839801699788667956,766326697141670824161053948178173854396562969570524215,5296591966495459588714956684271319583363613647560817916986,24351954225629182442555,20365975776477002337445484609944638,2069015164136825738992925721650736446192703,15253837913429559394656975781248065,34683860315545277480004,32617572777710674951239,261155133094205713235590218,19797969277208054009418049148828749,78926708726394981880434603019262587193408478723152,208704292347160039917607896423324269650,33945288105411483810900,5296681761887254152742389578878975237116471953305108626526,631590128571868483804690291652383754040606526810504287,332092513107040,340888605998177,233958488471912458624851263858265832548,29856974723800044570442618959871077,281706577618392367849552998,2535598631332954807236491754605,28558900509164714169729300489092206,35274372424055123098736,2416744296533735573023362301042,2297877871589615669211180842099,295012731618629163450252404,1862244444553102831667122125231752873294968,28558900509164714133691718383451257,3367337155829680722555200912507,17850550866327872476104103329414272,2535530923371389792445954538649,92082715802,5397292183875806818220660658397561568998341788,44195823188658990586054941638234663021818246700727588110875923,2060145021258005555851467177237,36454964027177931062558,696981374021505145368362236227499430133024,15542981678607078875046641804230553934219893497185859100436384932184907733945056116108,649579388813152065047308618140487900052759272602942868,127328105911149191911687475178290835359520847339249135569816134335376856180348482708717002,9244396272065581524603407622872969174960772653374730157546,315249572007940827473000651328886410370414429343678071995444914952009966417556912781259821048446925464567579142143487]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3643479861027010349687977672520440499564521307311234922389132905858919698949423101354876153014940495769908087743665302609835734158989617807773035806741333491750061860576596051684144659058346249926395134039710467663121843371024107645234875932250547676913268153962131573984936111257699071585954566139031686659273330601513878543613740645160778337954983949325912647416911510282576810196002126017536577455554308872248089352516277968013776809791424213582449187039819892962345865219100301437355848885470261490793560882681511450733782420684554940386015127371071974025651723552157913024555555613923354050722277833253951285450226641360973441040591485027461093069144442614892762090041445850342076108500271312969718709290532934764210853237740980309344859612796126797272059037869469614260969753756218423084917453736324873490873452425293455984029411253863912463127613511374707073657557450919382290053482872103920387365273448855298438682548294266016188285126381367089975538326312608824813799410886669714510004804851686690218199929182289637526846607564824682883352657262198683935515324257544402507227038918535731298200607330214205208119580830122106330278582631562684649354132568086351452103496560894076690556008551210490360586498009879347566723837864563442887714524010069375980232995862872894763623437865134443186657124998314994140080652350436137779708539354803467447997835684804087258398723403739579129845545271615307438885582246648171659659149517559623076961186832302487256075873422747314655867318102323131167492177487606954842094069237378082644341509326444911971146764099603715730839601228068988127098202634357240356450466807638527894882033647036772898536638211396561434908701712178712814069590684351722040090101279112006399170705785401283685545932081413568019365145560288062205180030844154825833643612570026031945328512989956564163110502658401610443363620420711351627626442389592353604591371412987935071622668838158320896711987213144497926968478324610647881044738210722797417139415213978991256742838836282765322368662915645612088554860578675545061595563746713436429542172295015412912666589762977406687816447825945072513655707639580641376977703986086347015415036612265548430917845670473475348464482200106522705093973741983767167898358657970770091848467708172796729201465587721337336321643347297236218782681092201348755685696654059548209538795255949015146821603803879528938542474429379005701500153481939237316467985240165646706567139425912329009153679700690401292211450503084165304319613593960177948486676224492552972642396384644510291492260514456933192501206940775693025841607396135411289326418911839742866223374270867440082968294409225827188457999577697226182110124882297101915065528965016157579685945896497080850563751285691704493011641312623272202036206766811364410283449791072641049115797141301418559889942968300341928022365462775456149807812874300741239746787794335206910624626822592760340789930242448434755101594376810619612597455530345659840891526455221620227999547978848242340367828989)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1897336630689340627041736102834790874052835220883304743238603083506085494568140383,247843961633782423637212770,3783433712218764044866278080099,28558900489821163078004112812981865,696981374021534855929304634939154931465850,38368784734734338002386208560659830769809351678955265144635129,227302996751809671010336507,4215789310565007100,309517479045548845933936382,19628362629503024774915,24203155159782993575686,1393880988675272584596098899883222211903265,16345114913037968505457868338788825562909067177274521378849267344306487075,1393962748367885433997987246779476648935243,28272869498274265933829886854173981019454828033510459762171345881785057105,3733781919438559667073521172307,3451228621665224870208427434027633144862326992112451213562666144645053,3451175965519390591615078475013791309646167544564750939007038989156306,3451164446987489343172783390229513408192632665413691503947995548893157,21156272666492123569774957485094171028470425315337811890201650876965255292616744991413048211753453142716749248877324423806975]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 957660214599002822063189323179689601869276014301359816509418746235373313433798773196718880800523478437248102422555738671519747526342534211138638204221157376008917109321825686914305190314224502731032741890935703076128617066189534974524830598122786796166065179526253156132399669085834075826977807081628600422842197457498650469603826976004338182213482332864927718094927553176067369671823453261175142363573910336335049607453454428382999815547486713605826341462653296016798867118630844274199776340276664457428947280043675488308999569876091045659700826012277911408402454954854531275109944262778274294222254909468940743635363768809987221729278122722955419861903962395735864349196180123379845449230852147591102108881777252757871861970830624986346223468027798691605773971372948923629401987283439856543333504955565395275004779150190218008311404531287059062105636905086026694587036899639307128938219389283957697488523076910587328501992127142108752396293014505767348282375796811310541343873555593826105270151009943914094084235439319121158531590750917885126596236607048801511986612173541601052279884261467238503647590123109580857482325396477409771488310068776768267183270339667212746411418004426365589471501178611819759745400324273507297166350742774121453358689845382602690848533483595513863777869550558410044865257588674542045068971283102123890026855273571040322710566124908970355791912804251343270827531882914414894260715337097134224410785951881285513772149385814006910864207399292551575112312799620894086718983201077190568932427107293343177514665488121333283606146081701147952889019463580360465015635638056864755645693416325398581333754749889654260259529703248032993977799278782175705721073959377635014821336453039893474234352918964822853784597032077082416777717381550624899818989157232958782096306328629356177532718047978791080443842403598915053851492245912768080836078026277294003056533927583029227915650764659336347708036429726771179269826257723101857983888202101626700225423387078431838157534902686005826662474228227340174028724146435595860467275493033769789232072009215963466037969801795975011140759701120079409215603926298236197912417847872975725575650009104404940823208781745375401979588636914156173510639195004125467229303082072392990648492536542944849277638129340661890162916217567447246206982087372049202123314884490280475345694844036542690086270639953279461312523142873265810452155322211097269637201561263809480408479455275923727961329602977256572775558742927611595812215813774974817411604071467158882855463004593489114345310475917446970848403385321995603174406490516557064898369717959019664990081668613082722541495389718447633531029264108927352607485564602574978298522276948155233232452349686373250839315763232841244659512245391204717049085152437842214418198509685919877014717702021611324284479284179018745833557)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10304702164991035805320445764059314,3783299521305050677263940305077,562761441630642946116176207602053158120941233126555840,20762933619158691363577851056733995290080721717720756642599417150884167875,295012730825764712262680773,20771663611646397596335467165925579,231605272476368654396798377931121565604680375039113514052578998824243146244312,253228318989209752806616308317693296862,1862077027363117149589393522915,227304325025605711818473701,562767287681946225236836034878582276557763715895279859,11414543470510061488713050463543727162482803480369813247806899810870667321438972559626,114634506507,2305064878060723042142922833745004813845157337406709580093,267203747914057069894877503,2436553755900015486608018260314,122302606976210525231227183333777129864,215211524946524076824609199,3763492480381300654491941323185,309521022045592425207644594,2416686253778423729694073831925,15254972987513483053308414391003070317294010871,3236911961567781078700092260648514885914078384189780148733,227299897428573917000647167]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 45461049755528121851889818066065216813140157163916194663926308730211865191986619042322502519618971983730525753713981502708675446139308501770826347044887866406987151291639119618156433768150297671004533722829786029111411642857412146400187442316171606347645456808632665867538466837023812551251973351983553900734960588619260257295219144254646152707718302588889994075247613320832064890745941889772280578596267971127279964215037217372940302687757807402580577044909969906875499851955812268327173039886133765170569686418729454995591998977288086750862785709963283140308055296410594817240832345790712197751457921466597824157329533119217799408712740561066460450526936198093103891224229130291553225238752082632998684813225261259763335707525167181431271805536221630883514757262970596045941761487719138859553007055170102231416630567696740065205420600620278556257741675561912350158123224472319950518588544574412951546865132236521087878410000512298286382346381005960430765346256012760251819755347776042603279682363787521907520862346607627806927953543355226742599671258269758691633961553109276682010012907798251327707869002874415628909870700193013066154984227895559963705852228482416001044473769673643799947178758598021345303031558281305028944755899312919947387613893602050917195791396964883632614354202751877936488530153757492709018875534244670058248942162001200131533775369531974717679714412112595429430435166279101837314036453296843565057788171483467882191287384166177406398568869531201828198353633450327254308475904233402227807712492406652489271649384681398718547351718863646277038896402463292197054647849055008927979485916694050129893741559392288782064317719636166459547586868671293182710456816451902796787112043218450895225315676417059508324256837823475594494866770066452965284668301806352139711713265508491845981750179938685300178090271340024392846416620082123060978850327495477855104998731447981924395391526618073073712393012055509635643854070916327529375824170975644327548767569817455676647150013094356102490056527395626827973466529171221362026355925766768412409502012949741742634080962531260453956542837650940756073556162158176959304987003522980072805114910335372999564878462289488053577121544604465551005965171703047206771749809339146289438130665952875982442626907244705417526620077513066175590555374702924683782796506579726138180016078028341160574763817321947611896239102905248896860337344221872347444196646117441926441976204800088318599488185341148352005819755901157611150571174140484985493926496439470027099389227426007432201568111637433305064775761785711571114840151343439553480861891494172652010806644502140202492950761480171134931237159528805669857884156378814843743341672070039906143218545179496594237427023496286372559039687635371423591851013162972824532581909071373103694941838624839181996374850600801342347407482067328525323568760869955855732449668848603036697)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [281379259023809847263339307061890111301358138012353026,4209121874843481996410426245635,3496068412215102958068530692612,696982703330590957036026642619962600997382,3525789856442185996880531571208,114633654793,113022583306,102822035979,696982703330561238008174828683799009378831,2476175091301586310109243392532,3733781915305984538622388879894,309521907561303985727095319,85080409585234804917150802399112741401,1290435816017202520108163290028941621215771,2535598632218290407782499500578,3397062224620361103849827090979,2281419161134938358446809888973286359974462,20771049441046023515519247469789761,99064267419,3496097430124626995241842918044,37782823236946188092062,261155131941134673973363361,128988983101138002765302466413278485234365415277276,263574018381736817709794037,2535528504485741876639500747520,269621304405304169116254977,309521906696472113339319057,26122913731888301884179,44394704225186943309151527706880241462200109861628430082261872,302263924560206647998694258,243559584990426246123091124582350153138586386653654373871191737204,422919581076294857106148216443838746841813510911033248913719182309,231608475156251639928162164455221705591522968098553438859960126368642117026815]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 80314005684214155594025192813397041422112568987528451667868276074887697050193413361998203574467532558204235536171110496031012509074022640118277285114200407927067268880036525890189873364667473851999110104237268877744790266349466505209827197999266111792574661670340122739706022381345416751117584699242473680235406253384469314721840008274320131763026004877111566369760980805654543749055073028506036067717830167423487407027709155578957530662814370757212835482604947573604094325642270073384079801295909711517912633265130944944184708606974952587040816592795066273665171135049823762209349940740626722479263499568172946327541909493726150334018297507530858081701892180839568356336431730229905517575821877807915429503532776776558106470196774676415101733627140195065700237567273660312520805522268006578522020016432138341978587430256106134291815908866852366265570375519673429562966886855639938924548472277592306992954955032510802370312710374054389205930028406388557600461238929562029613574837599812830888013142418153386914219839106329500816058449858698050634674759823722968268043637198909875290477068074804931182982644750629583972005130022429179345870104542284142290704696806279927501410361151998973545876396869452055534801268395436699522194280516776689141422839734771055882836532706669926951926436409695206901446496939740968866440667502056155602714884800765109513000254939717598719716778199786690143282957538079125493926702447095891018692953814994348108593727134160337304817347418923279409058308299975706513819940038518512512460231605704154138126092769639713681628595752994935171499825840567381504420641134413121284930624107508344385930247511408825387964663430152936872761567671712914663678638415481619079978711390577527315181188793476714444862598959403212774698615270427099389397115413054118794291131548624552493701845003186523095722584893778252299150171861930860359247414245242873007197380105205823612095859661709823277048599203216685542277148605134420558662505584842382864400038281539438692961519158091713788881092667791710499061350739339585402185127218503342852524380173852419129781620104103841027201226295840626325885708839711155343293438123724491407142897971532414682119605552147931012707285303463377264996027988785437300182803453013648161415368611736147930617458926680726189877012194465848957462837801114289373437392619692319619952851047531146442411773202110636247248718245356314376104013794917464588249601083077068549125554946376258247250181690983807695723934352158398297463949605467133055820934882462346918386034464124478910077816515409215759422015358921915655963501672756878690987569891997950854880055389466882186280845609890484977997081754442062489780945903650320095681649379646888978391760197335646180921831936955629387140122497278876463167155372858758013010142242439396853875389203999591211489541784429336703803781378681754208770589106295353968561719154240778320190073610575417064880504548753142766544810004894264275373434491403015360)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [24909844744904272321136526599667061250393443203224033126663171,288967364488604090190808102,19482031767178800022585,227297536119247087384544315,282921259344760264836662434,253228318989209753544558128860113290403,843988009397500809115655253593214241555640,185960898068777356206672719785727421732391679861576284470258058749,1862006906713001397262152910334,421286934034138482287288148426223540640184307690409750571329406463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1117653939445527526263013709791217016066150195003624569793147092067288685299919443958742824070561356098202908787742113713410776180611221709707627193116859148481169847592521635474330145786018283633740369124185088770054128660843891831178580131310061413125121262567095579728994295040880339762910955408417015780119085663120172662075114832389067964338646339963678185565166534974162307363316724154361114147474405718982592671556647600963547339124091964343336123148314872352492428922728562598992304420672735184624947910258617957089561821933495262128419906815705717264149939927692512844414579512547172585102678121716989670937874907879917667650098110409308701079506674307445186554422804180594919407472666617936967237732547492902671586107699755696689983341451093303063830125120677699008760004711939687182146528980123018915214171810108913248091244725782498369286379480514739297113193120012873042967761896083628578896014376547154321630123856135385107279261074894584167284404724335814016225124843554579466474703674745599829852515142130867859077359215272997323010201572566830811351620203827337913095206737122003039868424899105626784262022227600373771583203176922355172946136251972897686365742654584225577158362991887150670199203883037108059981626673854920276508293092622519931891531673214839855237770799399051686565022323789469746598265030862475996825934335332489798639033174026312038677667751052524846269316952323440156300760886077106544218580686030273180547822810349222518001592350439328489994076685340225603144756576490755707640058636334138364872800869543658395242738014673929704654982859521118993810175423450754168003814318026725409434628543096912997461298615293760243984946009603426750065354164533672051062551320800366839403207980083030343704089474461267710761566977490226958304814213593139623658014497144365101343742970562038800074742990522566263370842482386901227013558424386881235601855610912534234274711398262906637792236023530667450599510515538489010051442872009881376881491376011827633289552807528220851146373851467613976827831264805156200910106461491111225208184461423836572271281961398501304754542925733813195985906926230287865618491590897996239123699246876319478418885971841579833540130381621926440332749431330665905407088585327575009023137113068582674662486525180468881205288138237837401056044723456123343000424110952806880011307383457726086725538803337228951137474211973315778072270385945040069841946147167161185638040795692316038552405726899776644741095400861863447271084891414441838846973607724153807581688667038301890026216679614052418926604912034045754597882221699493382841615936990563209232502852153167145778356107501013083954611979050451337657954753664526921459950214668434423105288943548436101153237233427169371743222831340762493764119999054623585341328537392676706314076770968353667189483060997759225106324)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [18883091481073443161202156746814669342527044981759911865239121,2297853678904484611162687850067,2354194538067511119948664339259758815242204720410566739540,377181423841339669326839774040284753680891287891035733,28558900489821163023960917284537942,2188925842863928054217504736856,295009779274655323624326745,7871627506722694863770722524038246201274212065740665177699,309516889110017677432473188,261155132914114527249057381,297427630913871382464185959,2069039090078490595482028491952406785705579,2305058889923050236114168379040911299296799590744179492461,1862074615857860480610784921198,386162717848583170014400879052248968994553259637818994,170158709047117440191325819968521389685,3783299521305122734864689219190,28558900489821458297997686756886135,27155877354625513440891,1862084287411306759111644628605,17850540996659252407963183596750463,28272465020081200243144482471391374682482379624968910988421803493806360205,146231631844632595875175642670782006927,11419250258548051806451735543653071702133884564,2817569505838543367685795269090390062360110031894986484685508989994675,1181540140797964283257385003646131569837766,19229903306032594525466783772100349,135591316833763334302910348138618865433,80427056746302973590760540080161867553,204061850669509351925083490822504128501650630035541486124097128304,1023675710514405512932405553099498145335159,27748544975168081707665874569873272,26174172219577188528155351194314779254742804266424134296958793709785761732,27747218061667197405136,1399324177317992033442748783523064127047649,213505690511113174421719722311963911207610290123808700666276035299865906431999]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 20174362009754583826322500664738449906932012725456373117892449761372602850543942223658500885226713155614758258589943186397619304245487718911786610174550043425943819728649818477229198285422667022600266236090576516780744856451487874751688353799761067269896341826959561192849293308814716060257673278517555900389423859613544120222290801129616287293571102013559544923907848529885027777555203716872266448074786291679393829514058795420400216669006520742946994036813956862232832417558407761813842202415367399967962317880225556130953036261596719921799461903077033567804271549689782976997713209702457055295606663088823794951970814711368772640132970527314881783858130704498033351029665355583140247170498095163195835771069979459548584706751940286339449464244721181702985517705784989818763713049152413984323547732647909021610984822617926758549839747153883069610439595547541972495273264864989452096357886195218971479444319935490466389528472298892091504090090811454827758602751788541742029668373883671642244615598399035388982006532148434964065928563779256811912323893091982436145387145371535147586098085615341936993339776042799899319473465314143093014073325060539672919528264219691128640004939959357606305015319400085165115033320080572255506239781375197926956382137610207576572435527740461384458829392645293150427206843694784779643614723383990416972111097858258743869674783524105586072972309096292564553247673170886878133213238602447307279425646305695353009906812346407717976181571837691983831060201313505043428050540707670548332549937178271327496640670015195677277863381797660636266221278291987833552878457499261079477910801475646046180091083585267167595596183989280001420683208350750007829214734393384158946906945091482487643040620198422589930684430039446631231784579517791053489182589628777198485025791501555937464205170013732138143403810769549451970862450642994237407747319865132049629931583835063898715133947904167397564322390500825656607917739413395218980899360300474939511233914357604212491968557615437548840235014829226560341250929079237173116496205933228410651649176216826905105212259615156836276283108287729343438384388496504877513039914819915097165648702646992555190065787737852977837589249055971190917136038692571956403834281507274415794521006969038156452980459276328568583962092928725302474164465960294734552200874531716550705801184420152054752193173326953712485747973675537465289524980718984087252957675778429048642505062274961286738025394278393783968423543764081191018781104469988590661015710065960813910948356586283689946070157312159200255839340731738409801032926274226629749915545325178109114864471284366835404115337094902376421908549027022278905815558775540137258593588369265310394596819383995221150789171435715984208451644164314857589691515021039682244988479831497603484241006766663538149558519608251465317148655763446121558345400702746445357600673243863102709456)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [20770772142470139824442782507386897,170156112898653103745347337465875023901,288959394504172196780886046,2367161405736433252528250472479,170161143778169461150926210684360345643,170151406745724802009860505818658392114,30506011840789780536712614140758186,1125484878598530002393701526003538914682619600655239347,309521317247553995839916214,4197832094177282233,309521907597321788165474491,29856974733472189069180194777516226,134469569977220532463045815274796621343597138561224,469077976774987722344515785,1279545450722970522794575584202046189521115,309521316905196859665041629,27586226269962689858565979925825816,236621487644028318372981568469512669532,29075095441968912058717,162184964378315542895138662998074640734,309521317193497604560931167,19285561679802697867312185392665883791382696977583068869609899,227305210901653616742779309,222460799715027451334511024,83085918415786321121067889502779394485,3141039498899090499413645322723678311981221766158486850462936545675746,154200671083579236570820226838581627375,6277841129531605229973630977548084051154820984726282455551]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2968605885725339645150239145725478870849979465734255798513058269453604248731043996000770998491475420431299712996431122940833347991502619577424898989382245971561847076738792920130631891073435183416321822525933110861204758662483923421578735618915978249959811556647847731811107514432449329087532685303695707804365113941442986347026677733090634322917755365254052010710345496400378484716576536957889891661654376262561490853836331140733870890662409048087701018615739096017866892099349041495898903063969638121979330946689709285638865170330074545672367130735629582264753423920831607534712873721689880518842641396049949660903614322177519109676827845144411579148045857406767222874433123069653572082041747271423506806285152001425103083875866435729850512843038237026751527194148003761853790183656920966259345654536753541767247429275509640879316690578040268367219894942563933472674966876579697752557271958465434876210591045671279424526930816460822148980339845408744865993646524895317123109761777321211089755263978428044355704853841500408016053500681830170757529604136784901432138383616015820217074082186890478411462349735561664330565206827449034243955597310760224873792861654666765427001161841410585968964543151930380061544393554708413888601377676612984154494113177720286507799427505222700464705171498545194813548235786922699251368753493810208302139669791425273243470891038845819075305935971380281185300816508080053402775611190094548061765259016429628866936412683939076164095005286889329925443745082438000972972895408727582965833849541081407632693317147019703410125168230625588382557371796555885439340512416719634440452676009739379420240256358935793438488785231960980562159410037204968376827382500360762828116609409244641677516280384004015742697049462866962763846175955581229263640516361340479984393065084494298028785552934168439326633869570034233341974648053711730264893697222765480891383804407505520436062697183223082506901971786236194253805688938052410826653864079315399442206947089368679649442809238516321394643006787176925249441508218742559174180592458559696279160332339485722269852754763874792234537840799613913045154431115291852771453897942766181913484547803862358125638110007960030270806893449555484039891054016543933029848779476263340436237723441940525846639524892699347294131165104401971923730605962793973109164240244661171979648326242694737050216806729972384407942513551591493450019516072491282043829457425113319996041718564312057042748210342325105791193515625974667821154906196110897780191406172851099814209644570890671588477123694009918912467146119629902420146699006328046745062240668814643298920427893333655550632448512231890427844388050184185976157240757510904490250870255757078359558494827391029415092370035625664401502099132444199066341839484128990079919377599652933598126467050569264162179411792057733682004553250745302164845353020860210960)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [309521317193286483294439941,28558900489821163023976310447589894,5688997635963381184741064972187719611745162354770095917644,84775302320069925134352934378095560781051101760089,5689174233956457076325491031780890106848463475391836506717,6277832133988982715182414196119454954988056386424657365625,6277850113384979818692329952113958377453662447348814137978,11195975963372460315880752048850093076843645587,34643504541972847946087474830396078,95842257583,24106375812579668693938071669689371598949305958931447375514388,20771663541514236550072381660646169,20771663597138697861373962836724509,170161468227340440968850270882579368735,20771663597139435731136911218789152,3644784427818549212905823816481,18883778107920882144381211213920706518700847247458192432089890,30830530401702795198805484865243940,15254711613433409667950555734681334850286996262,1712162320317508885637506973554777429860622177225070086872894462806857,32141066033874620071647882131395184611560320927845411552021380,207358484067306670475357826054942023580724929477286885625717902266,1808379355481908780114625111580161624328731291232318535246919795996512032476089285,207352458000579888405141687074490353122708923990607741137841605627,27746569437756197063676,93547256501253410151347803930343921071943901957119]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 830274932804839036559941987318955252549082574224950734076363262490596188972577620639308097249033548642261526657444784950382902040181640800003908246722578277801391691526193492901335158324478733020151778702651828233839590914249242467752079241049488045467018820799183283096521247675388757948869629412946579107253460002455587312788324018594871969697735038558097546500992637962608106568218264037269659401933846927401817413612535939376082636204514811556777207634944768030318578245688359291361551754085716536158939731508108511760759415685734576140633689691810042292742219558009515452748288770004027575913304501334410422529940057801132070981092751166018279190858737169230992502299055577901358811828376485439609830892607630287040327611061685657630475387018711710375278933910501842053759655513415630576661972074578705123836166837642903146927820576521757880558059884185040670744162350294156971668913503646138977165992845356466258782291462262108116549794629139874588491101450264842480243480649076593873189480738371224232763469092697005955780483901117827298901536934084966415906066512423779782468106320512799586890592589052172069197076013886529411068185133071712127324374690290670635388523462998087272287058919728566623386198633791523553081209628163062101591947312722879047180423349295103468649671016869790846601048937462714149779099190691047638743862618678469442927198924658451349829343849999026943423476031940990225448217670750258790365197317714511157003629138060336895171844379349942198479018013383973951420658551831335398430427831098538252390873816282402416595721506670294254278122910836401632468539918525140649939296605215526514610342305555273104068643876167880181344519149589039922583740137974109271707876986158525349553705428687925833798714177313443824608150525427834714659288426922753422965092276436777482937521374568042556559207849006370469872452571641620972996152154170717307523282611933755925172828647739318595750309577983259574660941749658370091025132857559042039311604891398560839104176569780872935296994208927443480814255712027356811488713431311325798801898094299312689487383927537021771323808661006570828472366682295125615807038520385563785863947247867085465243706277887600168491525363288049976880433724350619064679990693151940660413305395748654300633303139552195675928747278240688874917712011323129698720072075343574602080706415336194883253983414010003187720682533132126251848481275379290439413082947647106426284224960125048301135740816928099178785824965702302177130685041263086124240624866115383370341657470656800241556163712918422901517991560901741401079195114427528990060299382080876566042118743783727324604385572247683196690817903740046148035912263842142941632508574571781031894758103447005648670738772013916887131866403286151591230196292993620858817059403561928171120558487455127403465686818792775325184011899879418555644523928241062440)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2305148694814560808640284571932561116261052189554845994043,11419310161540560920952526444180803385414962252,1712116246189732189510756262701043863373887120809359740116616639302827,10061125052635147214813601842744495,14026006768092959054789446340707749351296263102142620375988782990874529010,696978715322273232442685178436080498789642,14026020248066292630109343674215292861111599920714831646275023542679653688,3387157494937428491865449778509,14025979808146291904149651673692662331665589464998197835416301887264279974,421293362816436912029868492717416059031586406676651075184802450867,9679214949693342913800686883293011028170296761,1181544793663738148657310788875990747106751,109424226211020477364354097761449555167318997236594672456768548009393188279510166979890659,69999366414497467574413939073617146506702454181726227168943106637415119879813669381361237775146864127]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1211163563883572624480191787517419600930717883413875765408654857001965867320194800059848087147067149098542816628696550453012108805574640710455067559746711464959644163414803229827554419095501498827491990723134726212183747072702752621873101521894928940008917302818544254279563293593635869640416640869677901078287661198223691117888052231274365195379876053962397012439473150095296080205276459197907436343447194644008485357663510218828407031043095693117698092331972523817194149760846324425571904046388572164820545522512551753208679286482639932525117931815719501205197671381821246178062949388569315382296641167689327503418384149834789841569908750888969489460558355633246388085477205396879535041261522320156378238654074527238147942001862959413606166358127159862418368173796168988166158795075833078808918625520906200504494924018057746361101414699969856091662830598152700499398731865978235754451285578975486542886739079610124268844485910918994166445824266890666032589496115147678095632841636008516658444803232094714445771811829835935873153849608102889163024693596150327153934840173504006133131538054267831729865753700938668151849702778254608672461953818281816881520344068224819309429947654041872248853750633423070761715391707812538957688070695859882814350082360109772492615537242900616386387277303177494009038125402376406153286747490413998946020505442902851972233768278856126499238795759759308913132254592292190503993004216350815373625436889509241997493857582289601196871499748902852895225816073371105913817254670018244443619270046545540236428761134549749618968775256092958272855611683702627863627841575571020244467526532076851131522932382053667566001500482299629848279797011182093396095002621050679001919269121514172556374053098082339852405341364173435617476366135150430501749804249317360321698572762030145175080003249560918823162069404269111129204065226780218284960176305556295399153636492297189878983764178550245012687953522832888228392318730793684587589401024295767376709956599263826792899133388600655088225405091821513687149232065624756525004010876295405863015774707588909265225797373065774490750597213239005794272208285716322760906435235599417212622258588928375337146782323011880452763010648133561279406040813743791217177584620629924437166054640230071266122715894708293680214073498215120370368075422971648252488738229168971273860933567709283472449958125101121326653521225654663855728623003867234791216865092914911636695308424159308897246142163234815847718422312360880106527215227763656749447217205082693128423331617130102701626996287056184861907510765953113047873011114037074086805381428983171554204282623734306781672428334957538793560272018020672602465377893163894278863779348601696462446239107083500886951285667167881927926730710481506979250493737689309792560333445838140475932292847663638709510809577856973)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93545918293216596827508197420268712624887538699802,680631866995914133150873128832839021383207,355470970689502723289734115204068647963029114651162502398546071084,265987294922151439010516588,691536856232048346562072438830242864877167,30830520495764186554722439661014645,170160332115212391907878313500628930185,28964152526570973050110250131803786,10304662541237633958188501883735696,2179035620733156281831045222035,4060590835221856577763650653844,3763491271455481086040643915414,29074789135630457392804,30507051718885703751330304679923399,29074608980639240212168,2178967913803419855137935216329,208997962386198730665453750774036113077932054002394962437846748897,1393962748367875472442148667154574142263014,866419994676967,204061448714235112538988843226364061562983846405494222847800921903,7553036052384052405337149813215043434320528370988997300019,309521317301526822622416733,3195063053797733607967278194682736269319883493012863882344879926431626,2561504307119693572792603340137774948489410599083160429038945085575057,3222023000464884247761945209769755899993520637435404454825983536680927,154694503674374650041668353277555716737776811356548440811202826212,2582542965983886330818047691999647768716179242829830997155806549167693220229960874728578967904759899193034544644138094591]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 11468926405027360752859030285441218327470829704086644813014993825163188984582906556969668533170840317722775876988054572947807305728363128323065404300345882087094046405380443869678019911469808237520946103585782407836028710406437716083158594153101213619981413844546143288609601511397115934141393833319914358323119646458358885211943374620382356538928414066554036966093842618712091145234135299676158215300979503953844761529864939507385853853162278551615720252697273082133322201238314367785103230303713275240979519205375884794523475273689757263535877365869152623299413934918557765124864606347395334038648453941342041891127991226632889483548993354327415397735013986537696263846070880225142716578108195242446682914718022579054558140739495843246122747707555422190994349994176796459094080426207442870529172710909690771577231343728439122167144290116813695347852687684079629709632245380663531655437783031894986627838346241607233265097211674861430573979038875787938156211220799949966649897108145515557628566666124973495897244081501019700042525682689231164408902003959343132785410333137955863473419289539522785510301751185799584079760830653293097634128446315629710026138967486510601039757975705334916249736316276203338816872686225309373872858682635910804318689528147531409283801087023063650904222493115199990095730742261234483945968589827995674535619926623904715479849950600424265623540519901080314736838132775301644447005518611932225832889891015928711103123042485338646902218741679664151626791056166205599045060151095477087256903392783388587277269161441079989792965353476786771226477031045615765992315594507273682432913116194613192387132187192060025025630739685639830237336435518936457265827936396683570174862219329404977515509452849312248696237367162113007717423813439707569243874460989332786528457441857911704534800341644194031931544540097102063889413264504571449626829371077072256303609698175069424819230298722812362929170961602450560885648265841509607101179246832102193090595078519762903335363555426921974840771894101154616228908365963764138723310335528472891508744503936531304919552326893893303248054245883736700152806683318320162365902012808916466613847331130070047295001137487434530611100759766809825589350836606838696083547779822332778865485645615026219685670973184738390922702212651799408575225056890076474737261017696168501219800575328200756512420869289518438858925648220691383592311196968561262140346516386991103004392731915159425029877909195266849299677295614946896262717223852223481965069626212866688151594460662740115269518840614318830221985426755722466342190516949182137914001323714440808825793980066026166743777129069968193701185710590361346955079194889646580863527250381746431042086711983700476098293037575237896396087127680400214998005704165890851744131570496645570249069161634531452998062764181356884320889792416415493148925908182008177194352829889)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309521317193427235816755316,680631866995914133150873128832839021547651,34388009956583444467974,20771623995141681014752196869378312,17850679612090334842163211281518901,18883606405563311772664589252598945124599066930319792573403539,5709671416650001142851156340091677618335437205,28272869465364173046263319623348424436914357354452263460774028149715521949,1823230599086309361424943079071697507303934198072256023173328213474745494121107885,1307417024586530142936145744303,28558900518836120690575755425927600,20771544740387521481586836091720114,2139382849275256179978232549813,261155132914114519732605366,19482031696802539786679,36961880142698675099418063043301249684178498164156800952324536,355454295960642462263036171473611644581450157296857135041652871644,2139382847946568092348486046175,23853702597326291439217395708238941988186631857204618215003864007471944179,2305124741898761952934919454509826167829307152565740392953,579260995207163889588323066051777320784775374948704255219222499839]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 144389141528068232528412282204664513037725928550476471934113963055325746032217202882164848894905460326599826024461529575415771092360636963471478387754456144183441694353986434978236750652641323549876356995470887291412185694369971845630983324743335955603266380544922093066642827925240005173275484613498797461804243291498628481398502470835513270360071320432508516898604697859740105169983532078298116832862935407355028550769626018203012019711250957799011930783513733009071329110322901805581192711479523612543579529140374316870979144553872096686882619214154775470127662900297853859240908703105614576563428286295667088549262473658935313578592240194399988310075982059256387829519822099829929280302649190341469208941540450293090726298312139012551465318947688232991716087493090270913299119575856818724805228846036599996786649487880179163925098868959539481280929767531358851359238761007800118237158344697406896343522445560192239387790615652928200740982973384852258359268794836702389693830479580104017109444250670804826993334621133597311211676084962678544147424937709374706294344310716331777336394601355860862833057872640234053724173818917091414010305903561191102084118822554398249572216935439095603155993465305444722341913953808923732661776291680514939434121157997373437375971993552102970733594553837950881652207809271133645639986799668517056321383543983198322772078527400161238741374394590584629791858643206949095503994386887349391071976268973191423055912428200300352389319288875712007710063974295610310972658477975425622434008468246789806862250540710315301302682934632131796509235254137014747533005059883082825246744875625208632632505077746318373829753705187159813175883741614414552553262574950444231718639257753328777152593535206824294090195461555981781725492815848305747971282288135062987032625731747303436520772601083012160045296009142832738062288313003702246017567386092859760956733309872178147536465749590864133517394135238505894393548454225205772306586919063968354445638340700396889588517415518115214723148268021191733586576799935532696137633506277969965759941415012591325641270504370044748413417886494431537220479053999451555400282087637130153663792448315492825162779172610078879761145814540721986780343545333063232710309056877009104159361351263335259111549180311740710177201585488373444848781659010535768303377973617278684115736029404294677979739073698827280718947732092276985811708609642986410234067548484864689220260559950467571705074828923066358327178047585089434846351624390402367287451793819734930585247129506667839148845731027395249463676105650547237191641442576835222962493230438519503151912013796689870493957938951020511837503114703280603477517512073559757219311732900233044339436950821689038373823420155096405991936330095880411457735103386493324199798373187810257161705646092465880302455044929924083221500466353146233526412408053552)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [46773628212517074228457896424602584938599219417711,5709671416650001251793506869829949262826328754,4100204908213838509451514827503,709424226929358697878779202547581700173765953668731633,2305064878060723042138269562194189485622851805571197326297,1285044473919315515213890987942162798760926,1197932184255255158832721918733616949154784,3644709474417733114699528557537,199125336997536746659585996015347742693979049224421212857345135602,199124935140351209027940822604986156653702079837574036950805009395,1238071821645478170294787920887,2060145019929353439854069306361,193445989334196404470043644,14758548305830533288959]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 30547821517551534414448388000030727214266109668733787794722609461229839028544357513447479210671700407462545408019089170009975057841181440873077830211337259751815456009616343034996765505372624916211350387860761947401611435249517555839209409422949536268675477047496102480552630004492493300919452158033147129006575017266482997007095553570059816142455327013799491510493365718215965437953860335598048639953941307601580590226831114609665036336049112580071222440084053978639981167987543172007360892849320475203885183865224862641807556475552994125758584752345744593120555220512385863856522177312308731792421235055449778652217811723009469088427792540164825180687642069843386433358757886351276190795064086453028196806842542126054970121526577369957120801527934799230702456738073000099387239304196155805247593968124791849576882057750269595923092440559308961469321641416835290866785439053504691958435149560908118794605132937122109746506718441633414808992916802083824994525239943788286616635951146318606299993544752568163303714727030491435849543908952936858848435685323152217427419272108522957677598461307943885717311458331799939843220605428773437023682345677234846860402147919733623412618038065065580944838271402640750713114547908328680929014172849294711139880348741544061078628026103697888743921670573244459957076222793426364387035761208614027984611795527655511580609047718656180315395058678629360925025388710949668950604115032193071437370331281603439353139493150917398848887545897419811624365342894175946249640159837263455231752768386981727290663631802735988556670145577429833930366735971901522799438334681708125097685184616780259129562426226402202330312662013103736772936853168257479363885296275916941852226718026053380591159523763741615966613208001759432841835391295038701255481448976774439946105542472487528307151884212868770375151120129906973105814988703061258456978804239426274497629478700308555781772354759370761909802891323808132572325357508832129194751198439566182296448497924742680767545696505121429044074644125975829268079366484457739088817270362017158061566055548428848015627163289225845835762012726576014811083184209521088410351799913622303579960312256399779057931776564295296339877152546111767299496422134017418273856815393550044331542917096822810196424169655053702661447149957595148342965600213401555720560265574007958161481098955965710857780882568749664404424920505388620118151519263045756276893767739859587913746033449960208500605166138546996464499265455292055606410235926804563767879312317983064187610083794381785091514514698100033786876622691409984661162894665445714938700136290500884821523972359685691349251665694619237017577270732516910848076615828881833545458471342275680359735587574186847568634847070588582263185208999531018090502520137176657121087119457104621922407888634127881858887450484847757823050390501)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1393934830117289168279579051821067371828253,222456519205638648858432562,25110712006424783778385300615745540307637873616889333766313113,285335421148453955318240411,1938453072505124126963317885601132298523804,1938453072505124126963317885601134714442909,83968790560857883665128205353010952274606923972343530946843815,124961793134527297363079825343017145563,2942678815725454302276535650568444677325230355886804980956,15700405264262248925558997399857179481373955334,30993968195031113955200339623761195,28272869465352924479953506691419630702267969216234608039817548599868413232,208701371739598235667581151838856893745,3367337155829680722554127013204,9342829212264654658836209840592815138541645832548680095081,2535598632220019807639113586026,42075580170734567421341493759436344648758359400716757498109952286521447887,3773539862129851742443432269269,1140482081574953997029164206420623920737874516642682339,376348697252125282969011179594967622444508108118559457286025757805689971037668,3083193270099047407895642111218818625559840899565646276364056369752097674313750008,1053680576330918240790763831395593942350347498607367676,130083280297795373424283775611083569147962001741311]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 4815277799603278490108582025951090950568873144748453050716966892786254837281706036697675423446449515687343739155180855229787039175194239419023304356338447200927348823119321156996981482042307756428957440690941233436736935236413426777830719862543183625806884512032617297580971857705240995769001039582406900822992151736567211856607002790668099501196278209976520401462469509137292761811258879474813369173563828223243171292008521262487995196825083531825702141091544603656988586009186808579146459265496498116723237527693868438774038236438512966386970782337142783453114484626181307710986972980766358552093461186159062614824967683839980172116972105647565527698422292809912040304171516409047646654830988987447573498769544545068704932093222115197275908762568962920125577520769026800200034308346805906140801642346449368832916995668282612155935409962301158603716913909906140478118018161821820816200583667119585087010569759473384550250861646442920335349794155845810243059230658947547178905873892892333638679470350907963340732330989467023286302819348349400753802038689890524717424316373283150892387084172857123578027990771715759774675292337795223073902475682936934083010111103816326096715709740880350497269019736079644553870188262744105315190029224085730604864236533081824465703285233484445869423290422928858872976463872269635865961789393250119612614157175086905760554726643513131665139998653164518900114369411542782315795991920932243760273997682950389165404411960723198694865823402520860299385650038304272143332295856146857043069281152557375658198919367200788232134086012114558384798942392329707703726534005338876797264360180307874470463457991208042522628435697089955365968551950205580254513374182099308017145186998858756900392333386298187472573383922192264273680410287470236651625938272471059064591447518150006231854686274700858787566152785206000396631420166358376490301815846885292701976484218328931284399155208923378531968462908858336546113478937870145095492756721778399076408785841451845658925757872675385046184302190286252928136710190489449708888733502479822211445832872750138445712385480016963948223402317696283074001537373566011637675653399998968093941899109917548912100503138811615623447815121491750594661828416638044920969368126920467909502935289373125968145455808175621954929555532349609586585217227902176942531632910182050672081038502553933316690414185079644710125836994259414869971541836105907473225471471778797702728646716818656666717198877181856271050093507038545132317134567678615934088030621453361198502487658435768775530448317597602016931408235364654847699970177232202665087531028334996817357112901837095652874027523715675059529418016829141696186914378349632845053362133561935907932476111338276448411066978462290197041067333747685335095009069459071404864827136240742268796326080350093568787527708314445381953469883267211944862509015362770155447720524872090666)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1871978128940227150820040267321,23130827945154072995213176201173710462153332247175796833212814867475206916819487184506,344690661858679588217146280279993388534851707294172058704096071539622198531847,1685194146127571639812629183621845012434460119123201346485875965581147,1685194149743231279252665012034727187306944784692033882149069720278923,1685194146127399937455058856517609131759255024330631615645124579710891,2307751163739633055309863344044,2535598623364970281461831849901,2534440698888201083073877037663720432620202350203593076985943021475828,231611346741164555035177109456855601624306924788499136000432040732085098928127]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 585190151124374426280024967924965981795935240120569641015539381585905168577109040096822642574961568889457056336544107302324161504350100504166766420082438564183133695473222787046053118211256469893945017407395105374625277755372547397135974622879286597569312520581712763121788347756559318339299542866022596892750400502900026692960187688832751014549720592199264743511116108134932636364604284899147340047407240388903047528689483963944096984161689451211578332693043965784537205725200839014421324777153314469831063828392682074388268762439807173857083881207266298053734089206857724259831570028760179311950744266586461063213379838913459480189963149790024852443771960055102186043531938303621238175349829914875481132117401304798242663328587397178236938643338388906025432189764877645664994991206916236193565118475114856989378474315538302574087128477220008085534681951089177989265298990932192025162392197119365132346565016446372666182902552744208974359277116481234049375894576195105733885083479511310626678392445011287716771787765087253756825282582303578080943647833909526313307303006287596491737576912047146305133040147464526972597878935839677785122674357813296370648528340664907636816954292971744497543521837691758758161950108948175295355761704041306065062696262563921712051732777949641747543198108834874150771690220665593501015840618869515878262003104353220550081040259637316548409452375205352516073876875165643796999755297255187031571479376467632308504778115551246156731480024309141571527536466704120086183158868885652721434102813731628446291692154276759596792238123764463818740558922079088745412205239287141791409743412682177892558635129296740201387697081594211022953266776640190195908773813373334175829872038599508719602064917591081048458858199153080610020808352777460435507593534421764410063185679705858871890363487278361444979643137209293636489439103246448370124385985003157608976543641659777170394350623272841953430440475854361317559854278628205747480287271649345942831869238453802154346419228347416044293806203376551565291836951134656132670247288786327616569607023313503468494708177792240558385869398744675817674431950842639696628866564399329436313860266109292394091656028938797963280051911722154194448136066912769686631973157630617361829833235924363288675932887339964722573409382548231921718737977504838479100389229131822507096344798278235321996126701821737974869307502680465823951493160133103215164579089527912825947525479799304052283261863453982820773148183587321254598769141684604346492681970864407290704446111109741220663715674150262461322561765104196722723353630744356370635208516576669090403077004522146674463425668396584707857695068319909415687508329320848835956119049956706714996221399145138427893585426662767839428678582050356896278692925414708)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [30830520495764186554687263879354494,205706952756631828712532349977080890837091432426010532735711598783,16770982599232943103752733316568403291256150215,15542714864680484073512902760460489816629920173487145952368771537488604606637898094795,680645826161727565198400144518654738716881,4103816282623949409550538404564868031792601348,208704292347160042721549028824925952263,571738715348848478348411919590113496237515107640072467,20771326824241697713866615808121167,80076630472063231087376126181592976740194762462399224458601190401054283586936798122760535,1739122272408124401806580484874901429153769538238107336900849692727777,2535523666421370264075032484323,3171889999963759237922731017418769001353135077590532005099865512837147118021007854,253228318989209752806562236530836003311,17670196290082918384449106573148613180249072634132506340583920474354506239]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 22195303066149767967553744178079689879744590163972186600839787554172076259923793166626420581364326764836808123427839099759248806578701396231914657982044927294539153906077606570471088825304183403368683585637718541489068237155412714115733822246523296080270515218560388879273495573786986098834772878972753902575082355666452731567559459939613784883138275898371913498055107302674100737162769805182436397583663352285263383361726353430186958482835925882427409647616508323041075914383179285358771036388902716408776024053288510130132564231241696099588467737914054617558293277984652483703395013221962213265054003104146576517623975689369079757532312942832460537553181845633984899196246506064827010342623673770470768383187153971148051712431326812401828098489383081875321993326906122002914551921487406890957944112855793455134339588566653929636873204968052574680885780843047168228942543551886347457637638114774755770112173768471866796556695601629346895337799065909637254824699884363107913757747401591533103073321141060376998666126841223098397865386370504251486831710592434848168948218417140332608564474187123875072300434434352447511137211141105952946335041613585697028276713159618660563098686962208612784813402113786673681293763051994894214302976137411517719608140619319611496936436839958571833347103050514834695861648017061627672802153679149078940347197819285441113796415585520007691630186403061833448022127520195580792318025596232702914916750549169484060249982886832156259131580252904419477457189547073640233620429857946780974046502840275660902439493576155149341761875871617396267903291882547154519910633361659178640674058683308480684272972429264245988187162740696209731608253013272824573110980994078609161508681183497998349353522281892334924602114727812142913383796626005902093887080314858199139754274932122427578902180002601097670977694495123773509765899754338812497414911780917754479566743924267887715831535698806980976926519059583117325523045428264739540229747727545858597382883347078846465994408810618692133583656878440427836308423857944178596505190703046124819478139364595276758060636444168766834786938893733961631357457977647194606904230216346790428192821295925923033808282302343862981833632959771710769046120493801882912017045063370472127483111636392840192028143323021404410008824171761605329478465740571216179326195275796375455697776980866368659005313121240510819638388136700576915086012266818866049924717161523097180595415836384398998127343877247621304607637867203051909382930461462867164313719535467366158242529756682415411795107840503462782118981936498549305432306961208190741011311474871328727920055047624820746583798042786801423987443000996835965825537589795449875153299081697488266790837251901673662428164953428891769815417524305009543987505268179278976738912983524021068684499726232265936104000598003812546102614318613848729)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [651913685178015031305518528598841820751705414440685571580358190713725640566594468475828328964,19797929626853561205993386574240291,24339961233939865276163394434914939,23070556796721799657262756389292915890088014837552804461618862749121456038670678252164,138857374735248181462089006387063578047472749959827,8544697835095803964964981474406975887896675402035612548291201703077592265851569686627555119094480,6141472048444501191628070398826807132474162759375132521670328842953497332237399818806277747923732,1916577303737940581727798485243998382087034,2925359925762752552771929148703765178793803892829892526069408543693691,265995558306801545015483277,2060125672098058715791563447182,2074446389159606294991357841660612915420047,13805123928341811493977861668450295577850308662613521578994365964983884706,19797771156016109621097509833825190,113091575220976118754820769687290656400722193488472140769040493902931435871212,137396409470041825716845828321281601306563267222510,23041728506159402222755220095032303,696981374021534855929305049270319038749682,4512109906075086584749408575437372040735757003994655513599]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 7832043582970073152698812614682757179310396619884458790388815206571180032251830328719800847021537084673354189056352716948560081999910888386270339553289985047871924070287735005808347113996849736205593395518691485627813110351190031199462108557141143117499823923021903664283004666797764277914214014075415934403835495057067020512994918479586431858970276937564823211363969488381877043223680836482044612701560899402010086257315812601994882715099592161513082241114096339553316593494832877440520282395553383922965053235032172158557020764613461454065227461862694859120777481172279589008627642583539663180008853787286726619180104373771138426059272458098869799117985683404112218643231148456548385650813684083070328635060662852204729458019705649716022795730652928267383425958907134523733083936504999776267665490666468802663218820605181585717600099983051341980768320390616670073996743151689652381865142470328702182548222597224706019065410460364074509741893990788370704074413837349897749518109366243414654600560523785931484841715805473898192803700871878625757949939397283512603272551186933790496096032415642739312646915953577516434291329330475767517960935707226672168288690862250373052428685522831035107840411460184181810943764300667837517387641042776914116292950666673208827569692189123083362509400791677217830765255265171282649003915017572833566632877775571829526527984790942938552495128341626057740983148229135823992991420513599111178553855996906629874937867084227010886449976642810136270158462797761364953902937430266647417755475438690710516298810727006107588328896393297333683183799064938973160916578200484423356760767505379533395829434341793278172077732978292923933759543512849404019103485857211261269491477884444657175285753699080870183787741128347304296424862968682104075520753511830345419367658623937846425971588467109951320602069113194266635896225614652426584318928807323597037689381620637667654297458690823840447810593469216221046284732002819087671617590903550948247497240613934546012764307771087984560148895248304139995672378356174022571694595266668583238279134486314842369219784049820311415588465038241725654561915984795849721739762254741942640678534787739550268608368582255439454947589009986946461892665230074817434860664746849307533487552367190445802945880709196274995698239595974734574362871421195104257787001478864692506786380003054341994219945497425723313425312753995292799412486365879069100612145553616681017548256441077114503762980290214359426323891770442341592930703155895685576199236021336787791612190736004158682944690678077567779742141086597370079311716665745189395317425336837410150421956247013100519955026211254344426607219551043834287812227395608815284819736184712882629524469816533949383521628208044290050111340516932847340475354633751792002115994060403856404624241316946306694396780264)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2139398573428091102713608952984,2139382853850444941256790138021,143571552982918521759669971539892657327,19797771156017880778713777266515134,1053669613641259913170790741251963410240296709643853090,261155132445660990427258175,295005056259517751550958924,355465947880030080264396071695662737101796177575378599886281465183,261158970233154638063099233,205712376908135050558011762135250704173722984240411869666831654335,23071090453524999690678867236435812750501141373672976428373453798078611509862649028074,797425689767743198437347268363176672055724621302220082897011249374726192897578225326487645607095638842879]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1265698910841569170001699547288571394568672718365325818456092864133008872096666730810926596496371963842797336922156979353484609318678942209101001251768713636268164740721929102024523538345394463322821622701258159905806303673782150897687341403065013753545828787737608624025471277346016995660291260837666827988450271904592896900053715075501454329391672280914687271143513668463876464461546082451697474956660460112057434188184668614902148668785839557655545072735647745447094072302184879719327827310486993090286104774196867427582216504687366302552590297589422617611251187626003687677976802332620726180461506492159438237496084502750510438725863136926006639907116373153693223369031404098573532562908734210908206645085899997736995791399712274884160534032842326679339159930728100448080664300857799493938328409343720907159640683962502396599138313343787596467767637222301430154150268711620067727079277821824990802789767628592211187815326291872696752625890374511742611266925675889264425480107443138131867329164178712427472986078367632504077225729384123026900808568494641075643890968547791997090427735805768758383849212461162152365042902587091156896971277925695596476830936681724046394959874777554831849054154341023643606326665372348989542685352403110899200741066103497363689102132345136895765347542910783691953879138859672404500693406464225501986735038494500457911152360194581847322418129686237094831462945914404514764998917443218281312322873271728397015262252834745786064177106521422950367976245887033423436355141663526328493314496884045648810297366686849521677035818097456619760839701555392917132460336820597824743336804351214443940864222796909562050179123574414544619810704428429096083602869338061815994088111192653411786346189235976797979290742775189552650294683337858235099474041771236859945304412876698001352882401218132298050978044622694981755571759487878120771999962789184441368749688067769878786121220941481072298078075755341745784205109632243591207710284948437208080293368186080031240811805033952342722856394996613040243887332553290735129680971196727762234609690704093366082022726048139544092041226975954707673227934189813230664098841801690637338595793156990520409935561863937320453091609547565399772353095069921313554124242309282319938200077204369851170852363485019418223704920161467524683551604880959402218271366378917751465508170378828349662982015736321520654715103796983629513230993939584305682966044099896356576390375598074541276861046144495672892884986183549152911714348154484961804452720108229094386544677148916774515689408826082499841182265808927866695580310484316071136765323754988492670101265628178374858982654550608172700713729434878806407565333520928560218739547623812735854497654405005982878392857820515153017894590262506542821145969551152320063532832078734594251390427131173162)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [205706953467715747811977586279455500315534524867408026786074877510,1328617233046934563349871148308126406172236,309521021180690184077532807,42388365009856058952984241292279078079973869379238,5174360963117194696409209141979780315047681704,20771326816993160454655685795012354,2535523660517745601351355522945,170161468306616958448945057085981220741,277818063226809448945831058095985024903,680641837828663489052670360903226650943375,205707355226746741213400693503712138040590102356056298439221338073,4512041061309486259224762421571043917481087362160628096992,83085918346450797260202215567088705508,3828518133688147482671428674706764636547311599432892082882276929724391,3773354887919044442523895029738,220752525024567159481048022732339861767218635450328839202370921774137826140157,355465947095323517844352900322854346239891032104226840550352576511]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 795821278688315995049444167122133725649509198775237625369283992705265500581294872160629506474638597296479863478475516757788550231075704644283829618692612829115322448683929763538577360545697201392848560011548836724712157880688866568437124315101781775574698878397960807625458402761991235829941886246321988333714920448869259744074402211783197198900320349958367239824054462382149034150459767871695913063379196681530473337341244129830470475057021813172458231990644697364841475613103779780956991396799506106540632978795876871343123597328652737953153377020390580458882328032172757527214495344513591152484169519329287781921836857085995373798591336676369153279814302222429304206313890357427727022389605043607894634328659294314902457029537629135538877430514207095310044701970950289635555653433467043507680822588872034083117697227627983521398938567313267416045588231355050075274795620665789734392624288293504811891873876567144334416367220755111792948348081261922433184722083130882648839789807905998762799577918294819540598417409493435112656004289024668001158162127998160730297223832374729739755538552393275207640148872839193274716019647125580983528846590553811679125724498216699150626835695533406914614773880605400825383719441342269179417071374525756046941870800144355021250972303112244712832445552939627309638178851450939258902849057017437319462247190762573225524438713151676058838433881648783657778193983594866760290304918386008759984505700673565081173081231945081271200912125526021621709503658272248974497616602619187873368179591463146144841290880364373397947260250145362805190357614023864026855063345192064932975406347339555241114353034364213102583427050229003288449420513553324615596599996925841219850830478574081056341750760153859712681984782672535071825603145488980492827982586655857095449155030520098915348512962981385126555856940254143255288951538882784048503667972306916297285867028205472961078030932612720225571081781318686931339345554716135825642272122356519003230490656678751303461926679159109550940375695374888897934400126506809529491997937389781218589810821710449427666591203609358217058010075025247429795703926065538001416621156626982929398602191903598118504187483474640275517703917520476243966885840000812969605049784939997374673506309689397610415767617665707722420263623293123289718094697019891749018747900493118131672827029326106876936197014074443136900838085981705847016804724968311466848384282483756522556168277375419527766048937818395854535826114555563426391303272889886676404802929361436833616974927056705150893923017724158264783084295375934937878251421509044391360812812055974292700844969560564384056282328371944201746767597149008992884678323116435465181029747398429953289513662183699960197273676093793159994558239804628129007559421223160210075105650106438956598167067953596)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2139382852079053137811956064430,261145687928841642823147695,205706953247036389927289590675853528405890002426309593191636164843,309521316328595364503642380,3763491271455481050865130692877,3763488851832612105955277463838,357099599650708135931406697911573121213435944980198108491321336172,205706952977317174734893151604784451627435586109411507687322182071,205706952756631828712532349977080890837091432130844613157849293276,207358684934478386095304502298854225260006981207542340926597915110,114901268677554680756001196301293788037050595143046786538880291243424995238399]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1363994015727255659923361996624567558218561574674339016905079047150318727982359825090180091210733234738966817334484118175352437085800029265623571597923192465578205474056380733693418297136216920875140807489596290148341871815455813857450208332009288818716150587069753945370971401594364741585944053975591048009329157168794916986969501893326705937904570424998524180498292179995494640093320588025420073941253614323756368570783548937604326095880847906030805875688710810784729465121426139243057594015402530040892910019009612976988208986933603801044696495483655006280563424498795946625139057525756516244366441272015852603258122176396474935699598385038065825935529170425734505655122609643299806218823281447076477019213122397084647772238319096187479109248073594742272204373878203232700737690216913781408731565942321298590341576823679164394601959238791275335467856757985818059326556916920764726510130257581149938376987457952663264637079209165513089460934612366961249413578519267206895543534491665333267000229654953367444076768460087256918894512187273148043761879486043753728839084977202840876084093525956696969702640669321200851862244840864806541969818834266040914531591891502388690712263021108242035256093154152572353824183504279845916762475932588408932063424530913800727745942260067643296207790175879607566749393846251201931634463479710445970047653698250217565112458766419480415054046529129586615295888036704744732623134995036576742427199028685696615721769111513617348397065102188941737279796587925033526323698118827658814735651685635014786205476681568293304533855692497564559920396801671534407727333944074721780435454210949168554988464725283859108366540087590629343181220790115012252914688985702671571978788772109263019778494141450067593578136538077385576793242218885677938214933289918710123877009101330824956610047204521624477511021700616339169572209417377396400279674936808771474004846261423828073621038259535929314159366614968595588403149637990200723967045610718255327641920188558772032386444759588570529836095310105012430922272194851105577969238091660959046109759772005042873115499011498566662073130919390045032746024826361928321604639225111591302133570975493883011180107688885979026302233090664210269629948031477176316748126348590276472864724705168471236961934785092783191859066733165995950139118628931017394231955570641147520807614774047720512221297818406842051652680596092109244144428634313752930617489657607676239630349377603959931288583015886655561311092282975987285550502407348906566287238350509538800440808658431911447898715629623763018404714447189730789198829935732434368582676933983073504707224231934241340565008023458780486208660685187791847659562123692977707980033078026973997729598417637263153382331834219560545834626646098827725997398859373723454388922238959306378155088014779575242948496)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [25110712006424783778385296628061632182262137711278144673178159,34977260815278487691825,2535567191292615268062612578870,2178996933336257329013024514673,166464491326839959607205632898313673858956820212998611266174788084783221203609,4129915469156687636049093812890,4036969711628324237463746503540841362274189988126646133073585893447744323212770037543626432642724030608204489,170161468227340441263691931287271006923,18596551996449538073296,9679220394877206880283058678053237192604181204,2535528505667036179848013308629,196324096657614031639454405484844419789609333857849793526386997269930983973590,550786627831498386305336411756399471985827677777715988,84216563009641213871482308355615242157722184943795564695148477378309519893866828088342918821228733224,5174322843515676861567346148466867138154095403,2535603466890064579184571409199,571738714947331618935316737749576668665710993759626043,196324096725058328939051232858387986102540074432030441603864277357491466167153,965648560722560458964874569453281361697051431550048616594140019456633524734344339383954596729,166172729059495779901203433767468196736,1608286999819174129088052504843963843792498897486612703641691442393485988530906091,691494980519578966802372150090267045028848,5174322840856977451371709639765039052998992883,5709518950208928758036117229259115807277376502,85080409585220295445897991634620670970,5709649635920062369679615039534745698001282047]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 19092182664100532903480451428822689724827026270130818893113728428825084822701663544879652966012755490066578536366173433628081490958946894449661365492023593626666839554208994892462422141388457952336294792129298273442384500120497383065593308264128860035273561756609130989711761008795972328575295563040672465201833382332904268797114994128800147953746490176424954612754317888212555224943598147079111906766315278142593236925886208687766665506230630707518918836307553762742267062762049522005073484654192618669532230303550405809678454741778349371125771458509734496887996613168708467469023729844722247794315466137087032201397581437128899986994307891641861120674117836015037333312917451945467404080076104138739172078669771596022366787806638545960944194338690582020332697746838744104362558506244778598075936246305941638003125929237900811242622321820940280229660986769172840560139929525215483068191747362874530628296772281843410956152223044890325933937288577404515707533636075154532966723653029592280822133554916769777095217420814186475223586083124290712365530392035001880341527936035325190685059972952285139080274321268228918636453442844923776212165555818146414546878484556379966374583918920193103994861886435578275256098009218727678932765313005431634012516663260337923466095573706322779127690641639292892339806419073011667611056151773721043747087045833116602627014863156956924141730393719017170068236829066851180927437049701218113576704670869218777555005455095381410363333492540184155520014737117129402257682373576288456455638673831243046666373751240071741427806776431562710576180177343141964372400377436885337991041775036861733902756518777036385515053302143345253949180619721546594286900851158724462964684011279022127640278481051058675499302655437866870593727717164264378439655265973514929238819200998436317413634386845772302190505637737942608953475479011913875720971271414712419822454713243739655473325974837696040354054909079913628954754732506813885816304145096047531967347135013824071174739241015099456420740086635015040067846853798088968670560112308702669385301681216388046431667855691750058625108830452675516092937272683706294673228103658761830667586224064951641537853824537633827403761562433418640772644300561302735900906427086843211356110199927773495463324546202581832275668635073228760033263128037011712921944482073625191254820018866609322826742221834737400951599477621249712624107747671885923996756620653819217425355123046735278338239183532911804723556890886887200344265312946418305249003255474739690235655231870916310568509783175745237389085257434553368216493033864507926647279350136316152949758364956813592922176857232293298916851849042843644936133960997663117788944648089790041672087580421627171238825797500278174134379941671388013025989088124677525403505092763930308028370277424496002402970595380343519431340833584524595699432)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [84415795537805400529972387965500187650,51427804646292114303763977550032507428362800890279576252277772,11171279979938968432995893495013643741285823905100958481742642994495127458212275709027,1043053935130373091674912010553592523648367133807997578405088118642093418455136919787741013134,884165128854784850836391981755406565756669299667002065906610764539171836807790764911960941749,6277850114117916709369285306512331933640334888129493656790,1254923580184209127039572746074323757429122414640096466866676028956931948508230389444544455928,9479216637087235373051297701701134051915602704103827531790270677347756618424828283522114715280636,1546350085606965687228981647318056264426749,13357212316594578761923850227106244340217312156634991865839499171965995074490112042337,495042923472416074684903282213341040584548303123402670708760238336763483774800065254178452690160614270316,196324096320614694282456560228079560119774615238369084675109287656809551783293,6277832110603618309840519545421543026011357602990636361086,696982703006072403377599915781830193735059,24795396738501280458132,35126762262324090004894,170156112542091316681658199807118730662,295012730663685696769385906,1862084285050087471287615645118,2925457010531634503928416291885536062473597874245964907281346111628790,278081128415299336834934263,32468539656637070861818,15254035992299359008612283017782779,709446516792000495201727153102616958650109868364031487]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1168989775465208383380720313690797941011360917458058208235389019488243542927286080999009262350961841879050692440350505187503343479181208494426858477147184740474734824742379879207843352358346117218230737519214424457407628959531641191753915300819846127222472498240782202939047186094532813017409058114177592656954430606892243785262525185713743397287440810652197137638936510458266438954774160715811566073054603673413104244694598220174517113397410489194419029968768903137016198087450016848049928794222033280793163484672397238110415476692971768303055806751306862218073775395961400975216212973419218772717501885835729291906406684580054648220260774714994060992599107564720045886479724688388876695435163935540436593338171767629418988642708194452199316763732691836717337325533827062232635872467873797886407734381443778761229828191485060406809842368459648734489900903216072653355414804284232277442422845035227331197582087972124012806200704976103718156260805241943700282566365661240005054093888001534154320723151697082951650449528221970210614918510814314534353017537586736206684616703022877222351036322096837048355416363614614974848300258182299846663766024255417541720361652648830337482901827790869127949200948561069404835957597709921803198666218913861869376255730305080622691605060272845401296227076565086400462483546954088959568827743703941608814247039850988961511438827998628243126010801471415078174063839732776964933711334473916091661224672896097111773694583978017981099131135538818294929383007490745335094727690143598840624427334534446806787459345072438555889431437364433224902945488501209276323976373113941836099920915994216175079315488298610034872791894299767545310912221368654038290106370278349870389533415980986579684112861845566269026739337767827969313571600899524105832521433924609413343704822706067501053212190632528324067844930788003580616331670348493562774215844432058630785568515777888787554697670712029896321363791293204949174489186979426125273757459203816788829625845397790449567227577108588322984368112656737576657218210699526486002538471996194785015930015563041837141328053379011365587720645213851179533651446611315266262836123283084135522731104454813839328857504197788500005175169319113644714803535169347298030381168661120732559355515483519000885653730039349024275478149311647688274739392592478229399913982273503367350138760831319811138787919715680558185929088659017340265619717843057720421493199794608097302705269185132643031159764411533004472433221456071917292302682406670847668256522438003940285592868842375886010575467941176722495820938101630251210556894919988342021129721782084956752677459396605153040259459705238206450518783822928731590761728702684879088962325550210320813637712357975147241456432751663239462322632118165042239039301629266280620006355117862308961506046387498623661061582963937628832210433041441474957931409064476)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [357098796181686006436268926930526950632134683878701217094903686661,261155132878006552507344397,1862084279737208899713297311423,355454296696410943427238788012255299898847837201097564983673972439,658863766751302286359367580386674925922025,207357881465456256600166731317808054678705720106045449530180265962,2139382853850444941243904976877,2030448966096610019133438322671,170158709324407545182366215014141847539,1630519081615549165273907498426054486471645629083523439522744914522841880652310519,33588581498849345023593161589155833,261146277720231247856035834,199124935017751565758669713945624126385959058963775273738241730558,17526081815759922472238680201914367]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 113357995607389568816147089000894919266519618282275516121335104289255992683211105686246217210357403543487620754760045005174032432522089814662397015731836520445364618228459011709564929121946071866672953934569069111218690390408851848687976284803557059201268693075045800471767479955041539238854083564883134008252732000841763922284591984374425328314835557653413875101960736563629941825595506831556892481135764663346854504216703225030211285061022981681758782764516361330362405133597851927312632228345496423098147603847835602350143670151388888192636134015080451213932627242898916737671296976916656670018911022525671163904333395654670982914622280425363371413790349885993905270812511717032591131776357572234698214501104229610716857330931301092542491811032247406617347526107212640437996729722675088189037567053986639381727402116992660181445806547026852499191762085463472710536822054170932844228866070310229262844709000282133323935461898928059907257274631429866398724132402425872518507072940378463925212887551045731545215312442499505682884563206093300457052331587495358498564284312913712478952421904220150218932606018756122206910344555481419950724309103221566250947150314914166253065194578774336920739593523311162494018116875866235170851482950603199153805394634996335113107780425446034710699514310680389016965094885029264982386110519354818843630855205274866717305134932537753587938643756338664649251875429318202076859239490877813557407161676963317157029392080210566214177670903872485539900410813330400802483172013036803636187831695795378963276528385025826198531349095939297495625126286333092686671665520834522897040145114241234357954772463840298695189741221357904422983555599118725292289489855480751577856011299224651206434577321540724733998377278662137129703902509091124409926449965395732267678864701782035048273390404684378142303210089370647284182452110690184337180229683005139784186200471132166182696861282045416052575849345921163861504344401169596113837014217793344181729990064028859908306192080815934147336175280171527982017511859353221138732451188353438925594668030595461342107059742307786589279974040382896185763951322401354473150792910225585764475759035868348418163330214639928293910832057547895587742825315005716776849491801753720647909134321516047416020565069059144937958533999681789511963973809650977256257855813786078951150165509614538523383180474492848822788490104318829926719117135969038325852566119311956868716541276625914569934023646365673585383335139504082076997053966085295332035678608023124636197372458250564683521983869825241341416750596986972510619422585935210685173921196290722735254648263378942519645320649943647005283741618596866711607382342807609530151040347396251042805483705144598424545048555940623899492994940122067943269447577784138281067084916668850528704183601085779002580736)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [30108635492477640697863,309521022099644417903323150,3109858921414632362678894290959,2060145019929677868381021693976,5296675774845350692011898156374366865897092797356562344144,24307242984295288640614315581891050881001036214386748255529192,309521022099644417903716587,109424225966435014946751100522361128108122514160609004008994916112650306463985500466342131,92083710196,303476393019532904718559477,1393962748367845812662584252497439267776873,766339125258518418349693129643087976816876020432398700,146230008974524626888741065815195412858,227087112492926790831529512232621405385754820909521491434564002034765342599557,14328813547681046046888524882340065152446389249933392998162370980176062785080908736918,265982276867294045696715164,3397018697829501700118812453278,94768064927,143572607906006375960495949702813739425,17526022453877025374696974108617124,18883581885634657918442856184715283048019222112110273060039142,10884032354509186571883305230816346892091714025,2965778448780081833563536177355430981678493608740972375421825969187317,2965778449986020970605532183437270886852143002276667289573009234487803,24295657055703465561915695478098279042635597590125910605496249685211507199]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2337552141560647442822461975576106908607146319140777828906568179537735291060234916390801154293732507069757855315379809012174125546309593098724723090596763577136639409228053535696840486253044537548997206808861215387537694342545318810070750185842456426709106317995404340617836231423752350396074792256968573461758207211009799585016116119001122610873952319204494367676798873586106530656111369339623246911770839366068154271080468662792004489625714767743787510573355148477158489129685460486129365980904419972915828318190050403437752833057788076242038100529517895071751491420392930157497261063039852259750121225822001738334043764076199518302057353408499158298490965393135944075030270534377453036340151008638237267594747360962356796246048600765852771579304760597044164369923338349317705123182934856729737255972510716957810758101380520150260146123706334029413388720687806903980933960709732884444580071738401299255207720214410420724406575160587258869659528817731051644012972190226521306212744245375977193599896961946045455635358038210669001661534214589629744654289954847645632690505423185056706502594470316736785858994253528061918017296293358152953529504676649762987442603384242149493836433916483858761013078225503774317611681393165737093245543198872157867506097401144690509432798826757678961962980432972666717692746638674859660507246140124194677547190307822579994714012437393274926917626479295950890763892064626860160443932744316752622316247641811293417940205871355596397485075306802977778662309199090495246494897658949196068147475883047737613130644106212919308484099500850104578365312152795488297253375972408448817452135643415251287395453469507075909578938309483133299598748547036201455571879905388871308005053391572172424028324967374735855067427490000774197504086504474109979386669949439261878485785380548508556057947115504181649043832469868389946200546483543984992692791179045051316356380386921313398375499621016072634683429999031775368943572965852324435952381595367045821260960368605486342395898969899860316046270562894128925661916914600129548354297344131646496498055634680034245468167748942391666703555456987390859192339722289485081853823053637881436264563801956101152751245029893955130630215276743979613294754457134997880852765426128546155529762880028079641840683428547885451226893483394467167617645730901543119638796619253267083479754547029689258918714478451704391560712454194546327732398195343274881741557337029014847634685790108123819530567877748232705224938836972322962300466308932877595940062153334485600091714122751210383902475277337905519254745935438990254852150605799629746889730995478272105050443062280419397114064534313946142655300280372808453092147287324983519444079683798554507617013796840426300551131231457400970301466619289484558476379635818374014952618101678193757888511972464473366748185213433195512968337162809458720959129567087943595415485212902)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1509911703645848782147729412946619058358811576896290436710400318925566,1328619892881912108783016750123855933532930,362029885702146402717254454987801432945857734997829125670491548429,23964130538874940386244591391781190800851032870656803903092917757857131414,5664901123599718304351679516112120885784832921,23964157548187146113637262747118082832923220065797098085381145676468087784,649558561745667073966517635882742583566460370811513837,884135289096209043165578048231729496473579510251477697845186878908040742305770848154187623423]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 651809113206478806227625116684287738354788581951824535334209483681748612773500097577262170989289220766752417802618478674605362243965034992727099697781041223037177381950038340274192186283616487714811638488880184350295462053569062935004196834708974224895158869793746177300676070473486881076525011693882350274588519271961566608705124353648421782863512876918004613311887316360471180558229663436717611881187694237736614176358181543227204093300749892100684207054044479834155094813574990183620555701227419503149951069673362019066016584182177698243367633587494713461700188166808476733980756340331380166796128647306567976178145703407428856166088715764300288003539502363113833656494250517390124764076123103609560596234484952727704189684651468725507466081770632126359152871849115722166898921040877856092167992515112105927154958587591048444771506573432137216483324510208918376865747861930773261342334334010232553062880309681531259679281787175268373985326622002395043705112069273044479581928852320303007465803844034343157420272181165422082944489889114215129208138544832268317861160534118667692738904749321528394334596154030016610431244267028289294375097285322894999102596514427948827955543986030848342173660952218691134123175661810654207270689513843138587775314089147239785838058680912459541012565173677086253126087158062198870036394020759024824507062557883777135844301168621379419233406873529158913130215004618137234087247752810125410788153739024439590131023595098762604981625520376357194451442319836809276762307294333478778462755714999989685771561073657916228805400937853785940521624311822320635071711403030430660884656240252973066625920672807828164028204885689905972769898240365151630658618734761601827484444165693718398426119598464271101976396722910063114284000356470903601925153970868765429900299893226700372290097342008578706853188095149474414135092081612163466646988651457630405052626421590490826949493177794316897104634303096288159334790931407259778948430561949576276493467927403778201395922540375549132936568229120758791695764883565646693361286954703098192806469943806662416536501221771694390230505458097976803037898824546443527798777819840877162720674193021495264367223322211547962679553843185068837885416740330929828833806529197298935110412052668234855145507055141864911663451260624338504006621128087900488061930741760942552977292115901023309065107004729651385064342765016137310857869944305394272917876570121696542104778966315596305874964629472497566140822819128290787551551005928029731041872968430431184639792040114257377796405003068581912035993551071459548920679596770969017476915187239468651226001619470742626669040487404290248381327033782641715288923781771308172547099597945707121858232092404422814182400290660270656009517935526630803549312458099965880996453466061350)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [355447867472861578548634578257572030925926791535294806217097112601,28883300220580402643788181124836590,18883091481073443161202157412077714249448926647130239273168121,43590499515403171947117860689985002111267472139780262279146961,1043069852873586554968407002515917175633434021933943566207325189110513560761153432651351354879]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 611179488146997742423711744111546111485476770630188723236535855018884576174228287094056202971349946693981306173493588089930913190388060575624930230657921990153008137518163106951996720255201718975646970118935831915031141736381455053891127185838085239190040019116249261873919260697090386176717995144208966599937280811926362387116197816241523414778856197679395956513936866951933277065293424557455606856141951232791431419976726752155728340163443648273504528755845984339702819924682860799636663455902160034263238546353203628546253949600072551455667536891291048465005676975271741658820053409759372032303436357807560138828780434301463655225705478603706522283889387596782964617232557263363749817354703559628778406903785476073477638227068002047417327137464163428895861994428646270706966454884594373208643030073156360220204738636802143369212929143350586542425574423621066148172632807574501614219420343879664082479806210869702259019024543933874675954280543420281210257280836123168133293974314404515419272673799375186674358793112854906923091650890327007868301286325984250265064236811430860697730000141383648963690097009555956850537915631988469729150517252823791844000409588342487764645223079503057174745231529215080317411730377436956154452041552982982089219788686843591474853172311364141569583079708087017836229493944396798130490052510028619974723375493658459909893299404848145351906313663077968894604616199192768047059597620729303312749912292285529654399878959186611467294288767139881552828649573610167772004648020278904487695852061616588655204929190836154306480282138510875032204251645654416841586612846880745243620729607824028345543715515133334074490962202123633214758143444989415165214058277381515639275405560968655468013532902826993836041855594169175735528116852878099435498558342429795750615747716886842678932706635204680379547613347033315240172976831708053486736614929597555445552104744757157815742707316722414809096172642165995179659884760268113274963186112634191777999674795285161325542067740822468004121152709427335409621473567598583987948036317341829505618062131090768708021563660329473708437888963604139266081681178967320363762077758591752482590472474600769304111660118704779541417896912579546759213643655612694158783870826635498810854365297545880452394600239895635331662672087100719052209112761543712997659739461616057583077440740090895126668437084644720278497425607856836737866633762613888070566917770681651326485691790759908298985557258374433654085678295274132123216152433883439272860080015462834495002778685049001353772867176207747619099788946905092247196148075462346649858461807384096707178792090462377688582132714066697730919211688460743047570193422570209119225262574215659772360685360401251164268347992978216927211795911857665982609959299412580823049120)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2305064878060723042138935230966517852715933422006621597336,85080896432359708217188662077546983069,2305058889923050236114833642085818221178464961071587421870,261146278368855160199474865,18883042438222980099505000768491698902152545963095147088604855,18883042438223710939575648339929633763353208230908472938622648,18883042438222980099543113058606569323963149011367382365662906,18883042426249627668062636228740533211695335258859422229884603,22700304934048160692282663606592937938996685565411790036299452,35557648378552651207485767993260079550905631989732233741233853,35557795498124574332816170394574685980587259388687963367042750,18883091481073443161234825183916122234399642227266797023948479,18883091481073443161202154088358677772695299174145791304560320,37966216360496705982720997354556049995601987054657457201770180,35556250742619381516846945180771318468930171699652802296049349,37966952048151713180820693121912275232076730988238450800619209,35555809294108220569408050227873461677211245736605791308377802,37966216360496706027333378781200759986878060943102587217014475,47139003502049136557410827458624475116400236261068,2972677039846911693,31879288692395890241231,2179028357733001139391969390288,28927161102461859163857,3289501857780220809187489174271220121628527282428621779741347944754898,27156814112127991049939,2178940106148169271462215839444,36012007788691680161493,17710892081741086617302,295006827147074182463680215,41964343430781685031658385763823894534227178698302954118433500392243490520,411052636774753270959337177,265981981647278481251659487,297431761831604795537125089,411049685295701477432815330,20321113927615809644710576182298121617476266743143644718729597213504335587,41964302971114826148822091762303862833046791601492228818474928980227157732,261149819783396355015110373,3387157494937410473052787666662,41964329950811364931056104771019712522625440106379269694105806420515647207,222464193916022786269409000,20320412945960176641331340777996708749629445552860509637204218193698254569,222465965307826231103483626,3525804364289945213765622591211,1257898213499540007081870257900,4313777428245508508959666066661287381782558952373243744222973563924205,4313802110210481916749942996229819840657133262546448240114724073795310,25475914770254169506596976461704943,3763488853161210035821708504816,2535598632217677814875058532081,3723985993964836065257055874803,3367459261470054914375728951029,3451278010906652832102696599551701687010083550332107188804536796081910,271400188868986826937985324734713813540927652550066446011194042778681040072439,249912469606897050685616497825895083768,17525824365341722594201208133283580,30911660032861337989466492813602557,28558890605644399886687116328988414,28884458940920835214720812751187711,318447792873869867814945444747619916854816968279070450470667569432867566153472,1897304054886839651991047436348540059257835383398098337455757889036120977613942529,17525953113526168670173080490635010,249923746626636680276862799100389781251,80427462354880965071798862055761145604,85080733846231645060448782714455879429,69792323650963870831602246492302092579593207475974,15879306736797751089067906475286580788673015559,68697178655777028787448356584016933888964033146632,10883967038906039251530185089471015302858567433,128621779008942860494481291656733814726587713351434,25110712009417939310055842410136344553317694252985763418500877,28271710039540381108650130046420901671845301363537964433769460595582725935,3289422874163997598108990901822824678504471793420262861853503694991186,41964302971115629617844222353790880159272805647673838502646834110503481172,355465947904388362449846341201858425914884763371963398043216277336,34536322565486464954202,855424878407516,4090301396164705704361229643613,111947935582,873017064451935,278120000846167490505010360293823542933740036988786517549835775841,2359265224246802499234667824699018055037206352083831605377136169480036,37780733498543997513574,3109858921414614335079802826599,285339111073832814094217065,261155133040171328833482603,1822363807399419796633300791149,2535582907033158461037272199023,2476158156303965974915583078257,144231542195280535723814552113768886131,2816197508659767076000925926684648433431067462167425147926372244355523710040567669,10385792185696870026214208710012791,941271192344216480781216143023328717500512126327414478067271973222627273370398585,23070556776820034306114125052081026672036099139639389213227368524566847036987262791546,1203382021391119100291639982768276772777856,3109921794411725509774216621953,691518244768239767417667387265196460371842,295005056259649692946296708,28558900509164714133658722028547973,1339513579948089040129841248959328083931019,2416686261895964027211686244237,309521317301386068491071374,26946116418575456061966404060076797848440957298625805457149392469696343951,295005647204031172940558226,294999743326995349807460244,14929042026139203806710990496231319,26946412971403160143515890747203483551105279893986190941507539783496396697,28271251710577226079869053017058722390496659157974429119169535556137938845,84416120086069619899548297712387518367,6277832110603618298948825266790678987241372154805143433120,2416744296533159259623604252577,295010370146974807775408039,28272465001972614711222183740498589346473745865618382149488333167385538474,691516248329770802285552010430205240504235,406475182105239941024628008906714765524444264486392486688903557037,1617751494331845506797688789131710800179963806801001923004825132494768,2654280067161604426718857293746,119851921331930281814451443305620815506905298530229,2305124741167788115922464448169844466457038320488945971126,23070556775914083123166409197904538394914380479884800677314067180014409715057225265090,19437474705775432116740556872004912839469364469855197038417672595363229637,70000367858086887472961063820484841280471394206424588064114713226571666329099646681768628194008788941,288967807390610255246847950,1630467517619634688046354480234103191808730576598437209734168094527890819530256356,261155132878085723250520037,3763491271455138766296455213030,115806115230609253371091676325858815389924859474590237102675760622983484436457,10571250204810975675878742802990241647868669935,69999266273792955291905724932066296201376120033977076811882666050568456331923575386950941881063862271]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2828817850660608058412859446390339667739066296046559860147653233231475682359047253858410963757154382720908344595879885671343465565340996988376034856171115129117531888363115751793226229054755118511625123999139907671406446713342969196609105004931785941218627404161743366568390128068198681020318699171344356045665105796617089462524567240056623099550503276467012845482111728701401081845737948617967468547201162530237471070089942604412121261632583625550099704066901153572921675752020177547312089951170741449461528641149884852454315235920607076963365038022760823109959240623218775906002270537123400540569971955127276788397726311263574149391053255308607031506411309599122674461030861084117523499369954501440520353585052502373337950918871510428072925780293539527082822028730821378641486497693392968172887882507174783772117547756579089255472143660563509813139674186942706278395816840019564074181237762011659038623441964563353537755229846013919355177744149383335719888768547411626813379591717917488795282890465693287819865966099308902349644317553932676707718162975266736203800991191471188070123044111399999234842619453156388932261089823289478138044464432028721792541684418806741569748542094485146099474808643024479082599411723326833305913062436334097885762524336151098388181186029766021007232885862605309689753360866215583022286587560239622755965056586884625799617045638771149069585903504419838899706874574673840375129478226560594334308622609725134035777881479740943204172018558484328229773465190988606081776115125216248844987000367003653844194635229902918264222796487289061797309788534277178188621925052064254530250101841280203903538048018360664408493586909524644179838293392860474877304264550813314423607421714972909118456323233855904454704857788918242334292961527942181015129466113821163383192493202407641306741526238879007186638571382871154253908946371112226857105326746524308060992154267697565914535988849002331877498482771812191887301421114679040185516787735954011917091331678993567375016989814479482947376182725745774138697986034403349852811981803728489537592893925701226150100160957314905109626604567298063682703934271910518807079819260552767933856346187132868481129005328066856236609824969410304093939017215928408269401079787919712051554623540205420075149340472610622230319042041236080858263795446392329452703959926180579506412545879834017825011191441608606043109856671376913958623574517414168077815923066264825167815618875463866210999625314368890073828711441781847397972965455504460977076663657994065552896924516678172432713770670320789913945296392788364296967306735185709693934554760161305793497016223891746108497199008954543077973267884411304814800560572896591148140455308414695532083886358981296040756211615125596125569393684076773243656906568535318829349895264497696604476267372648415885742267370027040050154730697144502543988062695052715245305496920212223558663655360737214440756959622053093900408820472534731491459265910753882412801941786436852082264199648178892865143719008911262496329841934126098015120182566452886350057198402745564581817588558612383666354569496006582488514210944183560739574793730812519566477604952679670554193231662119481407998961110435305113061837441615707680002637522767432017185230944022628716875790612787849302902884389290463933137099967762735944303701926465607446609005229892)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [573424965036679427832141957714426110667446614155449504630465926795388760758597777388671801107366470119431,4129916686052077215054167699475,23123214749892438353622262155472952,309521022099574049157312570,309513936550057976763150399,220742916984809592151043840227684564780565613320835185135143583299552086749268,15542284997400281394503596772286511458577233511656192214334484590548529248664228622438,14246512171879365876249023826807188892587633664267249119264051367526953105,164170043321144034932062507691821133974,205706952756631828712532349973757171800615887429209257737564877306,6277832133989072081520012413113595872674146243239928885755,1897358344576134182903065180460840635153710576533896818638141870042474083011162621,766339122671049341448421727957202160256647739248177663]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 45381747423145772316181162093317721640733106916557900251843422826023429932377503829770973551143932956436819828326492486701169921549814614733782893399499431586333320670953796052382919100439965521036416268226595601744572470042384705824556091647763923015379729806597252730509660279151000502941004919489779979695784329179631771316168891830700899678693840420567015778093614334996046735636695488907418530254910942079448943127561309707562728188253502576698194169715942332278649722984057695709097999077132085590965727280465439347573188928888668984216019188734614548577732445437260785150542742050806620384853994041269100072146601527281716278875627896773458234377698469413265335884450222538706790519087180979028907675168005685850001876681420945111913463447582672532212901074860668552748453743078741773915383929067040733020796939922294950537352183579216746125982023270171255898388664091913404551946233554236898851064522983132441248823587842236515542179267617247073167747808399225941784010599401866043670388266826848741692265693491142927496037377570705494120315505166616297941709951467346632657065652387914524117447647731417037450975100059413292772949818280763343773470350287038219524790737698434756041649696808073617219328777747148814051311999736683899106010159989413559405819067484856046834067696347567118992286907560528223509464649750807122963748959943373282864213949625093200268278802709315517631990402726238855889642292299187089126876400743180587337513790888412487770313045137096784230665095832458130884352937550592768027963061280825312431851900589776267230445748473928917022544299380016878131352022497391868786984102899075864008954879828569553900089309119978495063562615111817681672175590153220112576996397503129948667668620006075542369032698971180118587103908708184885079483268373880735832010072990330266019826321303226860083912611776095482347233098638531719994740291208414746520293165099624404941931814666852882185559169244804421760893424658323006487945594715304842770140345775364138869044958814230686827244197604555914547602107244752598126993691157426613070523583440889990750666521736068797702507776373829471469850463696441950228391826537693710652690512581229987468840012537006978609384600309076967721901581621204812750416131978738401195073135719488326974316127786390069710069732089566391961330806503087485326246306900670691075557014685821104621351864018149760946105403550021433062691180978018769927569762550147563720394607604082437563181152474997802467482318952447223514449743264004794319688465812925694848560551737112902098793022872599709640010872206182322945616288888138860596861522796723661329366226982435719791551279504279032790922733125198024940024096447835104012082003783099477200427953595185899591305229148597619576705467218938286791327703237969812057275438745560680868930163092793459883332041952697735652150552689964786741803670329165930428)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2305058889923050236111509923049342676476829605651303002758,227305209928726561501770580,19285561595985944029545684042919190326674383218479173548012387,231597983275038081241268032947108760930392010998926934285409109792076167541649,172797644634008334416493434465391913718254028153555724522757145217159227667352,1181540805411853228528793164795951495017371,13805123925049395597462803868204059805819908799928116460692040722048775075,3138925050481018889291755775290670143004680615750298399660,3451078885772190028767935942900647976524000787624665049114581846356912,127322337960653829782198432440374816997638039668608741784527121698814548973461864756442111]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 752543668356247982043453627289053865750018729094378712689020302753721712134471943363558311505307813399613741329724847851493239570492990610373376243411292504329886316144856159125657585457399143259436014554934780348988886636240422209974362630261757725558427766452109603183793467558211632836870034465713059638224872332081775655974374485674953670494480606674845952890012242820192996253009375402690407102102927860863364628411776638475716423176801337553249506051270565649028941035813122069421562623413250107181277371926234699864750166663659276971993844442452076711851335855870939695505335232170185066067292846799573830329343579312326833216291858655128242294637868308604964974179486846089838086849749170927847314724903681108982422914437388165503094537511413224511469815636688046871180675361034352324482762749035323792471666962445789970347532950738728198479962653155306663913684203624873834383701075556205468494334618952885751469484241696575114586164323179074329416053097280143668439008935578094602738896887999181285244717449569069131295777653828008708711882131151064918558151471333262111434950037153725009665043482214778808122634603325906070786549499582084511866203224402283874594505194968168704616635382989517160650773123572941091286988984436768188119186960895236591283025878416428275973459943402643589034126913648606296087019561635402157538569124747184076663228544453142396080408105669414400557085029222228062915562666138773996219592007551283503500715329588209489277980740200755687127893012561681906270113428327504502373961094391126385539205078714228512419023685747071021452416258517712402627644862284551958327093947039523930175180589847968663723405716120465254958015059342924617469216601118553266532976487474743502444112409678731724816716184133333391352005571508595711777728824041771619880148460660456674772138044909375029136485859217493620092035955333306495365322673871125117248928003505313934952749601181564208917767263512551835516593345746479895035103532946356307955318958768029789347594986660949449878809702492511227256788120516985760303353908227612543716663101624238359173771035902612015432923218812108773865811431114258286883613568330938497048669346044947116412563442702647669620032706179523693154743816588702483102408472618483066074375084473955820968960918780031986524360560985109786371448254031093934946271241813308697498404753463473669992543807474273990444426628909999817232327894696603058954449497758730573466019700357968459698349921390668902731938075828249237789837226381306272952850083323000418786806542578684929682006479310054750019068538386164895416060583565775664110067281277225974267044494799746372024939149035158720735549862098709479979351190699082936368078688814862746624298909021809305699522607891072569395686223990479194564253795505488026676809238400631761259943170818536)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [295005056475738919154775149,233961653082427109436379507774970688756,197479429970025798501757536732065976720162703223072916422485243158,25110712006424783778385296627655904760817369070941797575980371,1415608963880716281620231227679446511324553097615807341857943984284064257459516842,207357881465456256600166731317807648951284275337405113183083066852,66715386210401374352654886928859674595868959126733576993187075013432476297013683184380964829768349183]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 198103506285953933601054994707133761947818363694044885308711607116840751303901850071712689208493712861503761421270017928491353965290713258650999434762186523500230920011455201073823946217941124847740580559052764692808490725111945003117153475968990206771788748979223832502992201975684690181918734370346096765471220776272058556080228168029766247997446160979362604317893677141994037786200262250895984543025882668939993695326592767657512252047150085069178274020075657020654882762366569133909728961748708871795421986573195655496613771590897409481681509493345831377674307374618701217042643215010579625560747942961893540020733420148102419527014415455006205618777586471677105741826311436893096247858597885313040708404847394400352451548317513922779529426967901618687010734023253654678095988332833047333093986315562129167456073765237710591228556283996977837788731846099023664772050464587423151821023903228576302692395882615138710355614090844811116244286440653223371784869305654384194152066299557577508330899872679706594957712047575542150662313452115162835579757497906056159586273657214638721931212310373465000573966722699409661281222163246582702018511826646440008418113730540948335993601111079045605109955964669989753625549472997921636615631047485060885113993814940420748701436499337626687856693051752607565023912124226326512949752339813323569342498926082389627895721793662496613259993214102192543080279208252935205911891443201102085818688461376429530557856902743367287018806496949006971767399370554968002982613609189844391867932768544896847962507285988112504698078586391776608084423245674951306635808945806739053203096085288419692943056589258388096946395771092366608762489889475761292142531174950834842559887396080105722321518925676184818741721629088193019399371946275505891516568701736094940356616520450735368184838178653708131698242823776535792458547267400450710204812722439742186339644134879431440382737458223184367613251220340255639425239110999620206962212577702604562389351416909040136535241339963607591433678027999917633856300964650524202619389028002843356014668830225724875892621886762382831235830960164572285940026175159259265346685897670544769484228497640270135707783349233125341068241461895547637295623729750395110727187071072437649980257619152085138172816849904303437910025866421707125597428401273040105516913245412891079774208611010756216446626170248464331061481103906791295875784859215862029272196067304136461490348779718978718847199016048205818108729596962190657950783013965234356692833851601584495897817830077385982734073888260034262765977600069041382301845699217458732686074027162783682926962096796028090153106155612044440609918252521340570978590512474850143894587233726197669047952531784069870937929921046964538632654296340829415966738522816226637192456013641677519572672)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [36012007784290412426758,2305064878060723042138934825239096407947293085659524396832,2436534405707068896059181266722,3179184777706134166669339162403,948671028448651683645042906521419824785567140132293728103917493881800553905944358,696962762638974782829391437626033448908585,1808404685000566635875149476988317247684779772725872165451292094684412416943617841,2416724952244666249195367855922,27156273680172707116852,2139382852078620761445294962485,2967192746375384639625035175364152063699316046938280982326,22728766788543378650936,696962762476675882247957647502127163012922,85080734133484514815473901388221544253,302791721589540134736613867259092823023710502242956006983121139522,3289273126218240800873250305095076203313352515249391864191704451151686,1808323262172573096553543992542280244017762068064452667516109502045752281320814417,5122595579336397014425927081066083045936226352599356026528201594533729,20320412919632104288150403142164334375679100908914637996213182970433009559,3451031160716415649001252762293005553943711971960717698638538906695583,2545499725826064662607147333565,19285561622924342208828886631249509163300911836777322180147180,28272842307934862809728773161150536014602164349561570600268419530334828543]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2147934023140694762250594270780386516052599559535879755561906952782618309189908345127488600270728901755161237817646837153255709798066078804931322407411402164414042749286074367264071570472504072359135639148122622352347326536349875356451920168851852067048849447720807440971517756066982926422134973944042520056772386535936001279121626425609260797133102841722385415640367723269770688096616232087643749272424060617921566682978202405432795062859100947698303587458924500160434777008555690432619742191133823144395321912457271056174815801060613584242893728633588268074835675683023173968155360776021753179543647798907405577980008088225132705453504313418567915806158033142804292335036432613502260952455857081497204769401823086097913516049441924549756042930999443337188295715401364244219686543621212111806653321939124201546775540675094101356234032699136285221240265081909281483172355890389674110328031496621214479279080489700243664009959608265171268778800262711158515247555265392240301877366553036331107203960995029294730743149481745760659862551896697933446996433588921555811490855152710274217623991865202676483139479692232529114734645369655714563039840318930814661660589381396972724934134435336474497498819388510090031647814734022119197818374038615007231492750539102977441226703534779400997424531420527461636551342237462064294938879790985429663679183543499215875534486449605167515145665964026815773387899944231632264253314351283593394332465998190715156375398146155446536506310219508406095631245997494655506953122051948673420200342050099208949831266032955112036625060717194627595070254091161411307918828165892914874628946233516252640702450420835239066231575897508899256724807388560274773915632810583257447664784370871274260015762944574618391703769627320635793209898353756514195865021308067925819753664302539331636741663512380994253553398066233101175319575159801849798496199519719199391242396501992430659287965665393853731922502081474893495204804476550897084848973481479350079053283012771654338843699060234625137272348612278351688868704183006307182972909953669256891099588004752856619203797060375525001635426094376184918677933997314288091051718464738762834604270215273583350769468723947758627775032987956113020489107745605885288932784604987382684831002950656312046620894464553878837360401693019093907448630521082314247842585012940868835753053848285046858646722885057594695600726918550535939055402430884981757842647408735287485440426842845265461044073222023065793985010364798543551410707969696399006187037403067352244675401142453345004360746739397762622752116620294194388061672115022357180217697802465110393516847362604988286095969322827713874085066028819653372485418108910326363667214528471147446927084955147055171808611010958932360051422890508184630683149171748589329140879586969513985873756646879286958564183010088871443812841231541540)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [2354194530029029096281696364504028390251820398064840112274,2305058891384641125427856133395100393872973820045845231767,37546767388855499855521550798610643218574385061486541050369571463756937370,1904769032765925304130715601210369731835838634686407985084238789394347747841308842,162180744597126237475716571027415824567,114901268596706111367229611575579489645397692274958652912759572202618655766718,128620351630573748646313157450943194881917008509119,9714441358699169864200038227591756247684371142791663442414791352236935142115029186761,70273640728004568510176965415271860547925068563933941914640373327442358285525568638476501216705804493,15903231575286415233894889966696656,1922069673816751654424236044040560577018070,30992779738739344375708780486064343,17670169328485724455631423618396972878044245140863595764040484899755555032,1698979520724253105120092396047634826885625309254593617752548146677333860149335008051932068125,115802802014908726800523489280820781128420976907150174223346544121159444756774,1725642293650961537046440145019105991990569171500671706416304502241620,222464194294377922935290222,1725594574018799222071217650912811828825924672160568332600267392579960,109422283304960719713495541474739505170312653437288899349509373179362908788386695452195234,948683693208412021688748220858754532496556562091861659764307147034713854457313717,12981970327939978393006643297941950,17670196281849971470763991236799358351480077013014010924754579000685394429,1023675710514405535907456992470034860112383]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1287867899418319995301408422301135065529679126732103900983115212922653054182974161045574291373250239842799444500020599934568310629170701612819458221573019181776132831151279594384878108080936565081801087361019750205574790075912059545628275927871582910589745579283452259021837156930794918029456005889985142727859959862294285533306679881429537774647204050134480018663306274975852518102525888934924887422093568937985817679615067125971165503551772965764701203081434826196309664605363355798154149819751824437244589082928704997440154612116486975014973755076202473030576989957569799893879034085646428542516731886916166517031467932287301490665952758882742391104845567265021026127277683584954748996873165189223721646963532978357596208118171822070981407604528056108110041638560836891534308854767696837594771999771562075872136769083714805025348018424358880825593520132805489157362011135294252303070456072778991452866917559180489842850513309512853649060773986151434789748173915097187662065761728878886699204661262515987330969789215425205640825647027394914213414313484748099708024198505304173051961970207117471121440495277111631408717641392382853496080067186284687589025167140295767209628281538591510108313317468427457441788249349255807901330094414867701008544280080123269557920751750326295638863767242855844119091980922818821754161956723892149451539347091397817673426759756071798062689871166850632879613469552809472224703719911497152714979547299937584486749702253889428155284231753658993045409473682554299160391158632213596364607658402789215062102955838570663882589278802118455463652371835728345295377121920952286339963352068500043174850509472261606968023771704380909321437016403274503078217294421630656202302208699302824406382966421023303163754912224527728715375430405685038688164580399980225746859809842280191646898233817673118678277624789825991059421983618167319582990280134430406738351328892450810506801904602192648970447940286249754775355589715373008544686164325462466600452963747931299386818851243143274839504241572186181694606472157155232061573975145833240830147680911034863621875163696910460421786317487532652505400229454107661308026239155728814613023758163787395041007565870685126755249220356979244516391497041463054638471139453388356575995830559780386510889712208770887712436485274938355623731720731972634225245637018727841057254306791814143135790018672193827393878759021143845234714134428760121447020427823931816340618481907229126263987660696062155716625662557626668300186349764590427180040760938505173323646412388689262263642410261508468896088994684360338733732086245051509213655207293561538754278996645470732980332047032772231217166451267228612593038838065259257761641432243617309101487910634559924282433774288593891384653868587938273135636209017071173953689897822578661313365348934582715816096412802896791788924184163700092223286542222734832767458694)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [426765720950691656703998650,281379259023809843275330801153484065863153801150757869,281379259023809843275330801153483770697234223288450030,281379989997646855729850442534069385681701557799910383,362206145797776445266727926680194343659243423190383600,287377261966434215854699263245120653052859676990012401,281379259202226699881330094408581590994895006821678066,579242714889139802599309805407568940239770066800179375103409290232,205706953320659032151270583354412668901275925301963453903243738110,281379259023809847928115643460549143922463237910723583]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 92174882683616503044538952252160248331097987663299655442042857744875858310653605343007108516366756012164658551821915984898902111720092532410751550397372782680157053438934469120972731781281284240255638250191463430349487868715589346010528405515059341146256022317102526604825573773797671502382353888748228212470126454361865920833848515568029158737524841268659395336824387985352560269587389928942810510004918196824717449502707026000825634116057052097269501643423859001057111681407873020974739560670924724738001094236017257254856727097737160080100201016110485288639272399507696808113250601861853478975807331975236382357910113226969304816326547468076956448621311292042925653599751140148065567075263962000414830956284825623394574788725345663405047665789855558127616218411966006121551472507408614671008148745288814360232474180146844168856270290052990916028781813780397680412046030567485984533963037372328137549987981540747283322824035555379722813524671399487602142264002647347097465360215188677827418102786753354670438503184236989403465161156134073760416424683293303266805019449678312391804626603671079786898829069745937566778793219145063764386213942037454586626760819513601684929626394885849990580145983521007476239076739612806964119964535348384389480692044594867790192050657628248788954751460295331643330086607402162125816376184338057510317367528128432216421200067573643445300346830008332270861460398219833041492489982205097392872313069121829447441578854212164861552379419779658393031048652275502108932985632574497707466871120233986093584794224845945644626105956397305138953677942770881157106471667206357238830819577424530001357333818755919961856317418176854828796172780634797107540505550574778322780415609129369209251271280879603660733306016723740511771659486228749582210855397724761769614714730145837310789276850193746205982094230884590132968037302834806390739466607356480958970543276819647255963861879371839154864339058092311548788885896110433898761463193211454910428613510942065764016278143487137770897773203164927229578433435677972990089056492850635336263257671668011994966211696697915999335085849952601258404009603574571115249112828670288210753696471265606647785252603567836201589230946848753713745005998679272327334156879529011465755731935062361566232747451420547241186053964587379634215824553622079228644093799383270064348237042642245909870410125400132327422493872264539586616942905926748192311169859879296505235637819248559853168545034662892216949192402616625214720100824210224980674927147353239745000495915359818257548510367150406410924996721745526195551250339180161111532764798447936522617191621686083145877765424315413765450582176114557065521350171542804386846772723622199790616502582157869353408046173516379999292144725334795107044686420039522264067100362077851014222537416190209304276806187976332274599527608619247463995249)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [34348054080054912509195654437681124346091580587466]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 459 s54 31744 (Replay.Compact.unpack 459 31744 5816409437816712933506443692053354950975928394600118652607389548863028977472573008123274915852731978052903780479218405412761270936901527533195396125415297413461112393027404369413111254319722966028857226629572192994242265099417822788852691815435817377300600859149551074452203714934817512268358300319989007345046590127394729684841607950425932166333051128525450771016691106544645930718378184998507322430580157191370444591807064956720338969325777333059304763684057620509218986812839658754904204241762563259915179401443599405793929157343527743605463139211264717728534888778468057279357287476681256795064306986949404785092707223263242592188307631926426263351847772193425320666595562096150599105497621487268934005431152517930408451397194990581629929114973484838366031890583480979730680569420640649130910944841987692154720302846344754137377112118930375221402406810009033494525638322856942510744475089704318119025215913183953391594398636125857192027860054107598451227590370781339437770248848858267191946038470408164747326519857499181418784052127497649336428555139744714553811894224643882980934122530291524311484247091518879176153115684997505539246000204027740216599506437632169800624777079309200431641267313871774831397594857820877903274911587920777276755268584560450945016091836884571641735646065827271034945845205169269908215299708402882192848753698029357318069317925130209558881587374257031040651153799805495835196174052288305242801189332866987796789187450084424333571256911985462767293292729134099697934580480521846369599090107131930834123320640488690142817000047970590729850696991066717360433207462502005816421800940997657067066512013613970456160552688750688788264725192724205451311513071800665799425921766958458161259361902912734851983316915606972820951408084244764378038955921561897234632107726047034359823653552764697613411036831734103412210677463520006932694217811308537436396930996487358690077609731116636459290545424114169701588250433257923258401149182264280085377949312854547291303557407411382194545557963264097304496683122270360182686612180435376783957130200424400523541210243379453630772209999742018080126066270064488330296617738318875488051784840033580748742070922420031970751142248201865386980423144828787818558184828671127004778796052965796851595748911565161310880526807154705894465962450631229707178100304900875893404702648384897737656385215010056485938364199659473661689975438068944908189574350239136065632745783581772987323988853975576785602062773950126514548783284183276416809101088716879110734572349552852729859315074138)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19807040633357985876678017040 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32202
  rw [show get s55 32202 = 19807040633357985876678017040 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have bit2 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 11 = false := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (19807040633357985876678017040 : Nat).testBit i → i=4 ∨ i=18 ∨ i=22 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=55 ∨ i=57 ∨ i=62 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19807040633357985876678017040 : Nat) < 2^k := lt_of_lt_of_le (show (19807040633357985876678017040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19807040633357985876678017040 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=22 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=55 ∨ i.val=57 ∨ i.val=62 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
