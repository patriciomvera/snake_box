import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,332092513292301,340888606314510,340889143185423,393665701318672,464034445496337,393666775060498,464035519238163,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,389272487235611,406864673280028,371679226531869,512417789546526,406866820894751,389272486318112,512419937161249,406864672362530,512422084644899,512417788629028,244104736247845,138551082979366,389274098044967,420060960624680,389274097127465,525614076891178,420060423622699,384874976874540,525613539889197,420060422705198,525617834987567,525613538971696,406868431835185,420063108370482,406868430917683,543208410681396,420062571368501,402469310664758,420062570450999,3268289863133344099724308058168,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,282920816622902522117689407,239714206650432,486040249208897,521224621297730,459650894303299,486039175204932,521223547293765,521227842523206,486039173369927,521223545458760,208928418009161,459651433074762,490438295785547,525622667874380,459651431239757,490437758652494,525622130741327,455251237245008,525626425970769,490437756817490,525622128906323,490441517404244,486042933760085,552014168559702,486042931925079,490440980271192,552014705430617,490440978436186,512434434576475,525629111111772,543221297156189,512434433658974,508035313406047,525628573192288,525630184984673,521231601340514,521231599505507,525629647851620,525629646016613,516831405510758,33021399144,31409672297,31408623722,33021464683,31947067500,31946543213,31945494638,33020809327,33020285040,33019236465,26577834098,26576785523,22281818228,3664450022650534889795930886261,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538817880297623,279308438048920,266113760596121,279307900129434,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,279309511921827,274910928015524,274910927491237,274910926442662,279308972953767,560818852565160,556420268658857,556420268134570,556420267085995,560818315169964,560818314645677,560818313597102,552017925607599,3723878398533908750322635641009,398064284766391,398065358508221,468440545136835,30506893365331175986269552153202887,454574999821002989960433865,468433028944079,3723878398533656513547049144528,3763492480381300689685440237777,36011917996005155180757,28883389355891336869634975299932374,345287726633180,111413072093,102286266590,36750057930947762262242,113023029475,102285611236,86176993510,468434102685932,111950074093,102285480174,3496097431895766654288593293551,111412809968,28884102420234740509192335382581508,32470161148251430588678,308312981921943310526550279,42789360164889935380605792299981113098251710593610454708261167,295005647095979992025796912,696981373615926283982748220930853237166386,3525793483219698919142050631987,1938453072505124126963317885607733932200244,250568889313218673551303019961871634744,3723878398533872666546276143417,3723878398533872686337485443386,101210689851,33207976841616005435710,4100212171066779974075084869953,2828570663971066179,112486027606,101211738455,3733781915305948501027127824728,11151728447728343269381988608708802159084147044,28558900489821163078034899139006821,28558900489821163059899554081837414,3477198968457204071,20284875877634163164006128634532205,3763492480381300689685441286510,110875087216,94768959857,696976719776319439693567222224401157886325,3723986006510153318634271969659,27747505070471363116819264557584765,27747901236672704834013159349850494,3763492480381300689674971222399,409051883999616,3763562598521722343127789736321,252568979091303194586183087567119716738,16949764273098238051742470418896503136633885063,5223346499117536678998996032327586233708658205874822582767,32470107067667943395825,30506972598331164416485742591906296,3909597323735077369,3723985993964926163634930586107,23171650879269461594623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 93596853789927477631501861892241350027351446262031971902586322339744142546246165019833343073316909558657354415730162944194875209216143574441255272444210489464538458159386527144608290246321668227311601611673075244146283405537526840354255802709275660307560238327863332508706960354525969478242309445991965833645480424497200478202609137110360435440174368857195280121244485095603562267401594014901774667733518029564681853121659330204218985645682417034773564325385345838386924502831656279712539812102777016678211467109555088345615461855994021776462624347770141119602230042729921193787384857622640605798668488415200451593241631110831481529356228735251511586781325019309681889844571685868401704890158205929752902585855460866196045202530191877187082862461663680529299404183886718598370383041398819794641841509263098750425629681527168244622973901821675896744486082722883766979374585486661052998278749312743524905086330851919328600083161206959411654559081871502395098705549898978302426090414638096729039572839033805705322639169620906948695856714659206341805438931662256985248886542449693840108701853175130063860703948471155604725971962853185891259958591534853035053875968309281630828510410399502983994901964624069852411308233949882036410579750833844283599503282810178056324377827525712143146243627702314505774575437128235255004760130416794750283006763597592077829032242446961517628112088529354296636874519470668068918795509418811597749819434655214636535187595808486959963156721323517247329397309210285843470910025718467341534207930845605922020119716152606219850620498646238842055246037650354251299682821100504110768585600426360166592892176509198510982516268896900963481123417302179637394950748274625674832472531950067124125953172625355602398078762060079214769212369784207027494803281403589958127193717014594049725586319156539977677431072998873481103122964905678755875839535604658212001272574284597862985617112937610972676877255663149205048875554862466472783591311886572757657912237423191241246794193460067098231921206334831074831402818634278128921664457405011208770398015259769766491662554404074550320347418225738591535798190901034074117636889173018872826301231702996833786196247527863325884648722548123459458532745625013410633912487536746714506469784811556411517667239777729978265030685014338688962862352449494567144444638560218644775769045529847112084226668781384601244637176087401328388889569126478749838248631114597473849399061263564735931472505789529356933316445363973765449022781567785046104774851173834193930632286898059342651768085661528112630993793838854608556449412348218751941555804786348264216748739792597427133885296187964070789914867354548606443577011036793141177415555866872336662209026479278752704398405477000667188179625670179951077254146355983198334647674946694435350828453413238094006404281628893261813848166390911118428126302341505634718028568826571777994650491313003916667620760382126632705230470047202407247623772384958401385809016674276214770280217495045538010801631218080686351220998577327429849770861928447631670608591393504098868501502392443460642831633651027560332840487519391772260114499123903411449176897720676503729826741710591980603996578802790282198848911080915848419027688101417441887624902872727259418631461443944595317716036806587942902950607996231533608818372849828685040447195247689800653585291193733879570842307239216865754197377774683494655327116496229494961375228000980937498081650030394700597779997840509837746851385721955010593438615533978704206403619901982677529401188171465245240882296779054829425780893661580241515461742192738375863543735877317032609835128623553624399855078003314247623316039150892804340561104951327654266561044082395909525082114)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3909592900726428161,111412285954,696981372966780231897218115857675073884675,696982703574168056091517481936670884893191,11151728447728343269381986394721140575955849739,1911606726309908463647973577229,42789360236729683924893633046981225062423565459036173021221512,3763492480381300689683561157257,162183665868291610893845926274540933791,5223331519821880265242261633210814516344918997308206486260,10705577402895226992347561985749063910454366966,2228558062140731386156382589728,309521907741522755330183988,3763492480381354750475570647861,85080571636512317136627024050283909943,2466237714718169757560147809080,257530126738967899341624123,2535602259293131206185735328572,42789630000853533793219478891716983663805588465995592439436110,2468265072335000400,5223331519090638715844908758972964758745103512332428907389,3855294611787322238,28558900489820572764194748761084799,301055737060873274921718657,2828570663970149252,37339615071783410504584,3109858921857354220447923508108,3369037809532736397,3410844679555865415138381173752281458099554781399226589625433753195454,416362875137610355536993259919380346760682141755151953527214740438,2179001770663443881926211048408,2179001770368223919152820294618,1377629194593242752040223010466242175210469,20527977483187829758961997841175539,24297072645449020014183522512581252375446175203349861042782248430809682943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 259249862989433502508912282046360886669617097648157817208038194916261520626215207204954260998851491651507189001049795658064147283731765017869566004246791759908950900588962815303556799843570344147085826828489647675071008911164448358283986488326675484996983081435625417517922856865066676819646654223768599558175970550533692771499493234992201788767133320939903996632999607955960364929533443990547552581969704418530413102918354527869669928755017201618959828394213995886407061795195527726180271056665619281289697466628977691501134429973488034663832326204016250305677574077330441346988819792556026338407454394128452114087029042464629657558658219868763549416314279363858352823415121805899808036577879635276436424161934299798444396036332716697743944971602438244285870583624010500617804901505148782068843835854898044440073289723785171463095813652095275088450181398714903795360918589577012387247925231247480808083214846177650912856800400922763098777513958848248779246571129334551211782796188165365009288821976954495725717179690737420114165155960659494449255953422090840845003134035818689004628208923608983148129428809408661845138198093713095514518864322018154959689680446679704284435999816786999830228883407213020965184871097406437678503945325154807272039962063480574822476690883246469468024132737842313470768025968392710450961812571198010589923752931915551639399511678743355160086182349829189836522771958597999873998211161118095719436556404024206504209754241966537591178745766013475906663224149937863698799120835784650305338547794714512050233643154154889271232046089277574101274596563307373363845504591276601573662075123224758709368172463214119221760033446968094359235858075533055582541980100512508237137390953134566555872340311033205845481731163084417426820160851291714876219198396533969880740589663465804017448294202890941727750661053957075254252912683335166817204995060691232981145761189628133246551066312360362510536299007013560355768265147295161694974164363869699213669884037120797879465010317266670919608335981536711846599662361257360726403597897072316541681559012903900603885535929066110583493950364043448354195017213358729324986265235375044361246313308025410220308971838967694223043755310298756099885311210963680172489018354717101854716086741329312736089585721119531614144242137403907999264391874989233429502535486174077612577568499875380742052768789238544442857134529639823311579961715991794137310028834821972346815365173077760572891269399335700486671160145883787025549039535552274889891428681910121813857240285591981618209921549090184900366862515444742645009994412983465947251941076789398818079765021514870769239007876781982047103650062665597717709159371370845805073393399102190876834100410524620136667768044355741580867435805927550875586556290238874801033907734246540610133007913839327471806385504435111665326987045103720013517977893152049646127616526429519235435314966372807411044712353484753804221989612818430)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [637613710826493975890795938240531744686186364865942608,3603145811899356241,25962752096817538851023880478266451,295005647204097169408267351,11285489340842026963568482974810723960429843666,33207976830610420045013,30992789678531565498054730271528152,39195907292,29517817253581004346589,29517817271173190391006,29517817271175069603039,30108185121534821668064,3134852824983639266,3711313577287062756,3711348761659151590,3711348765417247976,26861305980577678693609,31583672463447323907306,31584104822205959607531,31584104822205691008236,27451601799733551109357,32173968282603196323054,32174472690159508329711,33650104160455031428336,33649960036470056162545,33650104151658132018418,4143711926126646516,3351060798986622198,4215751927441757432,4215778315720824058,4215778316257694972,129756600833277,116561923380478,129756062913791,402469848454400,411265941476609,398071264023810,411266478347523,411265403557124,27452034198080779261189,33650680691584670012678,33650536567599693698311,33650680691583862576392,3855534333513405706,4143764709665117452,4143782301851161870,4143782303461774608,48701314078768254817554,4215848693592888596,191337842971925,186939257492758,472847183615255,481643276637464,468448598136089,481643813508378,472846644647195,481642737669404,32174977212080062010653,508035851195678,516832481088799,4215875087778288929,20771713134087215073809799312282916,2047375332365407694500056957029581749097766,3109936301521524854325854934311,4486062474086585640,30992789678531565876379095108883753,409780054101425289357420254657293197749889718538160708276448269630,93547479530522019664624067250888598668719336363330,3763488852275532137509664200003,2069153403604909313644324564816465576990020,2535609513438380711120368276805,2476177509891185314930331718987,2535609505025602480425011156301,2386981745581888718978416481618,101211411795,111411238246,102284432743,146230333483212245243601832639456515433,5709469946223156043013043959928746906203985275,22717170371062338806867943487706492,220755286208491887171258501043898129778161457081046940482369606144248183887349,2179000561737624267297036572151,1053715655224404656260171102906525287379524951521138172,212794558696984766614902269,33913337787772413008890715954386431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7574636091845369860034522473597656584454936724143161435156641139404031106003931423102635992485254603125879881845589992007152890783163603029424728976540828125311951847299495532043522288784003811940769887598384829502639776066964257919429847439198133674820208425286630353982559268326556658714253977911860601557994032193789296475652058195370507756944235517160882211244075055886417852715196407734978338499483363572870004288275415479143688083757590477568829684204068660438650907356747292610854751081697896728288747446245424445918256223286735259266088982367189031915567814105463150334234924764906421854373897993060876915293592692989940790406191236314473509949918849738916773863689011916752936309598084996722572586289619277862989128592574294341354646680618097266627027783287184467730759755997317160423340623201734625273672401071920845109934392027418840612077306748497313013069614434884817133994819571472542779521132353014359496226368354362475929449175760650484386722045321315692363702513827695128609150122393297609337399436327932922002767842966728638860513405724871836008931430805943443206676259318071339008180657399503144504786268615668984363636990128194986064279573767217429486775074926390974811549040766427427963160787143785505980512232488463151954786922090663857676451099163389337899940550339147849981121051066222797326948429963827444977208567467611954001933921196176422530316707568235015492612479684533194794782316314635951182912631636419362742744601655554173699221882267826463094445573440906602319283003214991971221821969537659726143539992809175999093959479036294316206547823086258537961674735325967411493299080048726343922610108725205022040928810068445072538640627852062306955340956296417720018509860595974103388839866872420913729555363614297392498788985509932890662823634035804041363933371434509504859860344569958754779414057964283396508148354789168976076785548214003688475418838125951938173086500709890600897706259636705149650557942629277979951766799854690850752479048284440258875415040135169926047405784328298598403915822333060760232650836715319293582447409636197968908764520818734862931645976288061375683187463366674908723352178675131445709562186870408579670645399253225016433106892985969440363042938411849272088454000465217443312726158250381893733867658917262459084010093659384365114115139093288817069628461878166150838174587536046293572565993391734468296130902056435139331367356062650417357478011442585366016028436524228959698318656937643819974423477566593524282204071002382336904680548956756019023266057643379572998624995902173745095187012864676514941321493438723858350511604775223294583421437042720000494187733389133861792729358268351108539346602156788650464820934394758744090986782808229729469471893014710178397000430816239443832839342810080971712141801900747341649166339098118819787835190720903221063428111147038635639142655196513397558363997192850481104350101620048403364888372883895911569360059537008889252020806770488255296147685548520880512606229197198495834140331048496581326876161260969561447238674759997031235618807976848015268)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3289475547184520548618425186245070012829181252703816428977871578043962,37635699906033354151484,92082574910,32027385062549857801813,2416692306082340262381890442838,401547308005922915609028469658734660264524046423301785345501796031,301058098604396090381244096,1393966071681323238699775541481266995041991,2466271564641497293737410827977,20771713129250330392972684065052365,4169522296563682141103287572175,3773381483992414502928971339473,3050424501049752422387882792658,2466271564641623431916009690835,419653684047074223209553838654693453721373265296306100997473834719,301058098604371898172446432,2535609513438380746304740890337,28558900489821458297997672529565423,301058541002038669656856404,7847140514837791645316033302692898682260385391293930411868,1938453072505124126963317885607733932496733,28558900489821458297997672529565534,3763492480381030438512956446560,459410703171527897864083298,3763492480381300654490598872931,2069121502376488532259658396730630276781924,30506893365320403033687306220083129,3169357424292756897252252850106,8631972789051608322764595488724853165201670619470664570813,10385851615283155049269660640614338,393640733710276,249912470448704741061580530212209956806,401551526414499422580472608514268075094108806265189118443575154648,1897368297116839932283049902915976908324965623409475397061772361742526415304562674,3451292827682077922965360878225703507075939498283722935735075640580095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 61837094439732100102828746263368857968866264166807441218222548756883128647185069775926661005794209890510849262675486517684644737401215899635805202007937677052304016960660417872221143602654727217761948009131605876320971957316019856664172255964817888453480890689985956956372185641286386963490770911433828020916472520900324051610712800938771907944190947125759163313703756042206019767099486863978496087564619752548363588988797376677075678793522387590936484978118994988693253809892313715232075286059156210229750630278623522976698870631374214037497255924933792351908756477265967907091802296501630090207719975022972189670238229835603514917415537852946535641250101644848034770859705576019044628509163448666571438237091634193424578279063177040849732933610231740210335599522140810123547945271444088541701931717895376157311950704394298975650552938796338718066584558270364952982501616262626514071984450373653929575232609455907790881815615880953398041485563525148905913640049896975656028288001112806895939683172150800517012565502466612016045662149636776627851499834763687047891375955739829567890761439702763030278334740737556954964409653606734909967446221926627492068029733682565506576087086362111957216566838913819039632786440617084814989819648917713941302241961530841443042228399159433275468536657050864010504566428437482325018924841991236427559292635571196462421240895171091355779629391469077052337026630707107903885695692951499196267407746173379528324274252301487406708785605898937613913313663600421958542789167133776911345541819106504680430423089618403384099249415432784380707177771806507898448739916311489873469533707698336399458797714887922658252671532880745271561716915543533778949601787814451051609496157437730297837761692153790569669320687468148724104396554518915338077092458451515563595527262433268253212469835340682468518900209364501628426930316652221142173991997480026254862311575638768736766776220428589252356472346941511563580547712486999232955254771789088862332733436747074344537918117938073327406142701164953293503625186307924625616812978012416977204452010230977586207140412624180284342326427582611187360625170445637615489230574966928526632442335234503729380356606781034014289002256524468669668651815802114846707656954749925551551532641861668959876135415998101280265165658758477917870324732378193503040319054756276397703363767973832416190915021800732827956332754396124171788256606961987167459185697031140853919347063402882389841296883555250574945949273718763417830420509676978054852158126050220121781887436351182223735804447065361426815865483679201644643335792514728422592458293452419682065279080386372872166473967013932427303147602871654441281080590622883319697031364425400237533691302274574808832120033274079514205383652525448431023645584244047524607083754719839538044510958539270033210945669492386797802077422632010011997472196161747120063333347311513700538860)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506893365320402961618717065877555,745383749050159555478813810957275983949677660618397767,19554352559233979247999911381571657,547623098325069,4060598090105047969224826230865,3981650504696469725,275160580959274943604685319674409392351,295005647258146966304594189,2476113429001218344078231378191,251482546378110312668207376,28558900526089675608296515823442193,272039746142385536235870496,113023686945,3496097431305398786334775843106,26615735857470217368373908220725567459778474271611784911420824641648695588,468448596138277,2416686261453242209024809802022,278080538119499985328544040,2386998669362771676685198956841,2846466286233033002,8608964318364792093695503382267157236914362676,36750256177291491481909,46773717312046046712997605638513705534516770937147,309522645467146318597036351,3793203032468739777818262509889,1709724840527343379986451813412339027089736,1137534236876143166746162554587711680593435369649477970,85080165988320243955554520523034368339,696982703574227489305465317472948042209627,2109658994280714175353414523232,1388496958548881500465190639003944322734436,20771653702083816029053481523878245,5983500205251256596998901491474674871101296076104332319140,2109658994280588074563848149413,77833704934866114232696258289941956480918420625849,2069121502376488532262019579972065099389371,3050424501049698372590720620988,733411126521987719570601106382350935963865843367516621,1251216771364976938559632833167245903290452462579522007,20284846161028591721209543445682652,3763492480381300654490599135709,4248716608564269051576838265311,257530126901150262483524067,3405101791461775844,22717170371062338806881139237853669,1682779222491335966027931660334425001484392509118493377029512521350521449799032454630718315007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6422626847421877647006490091620045872535912255114182336727531447439825723259202413481498377142889866648302413440646638660104051699994412342590773160768100371797174854935374544680021879621573215560292830129653752476566396395260995001763411390444430809480941745914925449382360930892357844085975260884352599435533077642231101743488229954366407889709972005133627892989705135695252873121082352394050124683972934993647861987078037292166095965803787146276712657850632243038347729314660309304323889514124910400465572216814041548258111022733233538513683072820728298070530282196302507990510594932739411774720247294447780769013474751215446422678342322640965404201257732016920147036287416691859022444433378036367986823823329243233744765102964181061405012836384175868073556354687300433250488718911176550886835557205459458496116165572469513726204100668162487494608183537968514263618743685432593123162736939505337282177666202111154356394009935133851827300412165288386181681025874363834678261936071127462157021586982935520118334276813251948785915775750460776680024896180152969411099781046754370395224254457479379797415147978854044800526030031801321281689828561581812749779560295822743719907128923799552641820064452094700123512340110642711016444426833927136301011657718232919984220101253677520409881283585445421509192988227062134827389530812374498117644182545151492393475053839578671109073049034972048281425011478777255137341139256174073321357718400994798737842771177160660487429259714793304265527170403585391698246341114316770108310456087952378133553241538929041350740911836307327375760732660224330376008853528418470299584891772417759253709331806534599961236091656725595114096395760982158192755999546676421123428813122807197965445254637328409918950295449427583201162623886190712281069180702674117297295923105864783442429276269766127938329533316939993831332789137261801541488586154159521734408179802784088815381360452324721655357078015348021427607876967013174239239568340835472502602072122272270445595564764714016345798868141261383859845667329302740409169034746485832910620700200143380704448300178059595571027644642735826447174241719651210158886978196104184748971707783551329036326678628351205634558407326701775747226210071439351290813403423812802368867796027525745490510749222564897501922236403808770000176692267788261533262306703064084561611190124643096201491882664512914946522851814789135274320173600966557202532011091276263118579141517840964831761219015505399348731148087802187100817027290540750237780026118658550822684253310096206213795320931266530101145509083629828491126283984734042414162307513289242369189765756048633767566929019294868060404315359006269087543952888348186073572652717916155973305483915159205771663484499935489035635425819415415703645986938764838112644337914185634216859879155577434372643098907075309497630864849506122632438687272643589814676750360503450718336520608212281027381244016723432445889360027593478573)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109856503267827194049862638090,4233764126655847061,4630230433353636502,637613710826493967914697479867818253738543099549424430,297428516934245611226209071,27057717172112606847532526606418776264844996679709508427107504957338262341,295010370129103360006691655,3733781915305984529824146791240,362053791946310293114184144404744492718286198754160861870578834274,20771713134087215127826616226356067,166173703189637101787670385428721015655,309521907705489559727774568,396610794333935352240049988039718493546035741805876233087660694413,3249035627183230606620681688695367895842608722669669604075789282286560,110339333089,3119755196439147967406891867107,110874172388,20690533973234595540424794495196133,3119763651097492908273138932711,119868257439116569488974097758882300734837460684912999340073997204820135293981249546034164,2332305277580485719618633736401100819883056235172101389774682269228031]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 68161672233095826167027244128478375051850633931839788724630078708951591382856073199957161397846613192079907502028497227414501936230088742167259945744742347914769625611347180259963638928551256349909900932365279424849366287954459807040602742729069314262835790164733367372656634236141843338126254170586756025986614045959443792738383980490553857358696814664660412490208098559748461677736540661330937419775526069330184734801599651721958355098835995316677213846569362921914520415570771619184912473588505874057333188794493824647362212252904868775919568797613417532498489340947109707671062878745650024765387476825648834358377234718060848344769635231773485278113471954044668399260484389164736987046919912703154767667276499056512750598193636820415296590500801367296689237022235654211735181898786526085402103532717914714607623620023585585893593628052689368901930721417889520856673952596243354529430866811215056171508862646498054888125267676753780735285844165349198360038613747207316695021016837112092567417706295959117291197885082630352316962940678171182970858875648317825265488329199465662561941076100218736905477704439846210756074646696352882308230065767338705607782848365993655391904072324372904922952203649499056441048832769847144249773747133628065667466533086325866770890796818262410360996119732815939409236279045464334582990792399901058328322789448534954508356174640340983604723894514742431019658621129677071880087189147729004306188130936408911617085550309954406265905965653833481243384085247496946305869974525317485329869377543902521157234408000651104205718768272346790260641301901804675960117712967706447495042872853349581281187508717139911958459869687995167190638624201724995579326022791095673194772295376418727723138450522013994937862314327517309694000710447365435633736301350496919310811937441238822077432900374897115726555080436611035680280594952680596212818813296798416450156344148963661008484649670558658904298347201441894017352624031751304596988640023846978343509581474452734253576089804644594651500031403047625330749166642130096614409256659664057926746734501406972903461188218171479675847378678563611467801231136231354104701201119534685663832235559676000535104788291040709837911111413166707751719589248137827803238621473114368803982281294294942743787895356745824677063206068637885571665563105932477805217102415332471678441068759281891068357044822196842325591601679318109953521160032027584622380103903293305443893039389377193137391574889111624463455518924453094207972363393860865220855441392372277066144061027009540346029075468683751472359500236339303405633170404964797210077654750231708591143768480728600466615789930846244318358440182059908327142896440626700517157629440932486813752315333070908717377205029051195211810968557993086809535286889565235281875858752893)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [396610794333890454909751182702071276347974697591512402839940471873,2386957563523451315283724344386,2535609509748563508814213520451,696979375635865440794415236090391373356100,257528946435689700214283336,102284237897,3249035627183230612608454298498500013579566807577714929619101570145412,2337513710559841927693408279689,658572012045118344520138930444592972897959958054509716,3302943990736402194081161630379190325893486162686957320919933749140631,114634300568,26616099857885025227528314921008155578710916186205558298243895327262874841,309522350427347328759078106,20771663611649202150032199376641243,220755286208491882551409718487732332653327103687783327299262251979062444137746,220755286208496827100066154518008991270882574811723949214244358967251337583976,994193424526506046459381210124962862904556376701695934411614615639198306433286805830100426144,112487013793,115168026018,101209382307,1006415640566667832491065022880932235987069366696666158652737943887910041036547417047569112537,114632465882,309517775202462680950513116,44196019479799846752905081502577614232150210931932988638567918,4514145116001622469610332635697500668622690490949790902065229916130830590804739437618445941327905780379885048,11061953714123361615751001996145638655545613823]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2724698816062454331190193286771951088245059072776089098821927197348961383373800816147009847578706788821860581274696313825120733101047037765887247393516840016961580081733190619206178341429083329103008628114342471174237537240090939573838449835717584053881558963009529184372129859422459333351438961927649571143876663042912290020815712418860391245117671952256042539905059753592315964331406596783776767782959521992783460894963849697039263862470636866745320619033055866005500908200246951479116900949529876007390833164841162746864445593933486630255370828978896251638340646273990411879718896862594607557547853869916612532019601749197973094396922596807152182805833382001292526859316924389184156899105829733830389839967456770714409458753094274530339540160156258775346744842523374518130044688329556852249807205847900167534692175295172970521295575636847263077254876718543235805394067713797872099142143455618352636842953335562027214788842346276308523336820144027633238460302046466433250977303992547607199721764975611782283446874471704491545630337240578157686305177446947524413584697438087440886829519541230619420660849800673107988716821490607478435141229074842806310405449292559406118783248707305659938977034341442099959596141753950231781099978205920162191972506761043002926677201983695745457573158089611695464591340423006531611065458691259953212581369245523079108215087991680328901178775086482159265965082844197857299811482561621566983795139357719404971537439392349788616284749240035041416611052545720968178885682416906593466157291864945585278329837904797350795382267064085000063280760366115358005981330308140872712948979909713601119963267906104238714319560506263525484924859474471289124054360392037214751308547785044091930343039117126415597904820637383507555784149400215473273348646835800276176476380537274871917689687564103093561382262579710367330149766258536932107143771980364670103558706172225967456862285081225432733381427863553544037404776022929278498677135728174232029666298941662014224570146337463471421142711101498231536675776294993136668462761392512467697847464173487599391446378222360392265433873761978111740133722788714008646088930213713197822237864462819610714394204741709454674022035649729193803005243369153285063917115363074452434239206225788119405901126903289247764265758494934718310122111683693490479773034559268034612864217441386483612112615339683489254256107358044801557745358709980976812534713004266130853684019488448083191032960099168869166929390037797408345764828352847953210154830882375372094208159489801837211856526730530626817926162229422622870205345932714373140638769845866325242317227492547240194579518990048438893496323490433046152675300801419493740684059346127636361081603287314539618841841634451287131699203321970443110869189579303235930221344933661492129568041394519506449914151460)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535609512109710710468713062047,37783526058004213341929,114095857387,85080409416844732296273599627350253295,48414403605211237171562344636230901169337838260596798380416922,994193424769376732265415945301204604128365703099174743276496230555411932006459023337816956927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 131277860889447864304470846729898292342334916197183313252706604248422691102863034430492197384787472922119451920694575693135430164298493429933128606800548856574068404714066233172499947126839598821137778196488694064690971179928048931440755676492529708483106061650869231313721641447820846016676785797760073056954839572109688759323696907608062140484702294645791260301098755564025280057383112362615308867066954673467251496889764784801753602057445418817710737193619420435083281150724668681039648515699289411120721325771406809595716258315320752221275779888101745600161858311303538479835532608066126836018031149466429069537608789783856549570345065358004849044985594826491597071854073465098044194434063461901013554313805595545494669457794587001042890505284080457404638766622435543720994426367440240473545922766646550791922206709106247002102593493777485379877910863159854051115098230852163270326341668303911630471319014744408187121648898917151742123264232867500926739514255398460726766164936268271107937556266188902703741527159216712954470941222447094446828319729286538880679503549393511371277418330533887790621003427813758392141231665289751194267650201414484691069597080365071705816154513293026458863619119337968859002816490360120719842720616263321836734868037334064677902931883922739114536785266993964328362349598972492318451375271589581383136777619178648223829180396486537016945545675875004394426519298376869837749614043387658130092719588430019976603285281627495455367134251883760268275029414982268171918682367908286176200799080286937668344804668593353734417644738421075533799820013362337143558705218154083032469758241066314646418599966727902374253166446821418980090753936714564106737479297362480270990355805648934652272826330483227424065744898635881128109720743671540337435694336276203864204438902856838209442019599096141555213021290749657543234011356611263689784076981595491773088283748823729720549590541228041145072074791622039051220199259040296483598623493110953157795620516917642230386108658676724807484848197728091722089770045530789696223295572222639162339751372995397639781887083400789755011017849575751657642548820093056691454494909086318078219150915243709886147842645849407556298546509195879271952577090436171384280484041831530243418576276739327666861399450004054522505423432789851261312903471790257899390286641540963121839263514704694848473479117840616078356580941309461908837496064122107354597608430938046287069108861633169009802066618515207536985809872509243327346188000899096070442963462067807010512106109501228638384203423035520723984641297416392029517470637037563987465145816802275344584446254949900305970056738896612255676326057064781028820414700664036906659461321037218517915265501596102085054027197709675866882084)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3733781919438559667069225148432,3525797111177821447951516573758,2047223800130499289174286087117821508853829,5909940410886059517145009054500272242168969235217907294493,169494257635361510844028435956245078302,170161711675713076072135289223885758781,33588908374265346747397268000874817,277818063226805817298431785350772957513,20771415992205140432098727211344208,48414231905841706629678150188591910471471615453144099041419696,3773381491076774974126438883761,3249043854706507611221410582065914361699576794687405986367909598437830,421299991484900353821765172676971062939077666326362814284539994571,26612432974071876165585884099518930,101211873756,3535711512562530955135843836381,2416692303573204730794384957919,15543137314031406062434208464405508758270340972046093436380060467369251828325520351743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 261785720677689680442259968023705188828044627518159093105733424792571474902128032301970425754869767512627357390123717278679299278901032299155512415220660161485799686397702257506122333050176833559441672630811966566673687196002478172790533362783999608588389085324682057907258726823205925334119302627088877346432562882016737651051314202134371865581727435500791906383666207536694548666431565047697377329075145201412726587046335480018356421390570344798084667365933030049401709164414519257309379442008526414189323687635536304059570269264779499316277495925031431918661100371578635481906335653070253203366123569104500536798918404631136672236645648573939977000854437733634505267024202506103415961129839950013039234004984996750058925931313043479036346581724317323899344539183473166041915163476870761280007419623212196978047345810505139956240722361848892533445505859520608734348756100306202028103470092491118179115534764747895205913804412254024789969476294818110972678350488675117292284262521266562075085813545469593542843128307994787343040778663869162201589708852491691609226374265058449474401012470727010020492031492267431036346326840581213267009889484264265381715479844297346865152665392990231491375232156563652434894324701726188646321059120306479214716007856420146869075569529839091191551887751891571433439764774179995854208003371929240597092229144593706689425561433720948337373709860087780962447352932344395320856202359747245415626094021844712885619620389727012159822900278021035943237913922574164762337007673630175973945846851789723136969629647930544191806885129667635627177729760233547748230221478429552472813200846402769719052642153484445653603224873241803936920456489466202978125792055670515266077830729211076604475561138877748000930140487287066054151264640892565935505882979328866087055050696666058126468393574410262146523272670852737197290017684690700880693741452428517308817094462150501756082557733874653446228617191291836473546411950765442646373418171465320861841497254779868758972406999200377349094799593545895270634007778472211591540208631283215176524759475499949467420975909682592891788118105648857686992933710675758095319526414309300241732002552658106959544973114486985646716149266915921604793343905829268359151325299943548059322934274872432263458014399201860489720840072857233301928840041120157189963903666774470834127505558333418413123608758220385777835448308444668231436015072609834881765730362321449146909754909517438602505492564584183802772565857131654732231014245661390660099599482088975347638387017785909170952739915427881126222632940422658409469050650568825290386270233814567202154598967732928791619197491276169611662184292473838782615215011675185991837902886853046952546042573809929286043437848727413085395373522538401045899298686632584674622847847948217052971052)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5909940418193567703799523645518696405750384333497570009700,20771693319789193640304440762835559,5909940405039562193536011456660972078496021044300595438196,26947666773497544624622674565811385285819744082186469119739353110776750727,25962752021863400147132921242690195,2535592584787088904005767176866,261155133526665655663469220,95841592140,237277583079404843588110059891242181458,113021461331,102284043092,309522350427347328489661275,3783299521305122741461758976860,3783298311640982981925326922589,6106183663081800767620848128115407427368477189212478219217,2047375331797450693488095628601432407679955,2416724951801295813707712209878,111949292503,15361012099051096749507857918796671329799403550425813829396328860990221027091621192703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 479095642434133143254376046314779835838245257785980577047474040917597481801580795667457641522796992126384022415140329497684770684893676016309320919675216184705236796800159879854096979737775701000105356825539398703507959334173942296333485355810889796286498462347349563958926885108160830810576855246737114365463031898422997103625655262278052005093482766074324507305340017413000415885749770914701706643010025052513398946029796242606119695941317475644182140636334696897761439229200473285122607653892617527305851678411783184853975793205165006932428435621597687320959897744299003343808979398556036915936124175830738713041584648385447453633241996701156279571327710105650297200858640706941866454916296929695989724020015882608986213621679038516685262273083255942703318245512084340654887333118388053549970555557656062110459979197343167240156293352683758888866843289057631359459595596240001797798295507281029028956233355113102980079006625438263495852174531762987972387531785385485485310409244620457876378929427005479622201091556613628491861614852054095780405179958544076963482670890290234070301002329654244868463651632281229366721904417313840790248126056834343340360446532866652949178088072818370484420583271452231327233952031054556338670955344503378334024395846008345773343429435252264510111809481553595863563722411319287210616875596601339329245020217381075366975289122606902511642422677421196564349710452612612959559999927442380976508955071987509691021559373335588918162538847065709527250643635523369662201704648603864176694773440990832964790971158591014694918047166201384305925425183795994888119558816862215766319527056300782663490385139765812398981195078795081765363519736629486089277804823980973901498715631722691738488517560445860679733305209022574014932988913765195872051590781947360250037195648081633337134896153728272054860993180397454974755827507168923930480701591787204477053915913960978232249688713539494173380792010289112693496487853714908824395394488917794166253737494743961818522192877380123042895684629518299623647504689997618442050604599365397293817810482406944281478991473046729316165553355497489659260395896294927079825673161010380327460032482830322536896220014393323985013927668975013290341002518019825361057019639753405708553258790476477243907958589911824238184412502049799582720901739909987646980617976830186347205731715098128372619036016716512349670903193955225839422229432792423695519883818928754646370981846690127611744730149667391381995578804365031199005020726381391749997409570701592072101276654582142806698655293069031169925000998058857030777001100006122977671754227841318349430326752466121858388262079849729127438337563632706958779364723316941577088905627064147885455170417432828954859846079111837428929951530870197525176977715511643379567275493382634006820696268292790113798653)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [721428272099555921193571948575639831420526433007150165,44196019431904244194636990700999310882868452792203736418723104,70525884537775496818356689277560648221316087457122,167502200840368185860295686196086318462,2900663432448320896,167502200840368185860079440819627009412,50623943416061502303103488997731425432226780435138312925717964,37339615071783410509264,27941235156471826385436120077916494969223098484037898429919617686201542143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 196945686907612520703183055934469228830107189985666673184814846955575010251639719181658880942137113037156627120386261692919705572185839073618920330484787293151018555040714815477661288069892428837529788600025492325217531123111450647552675478742644391934401741380749865846524832791384185789461353411555791474870591617474083812924831371057444951739680265841899221354342174427318841409979849146221636718354230306913605210720814154999112965506977135884374049194599238735393187288602542570118246808457464694986402007465892588663861790261807093943541947231259566878576127204752758888519223982888018866455699107875415959304448121162269407147864091149009385979934497114401487100065599289749748717587983460390286640775547487010780180479963965509300191144112715525913398365522759763853072838377715052273209341966182273925171844539686461555714531634043910427034657197474352301063845756198192078608360818436768340460806126576764209617604961423843653568645953310428656541936995295461107263696467483335380670555602299788756055524798837653874554205587337165751045710495336043197900094944963219989205366021049119176769871061133943768039540556162305067045824500501984369112514139807070166076620913583423184490665239823426473243214694513279283132170111746054897382488338040814608471056296978796556454324923702804261080712616621312437262201528573207372059478491304512262021030496900529940541780214845981154415134815715617875021946487062604289452871271895748235647578225091632780646583796866475598346164427424472716345562457254690097584287886545624496053358580444444138302802986697999512460775423744106634872218679386331040977951368510000946063757003305485140655647301797243130178190347500922186159530176710848962928102314120007647122872513605638788404296191879225727677322538541692937577889270314168874528694477172693455201330567896992331657401987355668365427459513763550546321078770736431612677358393605596145963156972621637160735720936580903683177661803444578597420324181797556098286190214138770928854370836778865686397696807292678709064504525118271735398524297589083286533051608859487390376691180272558285902753880819350294859955344426823185766815397882214042358531371809674952932503643860424086956458781837359358782094660134113331040214748383931008318667465626544081644493382412794603713862296496271674593995870269190699738555123157854684157368140821560761284276467178058036692566331997741217334740758385179143341631059258751740856970221885898103702704031334396716287974978761657569069157161800107798325245179983227586363206435015776705660818674163801979685944344936838351840600951373282920510643636982186337031225698678600086171989869127819066173132205930054099630553485918596255527199927915388647991109746329539763949760491239904283372656469517546909865469)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [77831965416829661615633061529453974987119635572297,302259202013680962824382027,308312096280054001072416334,1911588588438081488895001273936,26947491522321658899104927133483089437223835492560788397561282969062712918,2060145019929785945975986464344,2139403405146746744934171715162,301051014243997462827771483,30993433484732839216586597278000737,3621230590160053858,31732021037371931010659,36750112053307322607205,2179001774795568617424694126182,308312834257920928134243944,30506001942105612290022095569299049,3763488853161065929439659828844,301051014243997454774675053,28272909954656745228777516976565249635788566913586908995802264023434110581,110876403318,92084545144,113022510713,309522645737434884141360762,110338549371,3909566521305736828,3441099793833666173,3909566521306523262,94768899711,3333000191993849474,4558164037853521539,86177916549,115169994374,91546625671,111948768904,101211350665,309521021829358088429119114,2900667845796963979,279293744178296237845063315,111947720341,116243080854,3441099793833469592,543216461883033,413470488450011326327760542,538817878435488,309522645665377284733544097,538809288500898,3367343204000553657863777167012,4053725690921363109,101210302118,4053699314453063335,2139419128709628192471013140138,3733769825604958437173826889387,2466237717226872897385677891249,2828601454055204531,2079929089491877701312470165174,278081423725371495029712569,3060342529211794655077980972730,393664624469691,3367337155829644656380692014780,372358007887384040822154942,411048357058066173695502016,3477168178373076673,3477168178370848450,4630195248981485251,115170387653,3981650504697390790,3723869932510838033847187842760,3060335275214119078536250468042,4053699299419367115,305885389230775280165594830,3733781915305984538622387300047,309521760131528172884666064,2386991418316611182935186613973,30505942512520507894589773817063131,547622561392348,305894982708713084797331168,85078462236202976420017857306657695457,30505942512520507606339600282035938,4053730104537196265,2525703575124884535462131934955,36601799413621196596973,295009779743183624014014190,309521021829358072054556401,116241770226,3377206820907361338047855208180,30993433484724132335303426693506805,4269795122701575927,308309292032646041167406841,393664624666362,20771713123204816301605542233122556,2139417920078073660926666221310,85075865770822368599975559560033871615,696978714916476474264982386933970236352259,268405146561409287078225668,327668424648454,2337496786336146917072230197003,111409932044,91545708301,3387273555357886358417650165518,305885979526554850129717007,2535602258555117275268959971088,3763488851832684163550658045714,30505982130228542017157719531497237,3783299521305176830838654838550,2228519375481486008107172144925,658861771611135318039917327314737299072804,309522350427347330101258021,658851136975565636971691910924628455466802,2466271568036058535243105216310,116242687799,301054408678979835053254457,113020544826,20528274693979708235415436524562236,3763492480381246611295070234429,301058836167914263832045374,301051014117890070554486591,301051013685478532941752129,229719520333741153487628098,77050193731,20284875799048671740443613452085074,2228553230422868340097043965792,35274264416836689209185,3188933404172625762,2535602259293131225977212675939,2466273990020489103136084240228,3733733552221550857218802984805,696978715159736631650144885105955707692902,295010370147111160102135666,2188929472002876404135522215797,114094942070,658849143133859179823835915022408790714234,28558900526089675608296515823445883,28558890615315806407566541582215036,4323598591941191549,37783417958417406109567,301054408534926234663266178,2466248598445738116050577991556,4630248034129553285,3855518929074497416,3367302095947641991225313732490,115707258765,15659842680596105442085650321680276,3723878398533872664338930378645,22717170371062338806881139238250390,4017683700299802519,2139420337929748923379275769754,3260977809439729565,309521760131561166825891743,2505891698054629703074910250916,261158970269176840963729317,2476164204180790063686679865254,2060181287704392399250813888425,3763492480381354750471275685802,2535573240645719407059767666603,305894982168248144163710892,229723652836803212342011821,2228553230421985696149980948402,696981374102783336584288512231770889922484,2505848169197843091267099699126,4630261234711537591,3405119383649789880,15659604969511309263837104999999419,696978712888096815043700384670390925535164,85080409377229438570808282338099341246,3387150241382492785279350122431,4486062470865823680,551988664084418,3387186512698874105117072893891,305886717450398385488668613,3405132584231774150,34399838300349620723728113476446154,4630248025539618763,301054408372735060392060876,2047364698541441415170712255066095569479630,205376111140952779020607747143664019412,35274390528624593086421,85080409565408419409273415886410098646,3723878398533872664343494797271,3723869935315049426208776005593,85080409565408419114035370538346457050,111411505115,3773395996563116707419159275484,276875892503038181134444509,16815404409903687393688016553646282997443995620,464033369696229,3367343204000643734258934491111,2466237714718043645774659856360,301058541290275644221695978,3783299521305050677263940036587,461828554846755164491032556,305894982708768070848751597,3060342538067312797524101572590,3763492480380868238557358761969,464033369761778,261150115777978264850507764,227301668694507496554768373,168831915574386437210405419417130969080,25963326538481764924612279272482811,305890112173789270858409980,253902021276796855387793405,1851340786573205404646491160347910930573311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 31384729549602720972232584746899499576522716632891830815333439041321628186817501563007946824111334632163945333186643950148803107096202403719318899279729656810875535813451092788705669983509639170965940761535426539020015784444790262712882349723352272900735842484076809608609407366388488982755739879836105222696181751233780196982739817060447606816283588896324865771594549782895844700379915040607652493968810150877968049584787194122746184368130059066594283593740025278291559110759609957201197798560565188329535281474646919086319641677588020722887122781612356090069086250648527698006774001286985586133650315302385630125119469779290771376254561652866081348288925856839350502752411098643144274522184697979951198725032030993548659427716712024074641571659141560283559313174116862570847047013656625540778497877590346936969505663923416881628631396914916074591870201643938619626339156901121684264751714100486675461661838790744687426412755885821070283307968027648603802915584588911520554644870444981697058865506671279087271706902692716526585531960801516301648606717801100304149368575782123303301706243375641365601259382712895840940961997492768799315320590612767051003621996468039591429739922063100650022173821183907032879392751161950219246634103961282303703288236220507608371093172213742654663761637042334279548927055101316581212217796023589149222949376065307337405837140648153297126736783414746381738347144358373045349003661896847864289301829858366303741669612256533251851349459891805228188691267183555431185438081239933351777552843881156558408926277926101830088620387220392983019021071780382307342502468417532914595198812492670711032385275536165735603989140816730143652090726516994587420684311569013480931555528817678123003061517065682414279124294128605108315256998702997672223009449535609792898765236486039388760980314727916401211570690774328058441008093882889206707953370275361766498255190706823264712631354785134950855042217175998342335210300406160251327066475185512478559086503060779918813964435409562812650631695791820143131591774791439191216045358869167963456420964157551481932162566378162870351875697115789041719413761262658074300973422775281669049217294084012885460385841965737234513308116755293895740410631738251867051730029761334301863197415002095803174009997728097659984493217657689482107308600653705758517552845118693942898468079053323118979018612970689833544695718334651601619197756586407576871572231700373520905744551626895239264133376377491222701619881681286736593782332320591466147778900665412059808231553802433509311969506219493534684789349580032336384527902346482696519708666720271297340619112208529144413689981919212456819724863366104246981704322408485875274530246698823643022503612904613571343407206501632283087989536630420667869581049170137872528026511471557355827164543141551269252823584219699630958453179630455216017967982968875838049770144155927219937625796732930931512183890171079133131415681573611900991421592327187647073451126513844708710444588646249928457124431540017009614234240458758542942877139100946372344037137050863252558331528582556424379834241168453615565132691796777960766312995193226999586036239342773274105951803029224903811529223039424524101034478554708528498359584664687784534569884522095107064634654187686897541526479423690166269251703842612283528271659943929183038000076091445621825270248128267493600340352273256013788344320077711544611971713579664864732650484746035419480909190149193113947133793534743652959487430245359393741190688845083177681621138076092051454921846490549691188454777916889394457961019115834686923789053187047723095251970815072064)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2228553227175755047148752349185,2505885651211994240328923129863,212689218214041012613627259220384557065,92083496971,4630248007016654860,3109856503562993133419739555853,212694573364364616623779947950799595538,3377240671420984715371491239956,4485992089236023317,2466271568036058467073384294423,301058098586432271553439769,165507141783267514213567019254441715742,165506411458017094789034281427580102689,30992789678532008598214867998976035,29517763210385475905572,301050276302176912354682918,80427705743796209186721612236208449575,4630230441943574568,2525669720921750189614031710249,3981527350535792684,1203342803647942690460396748613150670858294,696962762638974782829834699979537490389049,5709649634588562268607797672161985380414728254,168167706273830821572112055185643939909,508976661703661302822217799,277818063068330149456789276096889235530,305894244658814945802496076,241813648884704646470445134,2069121502376488532259658396730630276261969,23762162853617411598421,3723878398533908695342758242390,308313424697861878548539479,309522645521213707139393625,2535607095586705494855033202797,1388512246455685037051962110923372974057668,309521317409670403855231173,85080734133502650473727616095751121096,27666474501114692461457323891501264,3369037809536084177,9817686608908242480069699531581654,295011108088938316237154520,309518217924320462598318298,1709682968385013881637836440909524742514909,170161711527160271948743985524848077024,3909592909584804065,85080409446555291025315261403993483491,32470161148255189772517,37783490024808610932967,33208156686498232379627,4053593749522491628,4053593714894317805,2535607091159018465829089356017,4486128434318420211,57368444516703568216648882632412609449109192550646,295011108088938300935809276,9318321265368873911149021615724841558600435135439221467399,30992789678531565876357098164431112,2387020436816935488611519834378,4323721752278640907,257530865419563517665388824,291385068013400438760286489,10304702164991478401066422056659228,2535609509748473419240485955870,3367337155829698741366789122335,2535609509748473419229479872801,37635573774458804381987,20203587728492718965585551045699876,1393966072005891313583303992896390014183721,251480184870609704674928938,37635663831053085714731,20771713134087215055784415351220526,227318677565578017557153854616320649521,302259497341747723753040178,2476109802223597352983478249779,4558137662456604980,305893801954709855540521270,11374757678450801153619956985511128278720358769,1393966072005891313579614427823081800903039,301058541002001273374517632,35274444571820121532813,305890847160848200053205392,82955774353,58490900147502390790198005455852808595,3367453216250228667713392880020,275170723114814719611573815743854815640,1889955793822852185390731452974474538126498502864370572361012373619411083783186943]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13223185282376915928429806621212100141329498140374960298907562378192951523741731412114055718332901951213400516878735797979176466771627863705269975092044136206301502820031150917575743196911121030327576043553343895098006565143988237142723257979215458761546508590117625869418092491265164188870372331524975339466405506902869105968134815730452270500500791127793250762095022246905299531149233888233090038802962558639910237216998660526977603478506421394406176106730421992468383038352136611856938447745700172603846620045671454394743744945345038708367366240327638892126267545021103040660950887535277693759749785834318615370026678680074003861963903236964600790799161294434125798322355741509715966666409112821051103673412981284451498835676150439027008658489481834896633359936990997456240563868231511574577725237434219970168599355024788416156123112414454539077983030982192552668852557929049876287326555172561598676744544853216334133640017263097105236204359635047993689031898723803876603769521854451514635128556885639916430076564713354656993680601721425680694802179879856176263684791944622894075629717944230031578547676601868203999406620499216419066616039125648052916329009278385189187125138149558997498573068273475558093758088970492815423600830048059204448975246028980556120750360566709603728058369168381540255759211417195568854667559782857919358568244428871631590588768021342382879229067939899966129983308979703485160407064336606011410478847694941788592813858711913080894200588877603749158396736892522130174834478719688276363243800451365041473418747643104587345967652170915269353686112248794831892213349674424369331062949536558426996558956060237027984218815166907349811749279148502298803064202753769468100103682310406165242500938674782445962992229681878464515214080001365720442911313728167471692036596451376782004792197941678934751407273471666407422147568752441103645793595084316353427667877143505020832374486613701156607982483119856856618124481382323319791194053287657203325955793667948228193092254057888705384621424829271608274607191459919729360252729399029506157554007362951330947878570472652605569246566604428748941242988377915556462220270455201613669955722390308936043442498505988291147701429439835304468135256577147496027911412402891510657459324367317151549116670803698556288772882936460115529877933550540126469315364023011193362468413065214048502261659397881219256110953469072806947285399037918765321737322690107890100076307313561445219011775666419807823209325813207125896415172583493431019715034248707683418344657994455990652835467523689334373633502073682635630001514394578802817733202320081937211698622133582371951162511221961336676902077490914037241284432422759843523850866403502229618202323146677140726740694786988049851953943742284640304518558359027174549516626200277881025091857904278510953557686163467561974372217763066268997241073333875399680504352460862286585552234080508920927105031521410814945882893566116544595816281170726678674216524908135102971435236987447704137852986115976068741578531099301461768823672940139999949495115570803152668699304297625813986)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277847120962875655219191857390331363529418504176117885495,3723869934872273547238477408826,696975387951878086046353748768245974444653,6253339161641029494331303869874604005678258469954650974946,102822357735,15165884363526664913933218418854405305583414001,3367308141019678125708655864562,114096778081,30993433484724132335303425351330710,28558890615315806407443396011273111,50825227534338657466789805772169820159307923396334019582700495,20528145920411066880804085843930067,13738636662837872051879872652985522423272713174,416360263961185537582527505693234785951534339954228927443841428451,2286821801102674122515430239113709710355431,1393962083753946909462706743786357786455021,3729330174547209198,1677079669459007086631643301356326191999986,2608817509806375834337043159545296688335561269168818669638107928995427788459224063]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 11172890349038954924099567983197793372630437569389236635618499512784318310806748458818921400774824892991720322120662012865421074246005460332070072236310858127640486249478535227245457246438374426907645441824679134815166394626301554763234311276221723549055666055167854061183936182391675447604767666191750042859450755023092120676854279503327461965085491322460810651463321236814584525546496747270247066140604153738365281133569174278311295981355392160984869042409149650695109164595797809525606054052366147352098234981502682681307415998441890284700691224892077798631586102368161294573544127635995461854378060273231326446944676658931002233229720601677953896116555421289639799940871030757852256698060871241255316454599242161045818835406902467834957184158844435267435092784725735174745063326849126841830536657728048501362632367134589491023476659698648842583381304974718114144258719933159113442658575765982465859575729873124463357374022555263429407303100634591287803290162015373664920506550598362054506442008366307096976648712426032292023953197986976403071032702965153362076300035414949897779096601547399204362900894291024820150614700647428234408919617575428934142100367939699587171721458785392185233280111903472971646079274640014920836159019745997892525941148362103483609334942670543964547272192127920996054181201957030358967193037103805203954532890087352076459018872918801908605714282701091122632439152360422223345967609274561502927436833241961034297746505185056864021713031967887526301013167728595961297868292203060385979494477623729600867459369342263584924021016194345840128847576660057165856698981661210881366502937634877480363718292064605011961707001398146002975998438799863005235788059960025547231268080047980692809507702695281255851844306609248010076304172877883762300542640301891623891840651353136340986436782210175633960778332096245870987033637780141381383778426880425787956859803565162096413389720173053508917319735627519834960051387344198144150983777991491190673671539633331100647699611700348920171205984426714715224561945976171944152711107593421337495213776318515524357796666275566269783608913682226429324364769042698571771044407598115523145464748175302542894805950191376520823977933734201975843817971101970606830003021165930775864139995496120740954274920470933621179265909094698673122672305147946224690449865682925364857839028363561078853957148614379297262674673005790887141536223381440342962017146377429909030863026412169771814340698038369722888376655244369826982846716465497427808766103354489439818536458506501643199243076084530982670668584905691142528981914430069433694607060721690180167623929704313428382383427270338449508018755447354305308814878001322449556589127207622650881507802775295057317807726261048953650559479927829422800731150535318528505003101408359645710929747253459352250700962169691295384240193648387144080727702699339956504)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [416360263961305275123295342574791647891587911410392543771239230569,472846642588819,225993748123297664182642430146966596762,4269801720039976092,1916598574063458259509621684160089956560034,4558164054496521379,20771653705711036570010122649644199,4486062439458417836,15165900697084577683212991300057834766845226183,416360263961185530274840885833274623792073103927052956137184406857,3410823282370890214166766175264024511765716145541459900795056105827786,309513495017344058839838155,2476109802223759482598521220557,3410823282370571455094266070381485975584068881231267203057641916575210,4732828174613590012005210257619133196309209423166464208368,6204290329252792482601701101999187939067596475823771397631]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 263832305730084681100325806407987945486865156932831399226539886017061411287237619668697922647148866281194068257344721117139078114788519373270013748534645986005834530063009810273359486784268399418380842550939361888433740938485519151655589840487531979064923812914499366520689214294165359078763826781452843522565796216344774608868607855346183333936304258368934206505549395338201049534645636165760598944224990516112053046587817548674722179761101015803969581273868482254296557688963739710164883136325166976933981842291384619052263361012018532756773940485876450366356984207054788788921337566905899813097400674517532819665557932727521069748829924155873094940270177539789630354754626886498533516710812372033697989432102366050490918824108046965497523548583372859642229167161179410712304359573741633380364577550615676792916708148585572454291226379583210394109029605976647260640826030230784433113236468129874610470035258928826752064888555917464631708481753356466411317906245115762797240039606811578334634264185041485728147060098424084002786305699712897230242638313302028216387325285423477014314649437446660999263757126398429258530415129388961137046506186801602441107807625504922445954732383100897537353535702001856651300595334370394730007397824786638875957929125199350849781539958962313991270292868933422135433683258129278428175879071344819475787982148635186111358659718016465257853494204942731976540907034540443782251946170493616797861043159740104916179888290140372536453420134381008547922292115719472560834823332096022470199464038088714149438883913855823669264271718515561554467134929985031512663615957736535385828988665058232129006078521121272112853363454691001993866573054872883220875155516933327608498158329556677638231450218691155607066275835982641148820985008670047998900938108719102178822654076491134521811331076145948329565457032527911219363561990599125227543505397508761400091080248080111379057554771590514023904273700596218664334720730524714943152404718566312370233577699238796742245172207419598532207841301136660706409480908681242599269195959115435445025852191630680434356201774211990953772312760490332165822494767555323976048935531183928050591532796732293051098519394423223082199427009545533234169885277501143910360961869723497646499881826584658916759358650662593086424301338156487022434191869278736963766232322030905038574608978052835500578066621888832587094845351336519759749925534881184698868944590760760999317982383973728498568746424807719656072378380972719965062094022891462706429331608123139585524233072747777067675611809253490578051117038436435788848746818002475708375125765759095948008066986550774859956843151020677640190301131151494518404642710554313874340305556381192150593683269823140529445460230391729359158455841607255348746165544729558940955659812615501349691122137959482484896453085889504788759032)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [302259497341730100159819295,22717170354137377332263135310556704,301058983327531287866420770,1393964741804221002479084519859043618008615,115706867244,3387157494051966750919270116909,3152895787706756655,302259497341747719458074160,50825227534324405551100793964118500319831894153243398712700467,512428528086582,5709682301696516845443603174216382146270604865,163513948826715592325604758328233832006,2535609513438380744113234325066,35274372424054317788747,30992789678531565876357098969738829,85080409446566175637804836508893457998,4594223630059449936,4269832506096922193,28272963881132700189385196381203696479907101600641867258547120597317037650,27747218134252147846740,3387150244924393752633693908566,265991427100954327112658520,308311653612226236653710937,9500667412028345833918561253554457883276062302,2594321892443205215,2079954478262363281442927652448,3723877190198438995841274097249,261155133526670056931208802,2535609513438380717723344645732,3477168185889271397,162847711364407220967812672305310903920,696981374102783347463882910898697907351156,2179007819424666690570567659125,3050428136091370625695794998902,502932032605588156948688503,85080409278156758284847949072724274809,85080409446555289696609179166680166010,2525689064472805861821340200572,2864621454982065789,2535609509748563508813944893066,1388501613280131897312077593726989168684686,85080734133502651802055275002784919184,9500667412028345833918561253554457883276062354,85080409327713050205361769213288132245,34125671748094480069173312958983747210871889819660127357665849622588403426,28162535898442218900790269040289635335544038803845666901550162713382596388,2535609513438380735317409574708,3437809561731836831368133544197076998382088498599602178431580098899966,305894982708713084796317695]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 9005601677561399593802886267746360370114080382894405890164025511924568270107489817839303894428006142957543554940890937934603743200934856274884988576122679124568367837878564206712950330419736875747033871597475281891590288680413134448215572622569047904490261558754663689012960470571089206662263180171986249442095680686946623746763672718289005777695827472758154245222773915814991360468228638978557352017777626333882889331660080777935931900071876170215254919055229010207028732766864504478655256929611211922191601609247775138498300537980909367177793710080213588487728401690561819982501204027320964649362742706529191009434682430904446683760141024266687326147986837089480745476282251997707584579839594428979892690878938769726933640909277488089768675809598016068808687077291048233556919253771464196246954084598356204681004477850536911440317915472611583138097321541186843441729042338871295326550568409538753986132137096069265530029979811642002844718665168637693318245967614519199063287172127576096661691192546501673995095198596473574757494317378435215590548285309600788327134914562772263015885107811953099884850695086804995438554594946023617251939963838179833258607208427798492544467690514835524413132409899481048285202389472213997110960318252286842684508281654648668284907872037751053361068612082510203270753153241917482143264410148160664047419469785313325820794697248740313671912248439143816953778002566251441948061882054859574907202758383065083705889670485074554068556064837590164552055830876542374316405425214602841731971813559696365078222701057125857666347480615006850711627897858941880311878807837965907332943840737566536065631320360677008853228757472304274477711008964335984378391382061261171619335909874296834066051118771654001157598620279637921026592047115800530755417081604292028112278927136207253619724279045302414339631786295714553415820395301585979518391901287058407052917620502958245745990375669752888633152072045947018000546802173899711637413112103381386553803437052362841863031051121647241890846939467065204504150747868745725897167548861769057927220343334742132957324495703911935747248097218895331569769705025430199539487791904091919180017307512840451450246771099475690343320098536319534018743878639814100477139495607436611077587622066933727055993928454163253695433588117640395237389636875248702092638357574401882481098557236151208048563987271701490404832677110469852973617012170341078302679164879827018313878418672037248063050765266662097733785967161038400890308512682562664637722508376189613157999572521785729426977036956453798382917982587764264159236118628300525511686698586893014422739595391659560145123549344618418373212313691847117094235581582518759540281895547982898613115755387660542153903828672256138245684918974963331669219671562070246277777761964615127532671417817994041417538807963813222980979827250881252569396260769398684961863577227809581321471601765082139367323819060152337165102293047124653047217838607409988092897532601518413437230339731116701633)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [308313424697795897379827712,2535607095586705459666366148715,20771713134086034446171294494175341,3377255186353266526451082473583,2535609513881156660471224086643,35274444560822589337717,560817236553846,3603145814046978167,3723878398533872664346716024952,309520579431803472500273274,37635916076618324095109,37635916048028336599176,6253339157256301297210214279377264030767502425719162122380,3260969004756775053,37635663806857926160527,37635807867068273143952,6277865081356184566142751337950961747344009166211897372826,20771713134083672740419935598293151,2228553225847157128276899803296,2228553225847193157073919127755,152007589652457156501589629229416287683902421381334,1388501613280131897320932553352704697348317,2548012827909835070762783674103166460869155456357852999896967403909361,2535592584787088904004961874162,10201056660954555071555005802014200553407575329062788149508,85080409327709419738482046385229803781,49017127980445708872144514682987955661385187572795545834074376,120583742864049633559964012174037150090784964030840,275160580959274943604685319674408874373,137392573279148135108542838493700581331660932133266,169494825839859850747184156176257069464,3451292826074526781696164640812934689878646234215810776613426314195428,20771713103860527412232169717477871,20771713129248412454085742837117425,1897368296564417108893676647517470943853402257029369756984824287621729416282485247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 58040323188368187906936773523249160048149589573788050876485165220065187335390292017527741098204471849199493409586214823374151310251914124408645451480540673014320503834924829466901884243721564824029127587614153647627382899347733246414680980321534453514575458216969391389223366744438605092451847502735954690667880108220702429042457656179340131282062526617950159331758122627207322639329229415517866957126855785630928819552252784581386246149785923642133164436608331271180290188952663435930257087440312440753595563805394685331060389743716131145886544913695036330672262794891646438867869854775658382491154883339694151092441642372132127560499948664287197686690426833082159424745286193282542297770397263563401233275658449685118986108167078894675129080902713172645836890469088528655449872610439151041831147895621610558609086036261046902878619894166694793402696612279730988401083666861248811124429035492907111476109239412030806451456076399443231691037970031439510010124411584733641060054942966054514025742096735121246256492872628977551850762345823119387517613178794641410548624396989931215845476949690433653222431745267277269433158887874072429301992211501226846538199075526126409681220211737906034957608369552499735385767767229560602533901789358786639347028301465768156994076988824885489829114044608982108551037333649597155249318481917636566878963085762883606818768563767315360340680452163872295021943182406740284715109990078665636050783772254236258714077930980147460678534301829923065254914317792941278752776784381772234907880529786036281635829578020800568614957488189607829101975433810393444992854666631226879207974478436107708665864616541472566305412821442089223365915047155912245633147649878057401841446472876619351799364658761773093057871471378464858040550288414332945734913270304621426965879171681557759566724127952189522747940977885528446393059279326289595459828722805533783639178983557548509665439624085849644547845768583374991973513127438812263235299918431711997474135860493927440213876444030241558105261705030075021263243653903513235781917013147014909723530299848906856468672122734398083059551281850864208911491557435857109449690096526814975917677239029178434092002043407798275105380912898025162725897018446254812960898335721009510552309146495704440591818113295548536734137332382526669567879566410499356577458726162293241956907718247634273016865034134261523979919365410838209431709496595374692900332890122168889783608110055648628831488549440609427939566246522246692305776110682504660463568095712821142397320829042248962162423003127458291782862323658247346557750923052222236365679826122103173473196227682293715704042915944025416666015337290515459090727039916894264880500310578530032307516440926165010886170179838273819593025174837023208128027963534882697174299843273330881068303950068964749307874371173651537416923336950112765377615985102193944577977190783758002117731493532417286307538713309822276263307937575954301548)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1388519558021275104940007416586412659159568,2525686645587860659281306333715,2525686645587860679074663117332,1393966071437825365387176421834016080835203,3377386961038708142478320349857,308311358410295443220345527,27585225991437814779633172836823736,27585225991437814761618774327341753,170161873994446093104884662605880505022,5709671416650001093298491197036747552300446452,10151792288128241692079687796299741449536945937026879730434,26611551472499923318391359467467524,1388501613280013020013737127064648930702091,28272990831202523518326462658292032866810690582180161850390732750025503642,35569538438201992590235,37635880019229707383749,231612340983602151387313897972702863210410013588957725068710290889386129732572,5709671415985387214280922161650049456648631261,3333000207026238431,20771713126829232270789476226216932,170159439808148145019495716412812309483,20771415992205584108840553857725424,127330230972053135110446892964450621906115032796171111794916889748256604210804755559724031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 869523227855333247877442384943391588245130570647420396120100529132806767569582117172610117106090425443275695058337068203106172012585414537313650780370959997542478465935888212900423768641098564269495728508025414702823090968007049840336394382128387698718789304296875419364182736731791281591959660739099224862023668083242613881947356861159698356211382918763238365343050064215140866983249479019257410623370303822386459058131789803241851077101824444248519230974334943764411893917951501690840586396947523014252844691047282455985657382658157547917106145156400024391400070846409499739591150637687780254381092231956238691867894107355194840532136311244119688993982512479567486950073333151918382599172777183498510133038435248373246401700434389850089250548017952947878140207898613465559947879468530481961886763817871059747023158164554069575344500447051660034251116891100633532512972941134087004367152618527331510554852853121232868679006503173670645121806313647851076684210089307252767341413972074320864080335266281595651513885722781575938674280642453243874499493368749583762717703072289823243725838885906545515546542185308406445929855121702978210172971629196586663825663159079595561866809080418821542662888618063449710596105549066343226801557310774261884582961766462664645550904477695164119837475990978762046541021110624534356834901621113314089785307784572265410580317818199488693127077078970187767592272383710632997394098748564408963023508806274434573284890254016223919751783089422299248792687193718548363598456192867244256078203861425087473156173171729082965199563730665077735927272005755102222179672887252097074320746887045233059774260604778441779003000009632754328474679244737978423037681318852922722978782325691983321179847399013877178102354050971297601499123725278482154684547871875222484011451866320865132157973930376360756591488928091649245376255747977414245356578655495863651763271141778222724083931813736155130894196009171611231219623950662217333085286013536540219574672725802829773479298983355684769670135002617036946046758440723343011009684172244023980199209433501248880785486331594497099734852637557725143651152661653739088798228354130238501289257418776612329904135249009135909442358912034919065386734421074052000310937265620168178613841766515204353838396363360630334021786094548462723712596680112862366553448472377504429143786975114496448580899852405777877148785833248578804882770436278509767357195324284339196926956877190660463538411490200743068233115556820897207145068308345239836224994414332956180898060722571643856267003864600167879620622014279247560609516077622547235664015104089899582064267327735668053767568607788331142791191219275605119960228553933400827683555414473217614695042758977891762658997884961761836558689805113120706723403746099267382818671122217990918352406010767931577262604735722203702611626913971966)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4594197233455870997,4053593748449145878,20771713134087657903736380098130968,309522645683371894986716262,6253255348171199155426061618891072164127484717834789598332,1524614555018073502150802130059445236610186,696981371668616879535610481117577068819602,691156110216947069070723303301805933723240528795999489843836826782,3451292826074526781696160938840226420660604353342296410190530717791531,2535609512847940792173610349876,3451292826074526781696160938840209804986069161173193083943629919728952,3451292826074526781696163258166732380980011459001277872415012943410507,3773381483992360453135567304025,28272990831202523395654981837189355740959706195400303290740936012617856382,28272990831202523395654979277242212911232414532232131336890222018113943012,28272990831202523542846391315669821347225216073333696556475794708511700475,1524634498631644280127201281603835278276095]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 75632323625852399226454064767555187399477113759453010289784748975141222547285200553731790053583439478324402682083302903682440642081735325296447901439726095687336909250298218871606472338915231230699120992199697004261196002631269627753028785475306033071947735307376253429147249209586891979371856822429061609451080757768287802259772122367502535063966058687814504571963350707990886633029024434352170558417479662615177176868145804743311024094062759245502605019224438590661435276695393456882976654599997855970070264202160988071170818575867044651403626008581306767052882041990333164094721118276259301571908945683459340214462569395121166086505429609931510120290854584248704172064964100185163293215302584007801844796805561208060257293708566628067439244379267507355228923825391297611605007157328276702886989613383947642473527699291081735847133413578295799908738776527170724344872555664281883809545813284549940087306905328561257847573424109651536664979884532634423573930932772900903073895333691986040182549333541028372644191166275659995943146174872391894966656763595626138612319788872273294582538389899272638155902153136860581155998857588694267000926924191809175843770285547533337690910800910124423281224858842993491780483673701774679878329474835292444853499381644856116668678128504090499958197429504510967916846700155732309095074908973241150455976580564886180622893806683438474027414949055301319445144592147299835012127612335559257142034350070075009024071902110909148747754512330706388586436175223617371400101431904274950337981316864265022968609100761196172168977055948491041419358688551689057436440081338224583852517142920584510431121452854886714318716565115525738304799851056192117310937106459810238036893484125303436862140190745046374374994576417790752540986012882828078997268142484722429674675204994762098258988480528557413997897860655711508072833524837673284981464978963767976230154531779034384130781475327673353554525029159237505155762113227914767105795510876492132306587262953365172235864975935951037330079227060243608505837319784476416904713612422147411191973109166749811642335083206680192433853380528500859833779224764358241390032563294368021190355026423242985615294948847541247882974588428236265780246817672993250432436487143245107389474071813260363251310011853044776015537719777762467884351507158348850203869521923431254158042954868982370711518620242476914916951533717332976619724026065993902835545050264638325357992022781830082566858398037298945186521617072340250282231279652722941714933375436906573066059727940062769997712593254090373369430386124985235261945026255674555124470082024601296558715848931012030855795651413626598309075905096978128625935409317124618418896862966817505642401803756677261762398664962402801509765768384866035415690623438460321794556717535174882408289551060198305669149489236582851674858674331562)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170161873717110042143558576968635266584,308311358410288846150579737,170161873717110042143486514976281900578,3333061792829814307,421300393807925632531269645854517798460213520651024546379837584936,1372178020602404684703291496495071542392367,37635699906023689303601,421300393342020040940359709331206788956460120202613173198663563115,22717160465124173262914251029002097,28883300214535773545686455465162620,3367337157157936372267916507056,33207904783986798933939,696981371668606973595673671415043409426357,28272990832848027952940248454432563262607986422985174722485605146433271804,1393966071681293517254072448627998589499391]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 280458347563016610331912902934380841304933905369412653762157115827313096029514377949097755822154192350918562721561912817629537200274340752447567608177280888034013122319249979572223825673562459613716122503779633480670239316615883197832286139000758659330376579877141630870211042335950873498511385130458298609266512688601852891415724030221316431287640111728270275029096501338065672518002655727463636582418526212008348606491697816334784249094553368542983673963367792127888582361036597143203588954226582821404731323968274486545260095449688442895187729655922620579380276339494494882755987085204775527363085105594587010975468262067973787239651020871110063783626318533614111693170136922415147401608852452421069048061402952068255860993863308994950166695919167106085283024820034870577025049729889010132298106029815141183770096158415932216036642468347736130108865862769706764977651801230353606358748184087583952513383064785283150695276951518085866178552962053736514257526118121709360848093424675080527827113713307250088773834483946578176940760229593046119347029839364423212195178808019117017870402135316464468711811533820325175085184031673275168254635375716901597508565547561529653375797335455226693557350069534640801215274678723078474174195039101648744196549551934996032164124673863303477969114458581925346973553547287014110851636335418581892974323555868274160120616939131901377555939340399350864293987484325225335675502442764275230160858029037476088996529238412335977275608477746320519328598431819398585986729609287777173505601798707088430989047776348881906785213778757591046981434435030996118865438074429541705828696837309676561485276176046067359780954057586180958418331460647197522368418908296739059215606431523643399881020561822791011494288083072137592143764770722495553953419713853757037322236320571661410130515145401774355562568852774023855759546525615632091079039486857900782708321701103257135877757517362058494611438775903059726198457986319209678206014266213216460858634039286044158657124528738999949237831438743401968859948193244323442997853238947108262856892536310281166990313608769473014498924419076239275748586680639679742352791440182218353832010686992976315898943474770977464104142889992017012971122646020698304763814637796865042046569666273874072759413682568922340605222573436686711461539758995777092776339162630819145711014197189449567489741452589527242842224911800633170515207263428300863641004999349629413189814174084985604188323546860517082626099081125497594012508633096878341876295472722947121408125608141445117785353386798857440524440589538087139688649027738738468935751072683052936409681271168844544567851906786292761416877986177808861462959316501706668154564255830975566744104833603361592427177608096803094619094206756646699741296072760822479202782137288503324033648070206648760186579008144982557794007533750817793463068943711866724)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309521760077484973330577453,51428270671633305778416936166688608412870641100409716012071144,46382768811424355523375555630470929045957684953786071610627938937719208182,419648862717993006373394846078282651945166877757799880864064715022,696981374021653712680776631060793294469391,28883389355891336869634971273410842,308309292032646025866492200,3621195402294606123,327668424522080,261151591571659518334744929,419651474213021232288528489197711593771841061849231266622462343602,51226667791294147795568788583834755218309869510793721180436921,3437784875346901066466395794848024187164609379502308105778831477553647,36602664210315654478321,3050424501049752422387882277363,299847991454552811915327988,265987294813891301225675253,5885441444184947965819869102675795679168610504698789509631]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9695455569287291855409389781050152329743178260439497175914739527282142617137625737724517427130516414354597598003365357054281386285781249614423704554447938250589605042662491968026431248555223309838521919605025945013583946828671805474445272300889044818354221180970254690835923255432885526757178183206983830526084855730955443536162475978094235364675178874010349172475889473850723318799707477840171882422692899853509056450801448071454837753826572818440566731931530764808202621296578064952569385083074623541038339578890942109786412587391802907411096285244318209330440665988924362946119814320182052409775080461407609658850867978035885746665961344048616335012815892517662952953814952267159538651018419216781703859499467617118772553249902083059565914442723079663778791158708912817423462703617847964339754492374827644877027595828039824890529233043535391856181277596773585980865487607041471053729380151183504642566748701792657939727894323119694667326423435734517994804196822494935799290227168598474831315500937936475008333988750854748181989383925780789992982302220464563418080236174328052384031622924938952781836916982214418621166208517312770661550660873512780056585128189218780638155350192189428153579439848397373057240833765832684299938020643537666610454852160759743408148640473168287729691854883905442888459936394728458847222241311240701138064969868415684704493290491332792573743610988054172416335796718970516004399889025810092376012747988256962212408879816684230418510353713919207225381767827623284466358364405188808001301215875510832537189529209825717674049494698633143439041953727799805372035841032433983230938330376015260180679521325588154340500574620435399458257254443074294601575774427853677787467281501471028381364286647844288579365578314741239503498038537338557187607626000514936101719920828494259901384242257406137573200975465053423365387846117035158382033242812836581953716729366945745653874346282858474547792678455812055970004540421775464003428263146280628049438166616547495739761799631095893953598678998563104047489283803403920343852583395921604457592213536548792923289646502821580788591273240258892575226184316938394309429942061023118643897175143369532037705664496228824065378659976626789876807451077691850519766593736698493128003757915844205722645321325125690599876210125942154334531244650756695114453232243581193868625741231715571749313733030236426716860600031638932475508245783212565537689638910709305449527495892477812961549378798436219769209424729331898074637615843083054568921221951181312048696921822378528065485127899127774466042981919277377356449260744589063893568598546171830444946459278097199613030394403761917037054284902583626257953319520931880992674442271698111629232967715404970719600911537068323187790475841143386035782662224905507505773130192859374086642627878886887022796613805135493705469604086359264168)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [13738544065498457930364320006780606677332408922,332092512811614,272040188702045547884984996,10385792154261403776670171677899430,6253255345616961074149211771405132160145299360345282427654,3723878398533872701730648800008,35569466310229545761545,35434117898,464029343234827,464016995138316,36011575443127452580623,295006827147071980487457553,3909313615108520724,3909335605877947159,3909313611885722394,3909388382436473629,3909388382434507552,3909388385120893731,481642735680292,3909335605878340391,4017487970317318953,4017421996933462828,2720464469087763247,543190959209265,3909313615106947891,3909335605876374326,30108635386924524419897,327677014588219,48599434692734101767924456845959332930049949678398,538792912632640,464029343169345,309521022117658833593449282,538793987554115,4197618765567114054,3332927621004278599,3333035391398329161,3909388381899209546,3909388382436080460,3909388378676411214,295010370038993982719671119,261158675986180504375540560,309521317409705596817259345,253900693057180352771144530,3404994012745972565,551988125055831,309521021829217316309449562,309521021829358071515528027,393660598139740,2792522055609629534,3404848873453009760,3404862071351163747,3404848875600493414,3404994012746759016,26861179837974454254443,26861179837989486639983,26861179837989486836594,340889142705011,2792563859868564340,2720464469087959926,2720363298985622393,297428516934245598341315450,3188794843964259196,1822441184408178196353467169663,3404994014356585346,4629973125887441797,3404994014357371784,4629964329794419595,4629973128034925453,2900529283439934352,2900529283439541139,2900529283439999894,4630107279459367831,2900458905568951194,1584749446703605406305039694750,2900458905031949217,3332927624225504163,3332804475701967780,3404862067592543142,3188689285478366120,3404862069740026795,3333066162691521453,2416674169685748197033971170224,3333066177724300210,3333066162690603956,3332927624226421687,3289422884006002714642860770571926271780141548232978896950185282878397,26612115992504192394536138495114175,3441027209422126016,4629977526081436611,3404862071350639558,3404994014357568457,3404862071351425996,2900529274313128911,2900384138241260498,2900458905568820180,2900529274312997847,4017487970315484122,2792522048093436893,3441091004450421726,4017551756753845215,2720464454055377890,2792359320372526053,1862040760768021310176846822377,3441027207811513322,3440890868369669101,4629977527156751344,4629977527157013490,4629977526083009525,4629977526082485240,4629977527155178491,4629977527156227070,4630230415366437887]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 10150057200639486212943542817979670793747442182238864858013928902353262511892155238649991932520099116175758412875088761379403167471116291463014086722680775277931519983223063570827253673550580339739801428641069882764641628385291367695444640140692445183834200055757666223915870254511430096252162474019381625398219125763481049874471242236650311225378462267010480153697455637986537280048520183956635912589489401955417266352747536823236394751119200333000274587343404873842468164956282520047562356744662856678457943990282228639968577127908890744300131682001767136787648115273821551164732327684083808035649082431850932778627937448470034469846014673517052663313592385928664526772315729869055233899599290820154654387797631161850504554182971504909892191730872674514370155976693608591508316403697076571789507774066496970356729383894755004858658717047225280675000233163979653028239961564449316775172772349656113527248307568514841746228347037468747500941284978801362082591570879945191114024719326051742603048789157816255089174036701858325246798797863616705481356171415817448299175427362309472506704650664781744124107223424096015121643420750784365661585289882185764451759688080704931706248341163265443098344095340682363333485136834832141930948159440087243382346943318254921038421133405825571674826656949135731241835760270433273081794238062726558295582262739900662568655205493429667462167130293109924015754911415854437401556520476936660169299034857794476315259056315618616375377638957453429024461838158519323334997217562119987880179704827412870059869528941422506424391617894353382536786457925273425068903139655607265006101802497483806418528014783487722766748813559930014749151655231441252361797899147755168865327485533370070931835056219822116348843900625509958123672979217436037206572286215958710499808660206704909287226523114354327432688505199891893578763949921913077341155885154544913075829292032220551488432346669353527631731126042026246282632750453434561237719223011666451787687457741306459265734034558787644349306301117035058851474003774313121446067952608835748199031846901784589568026939575817873525430124173728702992594504889458376705996759038946912783109629317025849783155328835473352347316137429568760384158558556829417558798179347582225926566912612722337042570889196195657952234205009797947279123990850503349927007071847370092344076365731031737847266848243075774876206804745660833502852668379581818702454853794945498027865163295818074803817740285129109076958813512965132661787367097214972692017625875317623222142935315959560916638383065676609133712786666399431282073048878216196418493182272647841388342299445204441351683172903036406952078109396062211767416242401588362475951735979521644849654072399838261336610010969621301096038962784963212821125585024391446895005876825818920662214148390828326118623961085198073933808058804927784879016855964453844244257260247878809917630068151463050518316887698413086772907734531492051777741537108958728031109273265165566144039672571778488212975652313054994227264254858830608435239569646956172182316945854546697746795992528967789262939972632913241004644540726500602321579336940818178780585115338430050624546953181697882812522696799604843478609398247100602165195035139593748884230141)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4629977523933953024,4629977523935001602,4017487967631129604,543192569822213,543192570936326,551988661926920,543220756855817,3441027209423043596,222465965343991384744147981,295005647204097173703244814,27747218096864454392847,295005056800169633320156176,37783111678449780800529,309521317409705588227324946,229723652944902799149251603,20771604159083880686265386021043222,309517479982482315373722647,309521907705524752689806360,309521907705524744099871769,309517775202462693835422746,309517775202445088764476443,309517775130387494726548508,37783219778036588035101,309521317301597208548686878,309521907741557939702283295,20771663611648759644268030440979489,309521907741557948292217890,309513052187373504032685091,309513052259448690256657444,309513052259448694551624741,309513052259431098070613030,309512757039468324679859239,3404994008987876394,3405062204747037739,3981597727599246380,4630186451814726701,3404994011135360047,27893711073366799957041,3405128185109560370,228505427822304283288058935,3404835679313476666,265987294922175630145371195,265991427100947726281358396,212794558642941571084336189,265991427100947728428842046,251482546378114711788469311,268409573888082164520533056,268409573888073368427510849,262354761052225871796812870,30108635455098540702792,267204780931709796950391883,30108635455098540309581,552017923554382,552013628587087,552013628652624,4630252431102327889,4522135253719858258,552017923619923,552017921391700,285334240503034159461448789,4269929250501966934,4269929247278513240,4269929250499738714,4305958048057801820,4233759698275679325,295012584026615990945004638,4630221644776750175,4269863279804300385,4269685155697146979,4269863279802072165,4269863276580846695,286545526587043738820197483,4269924866682535020,4630252435397295213,4269788517574786158,4269775323435252847,286549955228785302861954162,286549955228758911361662069,4269801711714319478,4305962459794521207,3188794838594632826,2540322667446680699,3188794843963341949,2179001769039697793960267758720,2468265085219912834,3765255598414249093,3765220414042160263,1584734938414475596268090965130,2900529273775864972,3765255604856700047,2139341748600321390945778547859,3693261764239572117,2900384138240998552,2900458905031687323,24794892168196845517982,24794892297952102759584,24794892297952102497442,24795396701117885365412,24795396701117885103270,24795396632935279279273,223678138114639618760293548,214005550966207424289488047,223678138114762767283829938,223678138114762767284747445,281713661005989285024939192,281713661005989281802796219,280502669871779273676963004,309520136601859309996358845,280502669871783671723474110,2540322671742041279,3693261792425688256,3693261768534932674,3981522957050461379,3981509762910928068,2540126954376936647,30107626648766975098057,135596509685301224903184765609305324749,223678138114762764062604496,26861179736819384499411,280502669871783687829601492,280501489100014571170839765,297427631382417280946879702,297428516934219210062249175,297428516826132819005357272,481642737188057,3981663689977642203,3981663682459221213,3981663679237995743,3981663689975413985,3945494130235161827,3945494157615578341,3945494137751354599,4017692487531314409,4017692479480085739,4017692487533477101,4017692479478250735,4017692487533149425,4017692476793896179,268409573888082166668016884,302259497161586142177213685,285334240503047360043433206,285332469507516692287601911,227304030166014491901705464,281713661005971689616751867,4143749286165003517,4143764709392563454,4215875087505734911,34386910944130993798403,4143764709393022212,214005550966207424288570631,214005550966207418919861514,33945342142012089974028,3134881389465746702,230931693140413786476231953,230931693140550125918076180,230931693140550127529606423,230931693140550127528688922,3711348761387056411,4215751927169662236,3711403721937435934,269622632606906276981488929,269622632606972250363510052,269622632606972247679155495,269622632606972250365345066,309520136673969689182354731,309520136673916904034286892,302267762383909433500450093,3134819809297481007,3711348761386597680,2576369085911153969,4017551754606361906,3441091002302938419,3729294959841918260,3441082206209916213,2416686261009979831313793170743,3188924607005867320,22286062947366245023036,262354761052225875018038593,262351219097215336421571910,538793986374983,3981454772028718409,3981632903649836363,4629973128036498766,4630239236962794831,3981454775249943888,3981454775251778899,538793985326420,262354761052225875019611481,32174922995128408391004,262354761052221473750302049,262354760872077488655482214,538792911584616,4414040056906136937,327677015375211,327677014457709,327661982072175,340888605834608,3981393199377562994,3981632892912418164,3981659301863243125,4630186457182518646,4630186459330002295,3981632896133643641,4017696910007614842,4017696907860131195,4630190858450255228,4630186444297616765,3909309213839211904,32025871844267962449281,3909335605341076868,3909562118963477893,3909388385120828808,3909388385120435595,3909388381897637262,464035518758287,4629946733313408402,4629973121592475028,4629977519638986135,4629964329795468698,4629964325499452829,4629973125888490912,4629973128035974561,3909335605339504035,3909335602118278565,3909388385118862760,4630177648204594601,3765255604858535340,3765464512067812782,3765460114021301680,4017688098882207153,3765460118317055411,3765460114019466677,32173914188804359437752,26861684241140236860859,4197726519855431101,4197862859297275327,4197832090420264384,4197832096861142465,4197832094176787906,4197814485347745219,4197862857148480965,4197862859295964615,4197726517706636745,4197726519854120395,4630212839019920844,4269924875272469965,4305953663701499342,4450068853925101007,543207871757776,543207871954385,4450033669553012178,543220755545555,4630243625345498580,543220756659669,393666774580694,3981536154948091351,310712679785004512639499740,310712679712929322119511521,269622631183768794732412389,28188912916191249415659,3909531332636327404,4630177654647832045,3909531339078778350,3332995813542215151,3333017807532867056,3333035391397412338,3333066177723907572,3333035376365026806,3333035391398723064,3333035376365944314,4630116081994841595,3909531336394423804,4630107283754335741,4630190850398174718,265991427100934532141825535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7606769126573544383953144586977854249417270325508493823855403645772064719796302467398589932531392175211976533243220504844802712786061909511633471324311366032679133414347059458009788309139331581841114521810846853346664696376121886182273799702242696051183420554868896024758419037851201900134316469747210737160495522029740084983714620489732090882701292131887019370940562386672912091718527263323756376152571740475866276685555815606911795378330823469405143189217680193015775676231904939269607269497350382403207329578228471352621006659469919202908025721054396306753329349669094542557711763328026750833293431104993529906438563257632840747624674561790488811592172247331236494210707464049854431871971932578991342637210804215940877515187346389759610708775089567688981609170238431316572998515988581813180473415261500936913606230770856720943192718729627186135795868725342052680839042928381037088334202519983363172709739373309118003724517075305630627580555243045050572509201234741074771413054841458244420500888662973864883003568935482948272063172246622413037488580711054363758846580960263247750308319797655374390493869926191203325513947984569492962207670537388300907011195504389548094772935824302704522096085805717095379325319463310104937527914721675853187262008874914217783908459125160415856543284035241305836790747683440699187459067373600083914021942747945217782043186557468759111342227304240281442527318868465280718579649014348592637739864357056834761079029318191927925300506671638733013548129374548081101946122053947087074743273598690145946764933922322098688632639392434957952895044777648283969325212544788625023074317830639931018633193475515813554581674633298362027008033798488524336114096686810879098154581980610574545205671926157639310597386941664185123736144258130459960209711240027975079239062973951249055007924103783496204439244334183819421598496673398398382326281779879856381125155787391047793346587466062866761118487629143551942525434515258162953467126914910904119871324721243729921747720966310454302981186091063185034758104862406668575525263831600966273836712699851062832949684327344155753899895496702406284955603685311047633443024216839896818204341451057903566828070452380144067250515708176433409384844665348851112144508603461044932111559740902099766991283552836579493424855602818464085008631983425667776543930525991138741352809111275390281115838192392626763493879211437471947584843284215869371887339046145965678561370364886141932794652047484873604368262853264691391376762151953324719618147987887606951916778863929399725387710689503362842961479579818015366305889803785475068302326582847260575131943704628477218916750554711897098216505328006901328537044802468877782078489102099476548479110481411555731390481965882033076808296824930482596729676093965280733710189401645390623539718193744330129313816889012195522137613074086466664311048930251212952985728254089255811076206112837629881615806659323944265564824777579035292179280805743958142727691094475522823674662317869111657032928603909242353983560665681421258449069372436283160731175051510263421565150464940720474510270421077710927136194112139657641784113647650156026339659269143773831496980672681273570429497777474986404488599199297190318745530039319524023548602420520779796660634792432380808061427028440948069047538210476857319995961624688122525579677393113804440373618274116331544555247140775549863397690611873277411054765419827428639297192880861512817844560275640723825355271013868997350230756163018989444773893520396862377079422907151007875895593171197529549372259077658303738167794996126373250188832810375111292341240638634051048341150500671987075622169740377149299902661166354228662539807801691136461490371833243507190962671091186088316221441244610734012453058864092967152274073223991769676396956978651302567953409792037579559151395499551729723452266544480400364482576248878670705768197812462229919741)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [265991426992848141084933632,285334240503047353600982529,285334240394947768404557314,2476107382894164710101504376326,3333017803774770695,2900529273776127496,3333052994590621193,2900379739120745996,2900384137167257103,2900458903957945874,194651372802360575288458775,3441156977833557528,3441139385647513113,3044734649991183898,3296967015181073948,3296967002833042974,3296966987800657440,2468265085220175393,2468130931916422692,3333066177722990118,3909456565845638695,393660597943848,402469307432489,402469307629098,309520136673969680592420395,287759176700890805498822188,309519841453954130643533357,3765460118314434095,302267467199971058545212976,37783183744840985624113,3188911412866334258,2972668238117617203,3080825021809442356,3044796222642994741,3044796200899722806,3044796222643256887,4215745300034666041,2337513710559445538330243382843,4215751927169203772,288967807336567059718389309,3333066159469379135,3333035373143801408,252695900208841591641128515,3044734633616621125,3188920201175383623,3044734620731457097,3188920188288908875,3188920182920199757,3188920188289826383,3765464516362780241,3765464505623526995,3765464516363566677,3765464512065977943,4197814496086474328,4269872090124402265,4017688111767109210,4305962468384456283,4017666091199184477,4017666091201019487,4017688109082426976,4017630921591045729,4017648513778925154,4017666099254083172,4017666099254410854,4017666088514829928,4017666099252248170,4017630924275400299,4017630922664787564,3188858635233541741,144901349133823219849134191889670356593,3188933395314916979,3441156982128524916,3188933377059733109,3188933382428442231,3188924613448318584,3188933382429359738,3441152570391608956,3441152570391805566,3441152553748610688,3441152570390691458,3441152553747693188,3441152552137080454,3729418120178450056,4161763684406017674,4161781306925727371,35274102256442300448396,3441134978205761166,3441134978204647056,3441134961561648786,4305931677227499155,3441126189897170580,3441134961562566294,3441134959951036056,4305949251964780186,4305949273708510875,4305958076243984028,4305826106662469277,4305896488559984286,4305896475406646944,4305949273708052129,2139414284150363155545570819747,1584734937823747352389596233383,2436561007091750084027724611243,278081128469113808173678254,297427630913880183925653168,288960574339203587943448244,1862017788374426322114429468343,309521021829217317921046202,2139411874859382312565744090812,2535586537648440792181857599167,2188929472002606168336065117889,227302258882196275537264324,279293744088092273029693126,20284826289905448847676945359847112,222468621639056402794036939,227299897410698060177751759,227304324917506126621851346,1881862307326966142293371600603,253896560878381844193492702,295012731402221048802197217,2416720103701300881718806068964,309521022027578026697703142,295011993460532464421453544,297429992673582371053256427,178940503226575527728791279,215210638998255837792583411,222468621639056406016048886,2139341748600753815682359770874,2139339328978659500904604516094,214000090081355298722168577,261148049256180663871880965,1584749446704686358186202906377,143569605772624238988365413941470871309,280502668286327467560156945,23761730499256014094098,166828499292906827820227497280958906131,261150115507762287208283924,143567333845580147722294597092966448923,2139339328387931393361793924896,24352170440183073259298,212689055726960237283932125161918971684,2060181287704068120257170521894,261158970233207414619782953,227305210361248067991781164,14929438187508089520926071361912623,2179035627817570763241108291378,2535596211121753634608466640693,162840815077736049401258238481679171382,5296681772118077889845642547184548607482304820045767360313,47610958836593259519397670107604756383420364595067033014091579,6277724370165843471061116714369653680199899152738939453270,1214212565989171554516800363926843030126424,1393942805972002060325963785051956774322016,28041321078955369512804,287757109908769475543449447,20771623968550035493797628031811433,2535598631334360073257549315947,2535603468218824695829374123884,20771663611648611601989458031820654,261146573588835516111667059,193440528647535644902178680,170161468177813165923924059079623655292,288967954964510066754928509,1393954106114065040293544507804626042175361,15165900695090572202071140444275536405828616068,2367204931050850553443844571013,35273904049691459272582,20771544684762912596447036462612363,32910720952708175347596,19229913211965446164157943740514192,2139382852079269301783479730068,1039988658739559828047716912249919278890904,2476109802223452991498623008667,309517774391616823043768222,2079954477524385385892320919457,28272923431335051363271797376364050783783162304665399124012568763425210275,20771663609228546569633141534506917,2535603468218752640433017274278,6277850110828690433699075037393116337434977442547296255915,34536322565486465269677,34536232504485276041135,11419342826653051267887532238575831983011676088,297429992673586770173771707,2347304792507642404501835005889,286533720436622982919667651,2178967919116730649118830903239,1524572014448781887893434898007230931222472,4522067079435599817,34684058707055683256269,2535552680641041085551484878801,2179035627816958242905461047253,2535552680641041085551486451673,309520136169463166354866138,2139382852079341359376980787165,1214212565989171578701220236793348524654559,227316080436573298571631918611824426977,265991427100947724402311138,12982049528298380028404998834241514,19960030464274294592935722260119536,1709681637290838336725945496087432048492530,1916577303738237712725997696316850756927475,2535567196014765604528758210551,4449939106989621240,298632867258570470497599483,20771663582629964478425108410548221,309521021757291681923481598,2535607095586705494849660927999]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7552999871437579444132520776985420143505264337938694339546024630203081981542540717961302644480868313633890692888429800840513747585578660010875796479437932709111484756220039605872932314474237052636827596800475489293784868292198454354168626803181813539936530750536293589665487752796864492049125710186980695523753149586826516953854178284565223148553589193139876066145877226295559308691055695382283924049569516485341110059959225066538183575375185783293016389175072735122495467829031101213842141645645302846090735491427369885110501740953962179078284897616716404194200513051199504205036849519673673435550695926223078865451529911797244619315462495223775774841750325302144753939201027968836018382427225818413421781087741009104834028412373740238969860086608544319778261730398192035061648715887856349435171178618913374798884280965120878450839069534615941615218240211937916257407825421117024940753849996360486877548094967993911869595727720904561909553554357864782221838990351615985297446244870247309665693267303286836446054406718603356727375844716249178007453221977814769928313569190931252397053447671128623468999287979629880007533165702395817465931511653790932007147303400974246607778240002944269826619120343629700664824469819894899041383825980494170498114334988690208982483397489362345434259734790861710483110727855806846316139631110352804195483236502932601014155986575188947110953209444972237435318853907380160255993842502721081731979182767460922769895545305705868225416852115299653888178768141777099416765019701042124757752385572935218741817054103946884559684939785905728550533451227528261238738891247699965235257020531373262360099605141651728941092923849528347255934103170619980281393306923765669719665475141886903732326380769620633658296656598485163303423933330268851089073867648281582719763124365357239412250792281530250901940299558138469207240239382605891729534398679797775679320233685889209921850707463725909123899173536707717511290907805772255695235672621419058984111349572604201708182521389769742912033861162318454697336305228851832347239078901559398955203354663403093741175145229948660040517039276729576183045812639932402226405316395246744302841749384670238022236481677233665234351958875763656372961426270194029413253294276392195064021258128527234193806155628184525028415737043851135231193382253692441734302072618267209478599843035899445052424808994741280312113175903702664171449955653543336348862917544373729932063007513667007965111097328135864055665070874814044091253697451879696095991711861951322811797617591801450296920986617295856068652451200215540995758528648968871753902760468172556363857411608493263496915402336134069964352742880329753626688264444491750317066832623933352417911928532280244113902863340830520554574378222899334412210725062892109127417224326528634961188636499419286020035210599850119384650102654839897733806485209570678481715858109376730048351823773780931122441547547489120595058447843626993223874843123523370075330470410097237086863131226814713762211203992922146740997445634075234506986137567530550206722147381441706397267707976809600959783617131114453251747869944474716170183829494598847324557792700495891084262985289606385907025219867796945515700164747570791066076986330683949199892481717512346027380626498105867969206529002446866105331022626841392591901410902408460949832649725316123124783260204042571835531833017196580484625731257400376026797007067451309693597183250677720445365142932886295820566783577912346672827848339003725603621719301615476120203564832229834349616851767697460280353432660602992503845391790805411607491765608190)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535603467923100116571523137537,2535603467923172352289665990659,35124870803259837333511,2198842661361722366229431205899,20771604179638571621174652308570126,163513948826649093879038051512514002961,309517479477901026290974742,2574929984226685609908187813089510776226003259535265724572562035949608,2535523666421370264075031691308,284125609867331494414270511,309521907543375366842171440,15165454163532204073131578925150573191020298291,309517479982480116350468148,36907020006430123247640152461319635052371823411253,4269801719767416886,30993413601521029019040276230553655,35273453658931121897529,2535588959633141468272687071294,309516888839801699788668993,51427314098051403037788731904317602068146736575751832874893380,4505251481579737651936158142922526490192625733,13738544065495780246155582180547462574132314183,261155133094205713235591242,5296681763714220445944949400398787436240774702462145249357,33945288105411483811919,4505251481579737651936158142922526490192625744,77098716620686708672896311083926851813340634267729,332092513108050,2337443590205144230533671567443,83085188219319142924822189584050438237,233958488471912458624851263858265833591,697485954417884960794193620253702848099326953652011175,281706577618392367849554088,10385831768338971542009828029907115,19148654818123022965204587353260207,2535598631332954807236491755745,16877005108871725987103547402502433,35274372424055123099939,5713804938591313598832018259327031746499965458012135375200,25732689792307539728260007371344887176499116927271890804492416984369709464,115889732241412531879612355485476651993553083960117740602606306527822289506473630790959615]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 91981633038197116548890861488223507163714950223762014529202265427529424725297936792911660601001042066963877927050777479449010447026183526964773710029038962346045099183870263679605343199610472814006537250860725012013381127298881780480812165438962497173967336743098440527204849573172168207116803264526594521637400054638720596087091531434107638349288013559800240309291611625274183851575617245872260489758071279163763477447265849387683837279840869261155177135057574456759452561030173926312806208827197956904944519443374895693671926285682299908778395868722377568045615187471673255716974256076801301949741573408392911517587033961912227927957235270049660191589996212403952284753516561067698432765670072844458986038274763242756189462139452697101740447423801020896984328561045710927337499073056740619338320486268374812339372837960088097006609440020491247337820090532616700793475832232514166233841438628956113546217320552907005202730247068550829626600244752119713305880168561135067017339977407668666438058924552612810437317363348140166318438582968407104777552529751337151822714623891924830483143193727250110524805710182347242339095423391555114962577257953866239519233582320020816958517743569145060587482636520501660724583444993061004333675316714132564387099257827615053424672442804422474887997912176796744686550332304021221724519586703370759151986374767246750749294507847214306416764336347983855520573029791263041930831613508935566237751568023408602529519261921672449613101398519483031703648908636557326060468949929642546461082906269525610386537494135727543053804715278485661460157476373395448884009250035436943340342729502486759573894592877171646401104942765488802436421215559971640924885671418581719369948691436837133859360676454428066792557892544158123196957713301259166378277337009136008821561221372653628255612437781816447638501524350709219033143734365661136486927714886529478723211401514168982327501803753577278797696351308271384829973924317348957547221835036253121401875411246440608430786713326360642219949725784949530000361144757164924442177841623652872398799104875260005353470683162060067437348321568559753842110791497696567977238997161536729611263133170458886630647130076987627856625240059212295177347807178297704536723445427151248077363070931256058324067607496921038812081220643109950907095637368889710702081985306675903146332901379098941632440894325064311337695208961268731761270088356000003712818875410279993117697198039714434967835736933834515485675988040274031364678622489874988360855502052735656411844455690286528172986038842218422253743243288941194998816932539490212536850278389914333866673056557164220828480532497720899172274489624755406230443523245719902829220085617054577885067583907916801248522026478483808667070338708515517695878737594372995934315239765949208222058296535161932544159772994729858951692047304730234449267884483288937153670235286146719103683340828640211254817199141753863688831974689984867794885465966003434226976432125)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3723878399419406515654096601608,383446958546452815885368472208035724459709770812624214557519888950,2297877871589615669211180843575,28558900509164714133691718383452768,199944919295826933116352995510879393807086090459399158891682052700399819408009,6277724386609967177909765338104595199871036449278501864223,28272518972893664643790365797799716905046227616609935947508994513969103678,27747831922914379166236754385322817,28558900489821163078004112812983106,69792412859413776463785304488833702594541625557835,275159607195621907837771331519640650575,28558900489821163078004112812983120,1203363411144443282389293368076417704149846,227302996751809671010337624,8631781203356565153937626084782490309680453157890682307436,309517479045548845933937518,3723878398829110705291095982959,2535530924107241687664913040286,26717821788969439265368781466524573591832921214576497024156646,769309624615321388236043446384004284383967876746724331,1393954103679779698685740509165739033641968,15543100258752604808090884218942153012365967842225953657217630077115321413531750777854,170161549436223944231952694146268939263]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1617579914564059743330952108793829630769062333810811470661531797995401915172340536443867867271165885220319559738544127155290098152023482280597917141847278080185393069261971451246600421632463074579930774007821443848051204449637011007846398005299639276360300987442674049393672958406508089314921147752477323135871679395475015255127425225865670902221851144224223875175914607796449707385483007558652747901457317655498299435122635127529730081399107257488592181925765522517857664581936555942948442482018723622290337102734396030401727082108190696195230697867618443633329662297973220657595276006445534732003487761123712132564423962475039682244769176698442091826249922946012757020795730836711451037019480386580974550625228727463123076082305590589348255671786021769535453193033820519994366886910523610278845443871036985956405811105357118198158797012382048439551950090398756910369544088350703072725233836482393754892282352681267139753314839571859651977092660332237030878932639077491885283375000712410209190738666995438256237694676860688282553909729713476753733178181507581383113162524336460535533688846317177597832999957948565260296191524441752795414088769100826129837741715576536520909466641987733810060107079625331678884672596711294537250064837445882512971622875071943533382972654357071510876935245218225586315873770371714621400592914579828233191070825325886998681022991413866746505090688454839052990200452575431139472184615941184250938600691610365943989388945166903554127104641282787345216576430755081780664068988812850037145941459311254887585983676341209322174705298300648045294592523026020173701059559185436783891998997375045787559697560809359224443341481495554403259898726174854846528361882311010064839042834835981784983757969511897006665204398383526585728510395970055830096126172240928071614727701425203514548120584954764312720149755571795328135290818161436884549181545753409928920832719473008991054508296648394895716931137272307551055291890049590016346037472392421949926136949582069648960260360420833468125298464028864066085556583272889282597902450642786693947827173381702056200165951345299095049038185498391269316664869293190426726320805193585798834105301176060459101168464891152778310138887168013605991541912726262891566810343514276364391463560439481143557165852732012915393982981162015558347860214467374332259898993520458138553198161243601721767103092994682102051043851424258606339949329345199872862536201733386270448300885338892458949891123735870558632906763328425461849414669364090829819343417098409338518789072012345751141668132193165482752372926611800899274760898966545314133822672156527474346628475962386885450581857299565456340453967474012919113825872975342502522738976421642893639816555857591321661925072651351450052361765676441250522677794252327908349786497400483539003020298920132682249439219576095049241705413345099711032884977098778783685182868223744)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1257898213499792208667982185520,1393962748367885433997987246779476648936498,302342308071103311298481456574872359057537516828214323,1862040760769246302469631132725,3783299521305050677263134082102,68696821881968798515293321596637903983519837504586,19148912316904749350100104012776523,148219307322186890113778419954778915916,295012730825764712262681678,20771663611646397596335467165926484,231611788776407318281915769274237528249364045796008320302341029121621605532773,253228318989209752806616308317693297771,229723652836768020453737580,227304325025605711818474605,1916577303657048633845954260660472230331502,139582773647307166123072249124260756808947792233587,215211524946524076824806516,2535528504486444589916928033909,2535528504485831964019036931190,128623563362609897829503705203651732124662151824506,2179001770810855669714056529019,2179001769039679858728206484604,267203747914057069894878334,696981374183962498649080618253984299861127,178940502614072778361292041,227304325025605710206944523,186182250858887068709831951,25714074001569712383379816216357009365635963058389383647970608,218877820197721971490689981295491495801389763813527522594423162228,27609479435664792303960463540093702697970580581050474858217154317107447183,18743006656268116523824427928143255,2521996850997518739581326842377124194340217939535657881611697614503808691539373150658973123595670467270475464461058164145,766017541857777560954137917205981808774828329237317299204987999039258969845795071534037583359]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 18540718159858070875030012688014528463588884046884724839513593120435281451179241615095661347477869279735094688799914814413152473458719276539178470264881480290640214487200253143547127476264132453991272259315562753714424223184919330050447864983247363353112525236419620401976900753124017824552144493388324780778706561003023935059294858024715124458896949079041222206053672451772614749507259320769750577524099226529236065111235381146537839996864578526821421105352658816729782144759851438062003879605273849241537442319914776928090398579437116848136896000238676295686517179196421741331697945996347451506374787242697980651150857984320690490727339094159275074528868147888548990669631112711068927519635398585188840531704119903984921787135616889764242342139955623213830517319308170823892575367344771453368331343518985203061155607143231328298380861132518793739816288248815373620376464640455869460726322661248198409489901289068139350655517834252902832317786050271594813790959501843016782275667292384761463251488209422564480771712749383736632717136032915735629857453526689073888842869597553976642134141865994687965215975616063177454025306030991965159887594758152796739972749004611236635437608736948659476714532468951818823806069784045302128411707357989550089950033324635134208242110445338902909281807723863484320724258682944406852068916500524324865072289621656175801249979313277897108577265309463384245930168631736200681045878734346041496517074947996463855852566776447422769885342932588940697911109640009717689588636784791479523531246155764037838061268188825576203022735829810994553421998385701907998194994992992819079731461234653562470023262566806664733287074202519378649106924403779569898490767266276305975603966144467070145877704581135795970300315168032393875081009714639787372751701466550027176266329043887104986970725190936566548101561847997039681713085137674313180646856486239677740871686925822340395052816253600309983309542075822577795990097179609270898354356724738467825379473934904379678881626904039296682824882314587784916030503324476694448678058014294241452913108410101063324570275345884218676691917300448516338354291913317957088740581399499530691975685149999099014001149392423881479855580899205726778740107194418294812521777289507462578929995930126297791268911199866308387407370273794142858625746366311262176386081552588941112034454425370301795347608014467856566076727823520305762769269529605982849130783672371237224925486087778798439960580410166545810409690717431221233684757633080976070317823101004946168433597546525105117179115917711242965694422840616862270104628663473129881188126695282330669936326568616097225590826102559246770266634468212050154216106420657923607141192105274449205050958868910087352914650643440601795905110053456453230836805934277855636723684305981288575751601221388187001531775985303214274372336135323986995584068500714563495504039939089694129)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [215211524946524076824610329,3763492480381300654490599147035,4305947072536495644,295000774993570393043650111,2149291208982562845188321855042,374181326176717577183309827689416936944768383363696274,15701118573203650442364221067878255382579693206,2535586537500866839592181188247,2416686253778423729694073833113,696978714916476474264982386881187235284634,460982831421074563301263077274102418048173528956127005,4209121874843481996410426246950,5002556376946000352811540720803510617968274504895884707630,85080896402660028639841881043818792753,32945662999663148132328514570388781129456681412533094051334035,3525789856442185996880531572629,3433092355310412625096016455372878276604584499108364535712,1366659066207492733503746379583384257021858,26947248841662433427034153641656397252612286202622993520620385458610554798,114633656239,3496079295499336870282952591281,113022584754,102822037427,696982703330590948569117677810396588459961,2436519902286258062873483036603,2079918205321659540444266940349,156865942588772632610825021242389448642,220754734028339289622057610378021309195959692667498328203293208714509290555348,297427631382437072156182486,49418690852008785520733807333178185123796734921901625920243672,14814584602781196597672357252678162678408505312357147972071821183854845594590237312996,220754513185936165456724476830793439431909767701319230740787266571798875785197,401550522053710816641242038762876118096416476077069084790371436530,1600899835873805000576089560940392574377193259703223485583941654214539971870377983]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 154625284739772086868032338192228574392798453573955052192086718164795393535777771112442993447235787506737815880606475539566158091060890078071885159673595119647813448986335189593795856454825062017188831119030107038531850961978939488643110585702148260263996095433811033782918994411209735769938168893496173260139311144856556933934924626729526694977444521218217932781774192658128172464432405878676369718731217907022974298794804336290530009701420347388023401419924996928297933772063455572812068099084002014731753707488183233746025966516885247080062193264674592974573585846494017371217813199079879819555140189587081819627137896702666622301776987037135087812198417878833964773519175798372540790428439498312636004343436065068716974954520699436408988083134289901708739894070700316398322344669182083213585529915253396680858407645530044285069918623389131554215478856537131680050144615473882613824439241342451772666536062014063673167469230202161708773578399289979766321018947756412588759035913202743368909296872752830632264287135507973287974782120029588314422257559826189292567417608211980833100410614734229325971979442719296827796976144144703670585233230191937827628845096628506471171878989135900474022198221481258003688417583331793773258676753105559699198729004181323928090165522828708460494546718595636591067764839130550792763949181420185877082045067896908243244349391522155501553490926134274249182390495347552663515699567311632448870917976886570785347872488633732923823743106746635326431385642915182485896598863031054307118888501302574067701212155983891072416713638805332220975276632121826750524933800574180050375502721084950257126602637411203653792969243520864443944413127950430309332936548664591083054036082789523775798292230548549808379609801782659987378424491362256512973626743214302979346767526386193467550281875406369941492192682930916765540894633755999982271142137195312188494891136271987903242669566386942627835826006126932560383484201950431546459627880246122200617134335243450946659423028962237006523691159665351446216270409000526780418947644671334704313010729397118468702859044023677658492489191592052306290833158402501447625065650213132646367510613433387358815782471902018813837208891830566044969713589735605764057718259837564119541691385788263010610778022080458474673059764692307326613750988673058093041481972428504030807078642482081866764337588423829618181766077162201553030145505157659750310754452978451753643706457080795163474195872781645888927228216687342349104011759756291669930380064675457019524443736059994447270199302282789215131928591595282991733645189557255627827624973956322045940990446034956837834313638888070172370209057042257622319792351763268994489005800254717703698665746878218596137313047945785557762897377564063402945443620419084586760862520543672513795639416458746907375661353127631247878888250621824696857401789290163302101053)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2079918205322091903617055213741,1214212565989171578701367990889923564488896,36907020006430123166510514048483912849652361840865,85080409446566175342656931329540638946,143571390723706983691033610798794295525,2476107376105762890976389384428,2476175091301586310109243394285,166173459780890634394043350048433981682,303463109778391991545776413,3733781915305984538622388881710,288967364398536516628859219,278081128271184132114958676,363681417674886259089772595106351644032928208780816566290374838729,2060145019929479540642561935818,46773226782778588182942700253644522363145855224267,44397009427773534843354791163444743092837515173829932412062174,5983425351155049998292775386585014818333131985558363851237,20365975771641299059039754670262760,170160980676984584779034500592588048876,16876549540894263308899413710621165,2535598632218290407782499502575,3397062224620361103849827092981,822207279377142393703076369439114132212219,79292173507505839827206616954188084152587726375421,297427631166138928536865278,4268572012277268817376661490175]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 23212666189895502778333238927322231758545330144249151885105280903186378905618208191570121423966002483380227709332775665096330078020735509546242348982495937602113928737793106624675530218420213940248124070536610901934203384378951160275064118102199209936010786296615927222447881043042671345518780352542229801622723405328307987639719656762364774992318225178591768658097460841274495453811047517610656670243117934910305989978602310681468429925328026946329912495477920251037817537683786326527334377221784536586707107357023128370458082763794210119444514356518289950337763504729627092131312550870050899993597396829432092407791222978895970600979226743023638626682424891997948469737317069164546919221463542658059408527768673730908906620669657170328711850716350039544781135038099082321450470144899846783233738341072365126500705344689672594392522850348740504887173469633408178002847970198516970335833313476314362059638120371509242060335817190203349691114985958929756637727945847709776133116185103744132907046387091681137019645109791518000826392036387413419366413077523314004475611449265351901629248345112696334127218815429461322588769263823342365309292714376482345826224425880182960803417772859872503386333359511069827445918399624092558657320725024107000997869051342581756848474468249032426875568998335324862519481910529687576546263376994886256160430216743547353709361930853051786053446203629903904042834603291177820327245935527459176939583801260278673886907114217278870835634656096506948734377760547890589846166158390419217594792909468271734786367576576040151999704301093470466851659805423556511142704176644701297128861637036865287661765077413068054563435898736927054807487432344557311917664997507756063799836746806918211568243000164112914417568599843311626516073241213619371479904745913321257975801805989857535325294824891972152004854903530606370549251114483716929546911728943006545077271319846311822870581368778574761698368577429084689748498021187302336319842603899520064158543385046361465570903568422679213289215016579146254199705646963927682653872932778867366692424241462777323783012324872130406187218109216045635525879288092709242603892351502197547775035618977841759744139086935156515443409810845574041173100184960475194138875490369126490077582573198915599942450018462160162058132430738601579038354930085849516506789443639488021008276122127332595465382283186102354171612085118014441615336999829375986116688701053048306549689925792800288369946791426629308014134638758643011731872270091366403464033563671941745419261650078015119308671641298452178305461184480491451910842439278207865173104276945171266809243961277675059391611598696068220698731956088080529122544432518022574454380178723634974016600908561072612472333353404131013869251248310396231616571166449464101985671446001125355290420572935904444743644130916179398858642125652235581276)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [44394704246149992178017252747476331514005000794510718273178295,4149692291362706362119788448475,20771049441046023515519247469791966,2535562346734827625166914177871,261155131941134673973365586,44394704303023233695790817062087169384585359075650976801737633,696982703249649489134168797501668012837802,93907189864481980011145250216502552550551405448107,263574018381736817709796315,363681417454206901205084599502749672123283686044534194320175549432,13387975089065733129930569744665596,250273620558495683493514238,18986494603093320319665847245753343]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 9993686557631709160411103089415217494518256331494980145150490196322243214242914883434673393304680218831333565197284556977480636803110681592935659699208481173191115035137046352339725259307651917641626995820693298878826596141293064785141497634070062562588143153338171932898602215350792736950470704872212849524825397311524619680563724555077114768128591362659819859247243602037167324102795461920347327974014851235171452220025011916514825477285503554745271644805814894503674206914478093702714811263154721667087237997888470434884427841210277306156436263523212975626301484080368132191030970557508229572227287126005239796080886892512269085768003753388672182946612883943530101134685981796505309306773623968813597190200083735508142819936044756428185694259353723740670779181708343035643781613123020475776784803958802700845435898107654650741875796746634196452096692347671166842692543999729143381124704409120213167569250440297985326369146542150395109685918261900042746782050373084549117457727464148828138591166971511691501295707858951306646206931888611871137193626370289792354867384247048785283776954519732103866496820463375941050253568513408133820506379263768405600849539595499363773703192957241244322335864938831121041670443131803924114991195003345647964687774537362221199884790355002421391940289086903614233337469898050734621448550524209263981515537491089370513142572776382483518526222575178115196487766983303903687567190639564570364723106475384135975329681959675599037707383068660649705014755699297032060667503098561197770642482515217041934391921328074301051254211247509645146210222035398055454482905115933458255011500825518200039197152396692748158523226859818760031362351476636116568292441037369666234480285229548704327202265296849735153384043623798799115275297303748195297423015467670456765086716726854245842837014967917663848561734334972513830946945579924156690098265117846419901941950481185763835391545839074787192425203592791135614939289381534581279813430726879217108094032869914438148813272399275240536834696575159439113051053736437033084111939017540973577833433490193713349754459065432747558123298738962990575877599018375810804313754226604362779263636235383610807244736887213498461156692750467211192430868769280407788961083266345494660069898834338339463745757064954735065693116297031510860146898154532883108141384864340069223520373466574885025394411774344967847585714504994249937458332101997438343763587005319086137972582842893712751726174738918216054941861851618015679497503597408781896701760492585639609589107051658122237284782104519139864502200839803795632821780707729018656186665997676533060176733328309337856160570241686651625550797076151255099780070627372106092747016332144976410542645113539576951759002666539349041588362587643315540895579408841245859714376728511574891068455492509858677229618909)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [20771524928510009045533165497109536,26122913731888301886563,2416724941175538743136236752031,371188170823463888006585272426100992291004311851879643,227297536119247087384546560,395143280257683154815965019562824309797128449475267954,282921259344760264836664751,1247959625923871986751011311040,207357881931445658733041848402062486847795830734820389226675817971,843988009397500809115655217564417222594040,297431911243254758980144633,45939708880033441396682178764630447600250119924210990891691417011300716031]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 49123248721447760601382704630190462634207001442176435060622601124211808374157548799770557018036120548985073881198713668630526506879101961595938540362203967811457694807279147862795572816997357414910881975183248693430289468952898054070250166038734975505157971261714003970644796995988067855476880543736892664618953252704950355516298194949851312711080734199452669886860548378649317568969231100297187730779574002656100267340082865376942842098447044855539157060213302753563068981857598525896717248435440022162758885907452850187297401364242622736328385962419487584386689712072583858227696600178926427223477956045705389623957553843349370920830979059705867677120853129205923723217330775860863170948466132443906190754788931309873250557981428345138745579214014310123461955133807115317370477825221246902136855881921950747599754338155600052138288966795523433602183708685102244046264729365896424609923767302461786005595828249111892952109488272418550721503081482345778431491380807650419985945831229587590933157678780905918289617379080082431340492800316862140588786753040856402243974352560728966199114028233482859063419790011732417862842168350529185363714046573074961921983725691670939022696005280009508964741966198838550226316099010436829897634662383972658549412048866558386960904240870912634328093726679807711086366880908976463315154161307406850369340420404164224887303406481965227666111288994497297903761003576644987253989954110909445148639501792641111154761005674143615496738071467935769698031023091267220628702477784118938108539032305457137268923078361503092825136457105953776204904881224921831586873245207057869613166548934928594375092596464431385468679082940437280118268587895429515769618426737125608290693843621641266107057987005073903230239738288466308415689654288878543598028454246467904789722835532434083863863158304144946943174490064035087870318445559910570586716829144325975690020035345170407749332869997326692882220356407382827667892975002629014545913194815232193692475075948188888005401146563104047672798706450999449445872479045350619624829206976794502708399922377733362496217663337738949133387194636992488925127887753174660480464766645045819730928731426637436578349747609541220129522929789402385141535227136507936610405188842914084836013394731978506866472227629534684935525271192560270041281331392502131783137498242930913538150324375287368940019927355789840610671656661201546650040923031443707285282559934665350753372029807411069012456277366151415473027973546083479213891133163931434914327012548215982315260968025525138138264443444797815153701766656583810088321083020833742774446741046521269028197668412307935603020431232722183771652683755663596838400053320864603901261995578650611804006741940315869010199687225619729255365868032867980237260909745841247577688570807642905787930632495956414917875109718626845998386117765590324976319263092)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [263307447483592481883672924681945866393414487482700523755132276242,1465880602580131108274844880405,2535530924109241540995827781142,128619281042344424000567982643467833382310622547480,15416493375809273989673173392969319,84416120135610191061536125089752272760,696981374021416007640461382470852866133883,302342308071103311298238047848959362028028795164413820,4505251481579737651936158142922526490192629629,2967213711252557821487804445261379579966529052156868808580,5296666797937275597306924467664282430735780644528836956059,3236992791013520971673306063174266887952195264314075631599,10152387912888151177647016050334530977347416728761298472949,13805123936569735990637885331618186974219018019550234171615757502226485247]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3337551611896308716826131048005560965403041407223399488067107647621505218741486695184824946192934273446995831375616557366350776138930071625548173802547477875987670508057821890187577335372324797658487271164772028952772196022217784886956117500415939652656159160422769430795748424587630385017084129866381779541359457354845657698770948108700736784167408128979314170027457727408597605216013247757680590882001941602845156862343492117495927859493842954777339560951073095056111414375935671651703256700805823762091183440668159046112023280889907820413632586935738734016810636126693369465566493728443553844380000328938783331244257204511248029330572583407186473186286869761806538136551594442340254156736967086383092022502697489661813675736437441129781668006419686254493187465914074523565216292149466351193367975998110485056228954852951398851568982557159413562100089564888802373354699203964520999972488397527063017359784530092883063129548439807727999134925717186633539453079213618589181208642932297102316537956635359550980963090925264781663961963938529016953581971326411998235497451579293265789203524316207956817620340313684930509660817155532520771189324021446398372391532336633073527200643489390915453705722048413666036177371354697192067084320397333406845712906626873651832395466811198919435272058173621106490471843829955126040474898118518936835345350979800505396881225649045493508235316668162407854411401610766180190775955355701969723864278176771931900175487229044543024430324026312310696331792689857597387800185833044754548071076688722150244238312981565290209760226950288247468946098168868960433835968784709756598065122476200224837177547140763070758907763054050702062710404707943887649069686159989088299119790069438297570441417840260756585281992580047686237422722754181593939251542286863142622125775584576881816049423513748569812386488323596305482636403296322825691153101278509118263103153214404227958149112663687856806492535842990163909304946432301412208337713551575670395722031513834098860104971167108134868563348631372875257685729296584055133796606725831149936807261948228873863708531591911760000817937927150590404382728568869218174907378452292254976992380974242181926438456217851162943611066797918809882866531929791893794390213433201953050862074324449704573853734229467971876900250284898134665946116717470599264604066923398682809807018306989099471518478954565907980045098069553002646084207722070531137363484969143214359447244132920577834877676013234608462352989506721411772347836797763269050615571009436221592320171983440264220177411663164013083048874345746382320669557650149507501042749521271071996530840582020976231499976951348100656800417238833152889501164107467976325202258957099142330173725508609402389360308030004399732264856250651295710499084117167444318053600547216427402184765430896392880182281513536603071464551277)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [25312216890861330168003549547914180969628015283557746067755028,2188925842863928054217504739351,1862077030608663110708699844633,295009779274655323624329242,261155132914114527249059869,25914941313973499381307211982093827787005431119982285097128055,170158709047117440191325819968521392250,3783299521305122719465619837051,36907020006430122923101788135486883340930698039427,696981373615767788967370575634322064134277,233955243335930953367348563517127807113,33913100087572523981766689873875083,85080733846266708632088552369308717204,1862084287411306759111644631190,25714074001569712383515931821905894874511485435759367513821338,1862084287410189730055487115420,2060145019929407421476946595997,1881862310573683169057360007327,81488440516912331826547758967668107009205654573220,146231631844632595875175642670782009526,282921554708838226303340784,80427056746302973590760540080161870205,204062855054826871101714137126578104371156080695477763365268935119,11419272027979309335485849679804865292444520916,93546676540340724245679851678708480390840759210457,309521907597407550073164250,19392330962053210693746513795273180,3387273556539072474077889090015,1023675710514405512932405553099498145337830,36453720791757076976105,27748544975168081707646068865159659,8251972706159904779941908111781124901233644013,11419272027979552773917489687886957117475049969,15543107656779126551647833076852154931276044272513291254357358446389538656460303290879]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2986687621220792625643632971790744755141794537558979922177169159424504356802880535336803000352090401933484702056695788737251026999442407033287135541381301580024352611236743217219371939289727158123046000425247297181858466666066938744685528296917712095938003779682716140945267592712918004790334295160855181983745514541821446683140580221442147150341006294616070056658292070452416361375336394111633908424288173756661920024965780932543768512216820560369796441334796784973127504418687763659398827693576072590263240584611342566058631711559365243161273839336415721376218251317466755426741625013445151288072852041469199684298623803145920099102797788222297316055254603699332674207307226369566783921031116703501271307049723508967608215755119631461945192028521104986756914685548755786254079908992779425052961055623775923477254592074225896025674211269088715566102893610459583269406438264114318242542773096320927482552078968395926829639307993625799463813459915838720532699852846384596860102451123656057511203664722175538990172775573568129056317122841853027343715429789843497666465510167164074080894245470867337933580068666541258718255637744307025599227111673247577588133394517530008584210470457477441689258643645757064064637809418122807298804550442929036500333258445069753050115927471714511025605867171160667721555826633890606563127528088010113848197323811686701347377807043191233358783811540830998929341738784208101726609442207105545700128050333649665282946019775436019455368747462074278604043021162087682675866850342515487076810697043442003673642285108947623023515804294509861411802514199053838420857328632724687370460188862024268434192691189690205061513748623894067058360325268723203877171643234235645750134070199240902681098223797363868361763215758786949319887653860701249929685479924764018765654207433910708260553329089755883780134592072603435717257953248241276374627485417053815468325515813718531762011130506758799499432486590088681174405064867403796533900838300563288890619070190132088206555871221619434891662903009189281058252514300816010414436504143573544785913835477870914941806098500610498134819395119105423318749579261679868293434309890171920619270799266012119609146595313959486929531962373772802633873787961093235043749388163040801539575539099537359093958197514621189522517485730928637722686095717597213617953862822193220251551093125807076710211749628748796090970686871587896807763111788151662074797704228968953134678695256954396637740181370717274146175616286243251672640765804015476777201708465629586814925047771041503575321987835264467866389775240566553673748653855053676026421550408742568168158700348938204750977743639293272124028282240522632183362498073271620964661521836610288977929825783437627938648045330216036734122855923472706281973856954356616359594549503167672350589256748399420061423846674023276004504507887330590705190981634019362040509604296078403997321908608374846493919951402629212536531907881677677)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20770772142470139824442782507389677,170156112898653109205799771462936974074,2367161405736433252528250475260,766334008129285576809480287614196562318130034286056198,166215245802060795887275945712723247280435820115615691154622305130,30506011840789780536712614140760940,20771505126306263556753721259873154,1712155739705448490214330707255325453828814878704424929573854473933752,309521317247553995839919036,1393963412008169172878099115097922611336128,3060294170850303987673142154177,25312241455693160506132925393428312009906190335418130514891742,658863765047480833564429114803056401863648,83086567423172195223430199457789432801,1771367503903759778758946056048088019180427975288347369453704894828001513603388414,34388874742293253051391]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 28915419917696895810471745809808978998144505170803585624309274165738427695618560450880918203475425504823456255252462833926905101390861899736031833665533405746640618944376725564901561827557966180956466642054627254720738813510569415389120573999615609822153443074493849367754585997248219462758463920451197703339978950319484581999316106226192343389038488743920033987061277731655282014975205509105786768230093543547612742594358671315532615897856618387028825655838780335821866686814523276281965891739138541767343834112285920619519190351325296980107034128527959757198856473817341256158243211976816617733820671521357805540384257247440568859747906225916747663601430329815648477264829588966981818179420647823926406877896780097587792538668527835237477392552578398385466639616970675856727357183721627679346260114168961625397976192016786139261955241167503822520925435541721884483900295818499637952413694824205602500732036192385831421123913577306919390498190709727718987594030881981988460959880174555022218329170698626026510544050400228423647885048305719857461684862042972238572179437386474117873850049780036553788854719327523498373815290206942926974871025512902640225355156390581570948447091156181218600559839472594953977702291564210202691817527119071207158110542920947708462040188620642002627281238945988561977627714249518358497999918736076497762825217409983359684789770897428862818954953540696246638864879005828277767592514945330584973346100077343382966296979676994912547494076508352702428202925195276961642140813272412699545771819797365160048470862244968962186621036832240561767138751155437341782990527310142181974368938539941862796542501325569805042037595274634775840102176740586816978646454344792828075495561228862071489563100972673726487336661138398379622394568199316777258009906266819149195852848978216539660492416162882387977916947679663495727802745032574289565272701912551659683240653001935917666333752497700358460849040590241979693647676042791774850369779696351088115720815456503571262800422150238863475241361131008129014568828041649128623470440830138590482558879502033021994946014054191237466105870728632184644575774847159930268981201648398374321886371564087131691192105427568462339845003086594645331771986841031637894215270028183274431307962583866494690457531814779589664093122999701069861953919023694896456733761905772547651317799406054329578075114920902762448192961723274297876729645236530916964336617754235337085892036441082706154164391420764595150431315730408984634937100422002550157940132902202873108217176264125843035938424769784343582057598195487775211864981665136013021975352838072016167106860924667729313652469613498042229308051540413955163924571318210787727510449529522393606718365891410575085727904510133423987374979197342059376545176081589324282157574292151917631047545631647254535243108544)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309521907597321788165477384,3168001092075796836018831978014572937866010588514678235394401775735875,1677034467512700373543152785162905922917526,27586226269962689858565979925828808,236611995357477056886263443175060722988,1938403226779879984111465297202994679829806,67600115796479182461827101977022157983367157962040,20289946997321874497958489466641753296833356913860310041417045,227305210901653616742782299,309521317193286483294442908,28558900489821163023976310447592861,205712176212602835515044627137772527309344541482720707136289560015,3451274714273353081573321035036609524844088696497098414497491801724370,20762947010279398962081350140845286686056729648499239665797968485948118513,3451284598550832662902215494613825795024738467429943192917563067192818,1897358344577576694751493444606915779761272485504314090218796037101353751370323455]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 333074416949657269497244274317853634569363448099763208849548594440776737306096121126707741108672285179810476887961824037863847343040437452419040938673171856093676303406343550567206131159016007338067038820701862003269069262319970254060687783578575296010038498906682376956354251709149443824659687372619821095504889128886465493756966626392079957532672584167633105342874040364152735383774490823293031998276878571388642787872139459651085590147875583799560927857448076538797614549145980007264012923726542146262727379203051899015655180785007877473067245992950984180235386639525726752940321430658447542889122245442182717091005596163536928610243926025064728948694215193674985940600305423831499514189646455603571784980410120816820556494905755331966795990865000525450346404543779492776409341663828797111554228327958824097069354281741060435196899151591851800603000244602629709929130660248524321880974209863256334498780519945099022410071123220254978356591202143005140153995426464684060831319851622240676718915923587188561541881943906506266814659057777431710840029570854679593784573720814159404512421304814389870100261330048712893162638501982285785491500130984168184058096617878121496463449759389733816817484671030809433435274411047407929712993625961186926774229492978330399155233323602060935075678166090432661741830493256302073363251870873828208941764725442961064187347330001888993291714147068637025727400794186650174068228952221863999593450483023146136483143704105545782377601706469896682913526157874199794911045312916903723711146763582004388381325448518559751885519081108944743518909113478566729527857270638407024781157517085784346922534590832764675053860069119933526289664391828983247865602732644590978314672267356606299307301115587791999094064700655574376723431403210356009699585905965924801894179377304769835284140119640389443857420309581698692867914252810359657805773757048884322041043033130159044567811431620933311683490029437467947833559499236602657713952915892885857837779952489150048269364318798943830523478775963016506580281857354511997581564437321136178200187875448178351041352068291799988898030923441718746476358345786910094777117063198590212908822801018928734617340010538133987132379579666330664491037220503527389390563882928679317924116587285538259335441455752460151705785108039047992080491101223661759896051925008222924760616280260958997533275338337078482595535986160818375465457138984674156114253463296574981034394353724769243039762857332706619028990995279386073194791530804583313359866926051945769852518687131415217075953734538194081163491270305026071932125746609129754867503625950009757994764578635652961606122682887850878376092141954143171239946914972825432441830575836738049132772402823917836799525701140613306865043221191513743146445338103605334041105583064502081616033251468891867054245608077111215678873005628548287714505331589496)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [24106547452080245673479318103714186502558278523224217713432155,85080896432399607344208680686349735572,170161467454786049934808116672653579946,20771663597138697861373962836727487,34536322565486463112901,20289848896647498546272001403173501698531999947142732075030293,20771663597139435731136911218792214,170159196122080137613480484889288038169,411048357058066169668949787,3763492480676610742041685415708,1862147413749195516107245573081217633113893,11195671072365865904995880461569725013209110371,178940502614059584221763429,263306241789633773606959647744110593501017503707515562297221765063,1001897636678240402877118813450902065174473,83086729880525476089422233723002804170,20771663611641675229852597520717771,28640000447902252550020085153945551,3195112441032377090959294149130210656138904668251547888471330548930541,5983425350789674616189949764685985305935203451264610129917,220754844469750934759311328710480999030990996796636552209128319634389252757503]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 59495662760539525706308888520575578729903738478395841389617931786348896902419985218767604698185327465120325466251879748845084944506698157453701339195840931804599731565672990604494831279514939967591241325696651924565732684153718177278489010570465948852407867958705114441697863811775784603252321979776054790543427477273634228481049471606496688736590536766706582892076442897942829705902585901623376686220622503733574666013123784717912634511878572054844278688196997888509225379191549983253154422711861494116721395479004214947294498502882269179303671029571873186636717347698491986970722716965333459220113647633531910893691328566933346681246621302908910403745098015145270603113994476518388462336031287704281410459491751061669925948552882830338450059898540836825296807947539562991735872765494222242511927479803240769235279240211866949221546706717084708680407713349713154683444561488945104253633606967638814341285432085592870183857871620518354387838524208051355814411795667651889323038283904498373100647596820830229063702476198039299334485478632241050603437202932694516753990434217682272539084700766583597354285510639660669496635349105059396928499096470393821205370192496954650403905313318520179106539390560416756475953457640405508791131531280206617419121099111395186947245032264237087921334917145442477677616272852011217998141905205171626981551133254548973535537680519840638427052783829596017052178065142125269544918282825134833082443906369039854287868674402599710212569855919183313233686371545084622469035096582011525291775087099529513894122575679435690375713307617020174868381480560634234011044544239360940570187805283023755517029297556997855369549693059870154519392715333560685561800509429482668080347156717821115766059668412823367332525975881883126496305701223442503628307044442777909476875036049899377889204062268111616754244730207912877669204580983644058612754136459467314040803246078157268711331505493936156961448619269330625463668061989116022145617904772891661355948775131220956565991348229605130341387230916104549880371808165620298876951773669875490463033521471441873379861552089793700072589971069326043993450038481890836840693462426261254565234341611161688298617550132194695198571450535330411460362918710965204330383858002808009025563641725765837288533561338962480108315210131090347254482786486715854648460185767525217360587937081942831800193698985920404124178332076131943325085341379322384391177784911747814920368611334156168773757684520999352760209734269385056214472685377061891000025643861452980424344067891512449481114433627816446880672278798925045712017784912592076937742056923095819685226835226446962445924443934478779179990648270248712001691269882215233070402365449191864289650558294706602052363826226976933733721864239332355218828471779055839802596352311562151711554481182430196217160905799363745233046274411993495563288837550565944449)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535598632220308038011507202212,696978715322273232442685178436080498792614,3387157494051966757516339894439,4215745322583251112,1181544793663738137769156596524914416605359,144231542195280534396027303168565631153,265987294922151439010519219,28964152526570973050110250131806388,2476148492572930182280358287541,2179035620733156281831045224631,2178972751277585727135343859896,1393962748367875472442148667154574142265533,122355966513232317889618808638255663951001980705447733306803756481853161563999246111103192,309521317301526822622419161,79291638120817755065834043360287882895715547535586,20771544757308350255089959535925477,5174360963117194666684139170815886702287149287,10142403245063541571758180453603565,3451278010908712530061440695963528011542728716210865292576697765976308,28558900489821162807697973338233077,19482031696802539788534,2416724948111604731999782230264,1366659066207492733503746379576787187259641,44195406266051466134244799417209472120836055045591344924449019,5709671412660775642841675329738924394325793020,2535586541190810320817108834557,208698694095025348174894472289541937406,302342308071103311298238047850168287847643422996879616,1257898213499503969488221264137,2535569614457565370476894116106,658570182937877378986816580942228696264553105737734415,24307414719587799613861189808326290412582640281844872888473913,1584742191379025358923307440506,25111374155256147487276250751237814876276020969982581015173529,2060145019929353439854069307804,193445989334196404470045087,1393934830117289168279579051821067371829673,205710569446225018057555785843483733771586435845923135258039540223]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 66437659255095256730079869037319854151127909059967597554215186641710940998944027555210730581545294284656102972860603983679444737668078349111427596740252648393457596751498865568109252237594437043792637584212251700576450035484549656924448152494301218650476453375906252339690423473866146816032308123306003157856006144225628278750758508032641129894801674179322995921884133328893455191351296491514448576088309295768517060448678438548797628315379022013778566521946552115461535773421894523813728447118460221504598364036919113128073689544584637646564070182180871904274338564309509739081177585295116341988133383272688265498260631336299951330660466298119714941192360958859155412527188351591764783110157613411335812456738695319531410103712827976121876071266600629001265066445318878208141077981977334585104074891426314194375254747054825287900256831289740677580732351789910243709409476435982728304812056975128608476762817068937987480998697772622481907843068448051167056656151472959321475140707822049805381065763534553835196965519526946396296378045291136756391240354910287357962212691975418170413421028731162409479554648769612381811889107168499436600877686075908748288561791315364762166456111391281693294007044964979693480838097746464268139630683292219680472236050691224276451227675119124706471442479534010541843518474358845532917230273661844198412718015574456615546520049378064195516603187357290912962625378163041219869252956221222928805643892907140757109489638720184682486399031776297493253218195272883009807489393579353295776989599107684181285858406267550192022978857397719759358884940999630714250832845638313299325958772178860722191501881137532485563983077588024708403794432387598839273528669820645601462351533537296876440543097875535010937932019814597572086414567496608302612409741231531290790067378239030756257482805336486655141734284246887993075105413689927809773211060163834905529226335627312790052776162871989326789471865065847203809850686247062723421826799948379085079702975353631708404063491087386302208738534725273025734636777216136299765744949180601379990160986065170350721204961999119696124284211967424020772355263744506029110350340478641751551615437792957692014959503853929015558349295681954820854977754874619311250457351030794152458653796434077573102613869367672704841732837582896239904758276468039615995393961849243262649471473722919793875173325652118016092336569679520056058804939980271061310698933698589320157939276767004031580849501199185429392469441257647111908042378951805175898355132498813778759898902784010148087678858651875363306136866447927179030872570134377126912351581099811611663179707338467079833469084913290597114794571855564875310249176065183926428725597861805492583434925397105114907985333834997181760217320343075798440894116392367677039282115212369276381289358180543727074618307081354278200698542070387501474706766294307823999473655496172098064018046318046910613252296980902383770827027756)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [24307414707614081896212473336968066367060566391371839499164182,3783443383182509027734415432346,3451278010907339414056824859546438932606402039182342902323221258427039,3367337155829680722554127014621,2535528504486714880661361875678,34388009956585592347485,1034580697397532608596266224913880321645410,3783299521305050683860203854691,374181326176739357913573277874568913027993882786913125,37782931523471180520295,1822441188097977417226865105768,18824235340775347997534425465772911,265995558306801545015483250,295005647204031174551427955,295005056259517751550958452,309521021180690184077532022,2139382853850444818098602662780,3763491271455481050865130691453,345591312190401812982985124735814227563827599890282707247960093185879969487765,309519841453951931620285370,18596551996449538071487,2535528505667036179848013306820,2925457010531806227245382135219145424167903357409279720376851053009872,2535603466890064579184571407316,2925457011536632930421649324425410797096544289216375772347655824989180,50222797308444966536121174776110688502753605106617906004909055]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 85613928718860797870906059380757246679494946116324044935872049314797565226791105186495399421787994965858040140728046956731125045011369996365275168932112077074719309690217167863619297242736602512826361693153346527515931567127154672553970361443048066719377665575845184563759322261502204992790326126630261380100284301692911865176867472745159410107451508843328287628202699245917505350774873108575637097007052097158079619061299420037302392372018168165345079794428067401262254474632271349875411598838311645153462389302979231677134344584812929858186141008432457950926987195419655355129420767568059070894756116449160670963730235656045886940500970013103425142629101781966424257591370338004010255585460255799901831923404930586432853629428034780737283445275319990782283794969878279016281591958392127617276997013099230195142782295781929386623423340830481050542512891430918854050537108826635358174417185670524319161516235123123073770037400310282056344961502270115904865602489740885477385950008646369493706551810507932826935109915519088575167315308118851584318915827787636258271574062189350738735004445853019761547085776071980633777034374741827591975074155266120595561282245149221188116809009276824886644320567438644127203714189788728370634135774270869477236833051326989708013461286480293056723192951497060552874995174872078420008610933628535727705831785257288460521157382362330558747909725955387528621109459706389613800224377629593352810478826477659205687753964124885409043775611646530130721981796415445585970989189932960905059676890412474063935214252389656000980293367421626987047080769916653790011949472690191602176326607132189392894183187359476480600943852406909670230477582926222117952937907646361278064730679679274757131914302714399988209025158867102167789631415169486981460030001474016901113218830528968273510735868846610900819492058778746219304097160784218392141056695036147375815181642885606508633364190767066331298240285225470281135951689743628181298914420034649862030779612446490248751585500785115062553367038058483197054769372169486401267796321927922886621733047816278257403371165032270714549986203199288545540867824691567677668213854184049280450031638182716454879764326058152920725257643966026121100015536418388457664544435504112367903082171264006989325363766888724596668041253118597950597420422454519931855790217349811269625986391201667318162870007147902113115048132873032840383501180786403108156966173806338942391972451152838306810474996959876042388956513994529046688001243462971851752735651859487198036413336639503187540428924675321142866900323760424382390375450700003472791637054433578378163096969756270981391223620587276401356208777603278154942589554990591585370538013565928898326243779291210797663478506313780042987343553929136162714003075642021162078991133427568559798688822951690965272497125970606886654028403625813851195382220063820963956005216129668517383079226262933497749448170804)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [5174322840856977451371709639765039052998990855,3451274701417284742193731492856518005651051932084360168802445393779785,85080896363045947382709650666342571083,24795396738501280455756,1862084285050087471287615642701,34536232504480978459800,2535567194687464722361937255578,85080409535697858171204295729114799260,32468539656637070859423,15254035992299359008612283017780436,19481311094466365250773,43591161664234535656008814813080055166866748716788909615996163,287123064924724095604334960205500669232,42185199317173407102497237706274614197742678217514584654847175052310994252,236621812202202102685812492783981354320,43591161664234536057444009116894721899661506133732326470442335,43591284323744201619738773390009462341686054115401061194390994,51428000937442103205276470273957139447395596083256917813419491,70000367739901993218787406085512885677077906459527472651997515857153533008787446009405307233535286773,2991793510687431372008340842477501828345124932162515787263]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 13226812326150227570911314197347861930926418434841146356536501624908379241354389617722994652600629400205145880663386033979585255044630016366707008046217358942781729824900530499108946003570830902498421737243752813659007691830118308970958228058085297595651050757514148850012891392588066824972665599463965830906109156086053505025079736720672530495051763264506100619954936638806476482021111172540958920328604697544866862644213493029665942855538096238272656966369619089729328574180711679934781441963064791751383467651660120507851871608839049417533424507139391328833736839427080305316712924156930795259224167350677266058650460835443448830646434511559237592340625793946774588179132117868147971483707865279917869566535582457732496600913319450879265887060476783154888802918860355095456625885888252572000158567592073763426682020459487358657074311577390581223784837889120705739090844150601001971066818050234579459021854803673853085138193246036914342768810035110479679955267984554678848985625890647166370167693266890227382199451695440091001125537229176454834112151138291355506511056134174211219779993079634557586429862237546730908839108516162349363371830401086290484609563592720856651097035571454583670585137687667305499460859186747506601515428062348430525916679616902224364439908854642012681987437263805670243800645854978054776891658243021043033111617282333332839669663838916692758362061800863196754566634916087681192951981512419203365871123855206332868501286906291355032932567417440228414357412498783509614550291848766062165782323168833670074516121474717210405311990553421871760193234940450425880252933467802934435854797278267339065348529079386568488397838246685166194040206203053084371967432711346767766665330217112199449479487936667282052903332613653217253512804445526964617129369360443082743398777332015954510950383802088857850351197755149590268779807033754496262473057224820221112686591230362159140008049457676664451209065560741112461538839457361384337934969229254071639583903835647789632573609725674943696310585350430603953676944830706876767449339548405325435078985876907328587980040824122676613334518994014650089789515820151632214083449341105418081333607156968275859527703901051084702700156484723117997189436960771459935176816552723150249687820120218254382562082132661017945006498805324869136404056600624212450707962593328005694997686091211099629967818748030413364098453491816946528797842635127022409207648567126799509465390534702704768414994913102246422633473800141900758002436072364036550670472644469827617498576162372267656970684118521258419542565031888161380695172402178067987318534924418766265565246411702678968664272239038934494969050213638147361378891337516149668813693259394336490085489853962178867794057743940710042349851903189986315530125937645366839685640579486670247788055658423526757903321788265313798924563777767967717528704816)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1198462580962195445604309556779,658865095573719212306296994030896693796418,20771534832029731627527569276624452,170161468306633891232992272972762734149,2139382853850444941243904974522,2030448966096610019133438320316,20771534851374907582130056791613197,170160413363811540364402269794306055950,251482546378110280455741199,84415795379343029543531409423194513176,2535528504486444453575875583769,17525824338742845138919611322621730,646566867358805601690129618245009034535291391272673104,20284588605422479766244762825154386,309521022099644417903714146,20771604159091850724716283287854947,170160981271278016495393566037111693160,302264220284781501362626422,34536322565478410051447,5709682289068445465106020164943930208417537976,36907020028210853429960699200459996075151785058295,454574999820965605759803384,309521022117447692461957114,85080896155065975563353879781588361212,28041825482103433355263]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 37395288937260030896897322576525976821148584235605304698356845960811668773673170244226316828543492501103716671197023830589617643960280031383804439307429288230749409679001211333463664738955453026329043946992901381014651839599706196877845377620270116566897497849429494322945942923104993560668631788303353808589719919072393049573786562272214070117545583159449430444061615119289933932266481934493706889626954755902186087278651292435843834561132494144517910365751690737150859944017223210890788949200365332865230495314612505274058778978577791765268692612613751359782282895735741120322285381774804616130055842784097161971920961019215681452957144306370616539303802364809785945652179708925071375312057866635933343067579952178964574466343972306426995338235898378691061919669586129482211264978359739777694185081040023188006676837926570356260219093019236381036141480779649673358235154514721071090954456134448851736546017984402404092468040983092997655747605014813847250071174105198907863950818408588152310361980633451957620389114756297129057563576831018412648109422316796416209829107180120802818238882532223886520452713157340316589149682705743578386412444967392132974027030860347078296661988927475859747962785827801003123228431323469761770943874291154945183670582294010513399058310943957351248204630857884427317390435818569717329981805697138940741717835042988068620791857783665946303662964430604694509125792770671024345781130571637548662716306534339090469317494551585844175955291086870550871173517316706547467929158593727923310221814547165541739913636626557821906951196953785498316810814655428509960114332679831646767602385587464812157560479510136399047670451255635085442119809812405925926568835571383595187423243816717846697337833613232999018971407896885141731393272345197634219771704194854984794263880121826773276158345986427290816702574343239181236469266164028214933862847961648046172542907665377881486564705265083830278635564855597366715174262074141574312480582775981078388176884253457912559545296341543455859248839405290833006135216452231678154424926293046991828516183061107282773428109816758769831178797618891120604482858935543699140398544473817411659221305654613517751295061714289803550127258427376511546425830209962661912553455776119304324819561846767980975719317397105990061426395686115936832932594347368584178858911710533924342452269089025520602384106572055935373620191900008332507502274314601696347113043900821255719195024095744311752343379569184997671952112670063689848049965405428765473491143147262097144021833975208993409794908271145683477840044512625627902218620399170356500850817003398800060587309193095637452841551770361936767831394365776141342161392871113046850129661555635699517742619738087683392525377155230671501609733035441421426337980451317301908763815560783561058715903226143162370805121659692047705663443415464418298197721756)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [25513206746035510294620934554638385912254286340416511096250401,236630168396481928782963299904695984169,11419342834629717435670828586998769538481217582,36907020006430122923101789344412702955558530506799,41291926506063636116368732973129576934058849067056,529850250475331683172914736891503406335233273637756977,529852442727787679527292042418752480759762757536571442,69060457615353450342818195345258257134630201843763,36907020028210853429990412179549632336187066277940,36907020028210853429960699198541462629493370380341,529829424076999717806330334382637199302203176599019574,529825404545931195090592897819520270955826415126732859,4305953665045815357,3163444977673371348454059708051128137397565815319618510910,2972677039846907967,3163444984981281095524130360131516162004252440288670900288,31879288692395890237506,37783165745836175876163,27156814112127991046213,31878297830102413664328,34241048387993196060745,37966976589042684930087476318061133168540236344642943108898890,37783183533699854131276,261158970233192013135503437,454574852319145377717313614,421293362816406950878296121342768580142449995475942197286608166994,302267466641313578116735059,297431761831604795537121364,411049685295701477432811605,265991426614281858456248406,261150114426746624975331415,227304325025471571130572888,51426333300905248690360971150200082963341508325254209575968858,50220050816018062939058480842616643695259534097406187864186972,413471373767621662277951581,309521315283707463119888478,36907020006430122923101789344412702955558530506847,3248549315490802066600730976352,3367459261470054914375728947297,4278467070700948196155867684962,3367459261469784698387616653412,27748544975167638985794910595899493,20771386279225018552927245278470248,236621487644023482079281198804541825129,579253160820146968827933044247237923357449622404350205160338350186,85080409565396324542186070927821398123,691530872677321210459296418401600739631212,80427462394501091991190860925938229357,126291588978356365786490441421923311727,696982701302300468184085237422217180799088,166828499292906827820281540474875928689,696981373615817339213923635121848692039794,9679046146374939158731400520604048405415125107,1511898227712927081130034078328223102627095433660670451232038926694460034860572788,36963498580726738720750406121546959087204655670082009735749772,3089813354156453662383870140911733308639398531562656620686,295005646213179884780282004,34536322565486464950422,1214211236355279976222443309724670699888797,4090253029095270880087980499103,111947931808,32765308862096431931554,3776512036592851721203939714546596663226425618329930064036,303472260372298475667939494,50222208569739602110571049395230871330590069282090222376050856,222464193483615634893594794,286547592640418585009414316,2979411472317904168335778245899040074772391924204040219495770341630126,2535582907033158461037272195248,17606389428134829904078548920492210,680641836936118580722173575125834830700723,362052183487934664920113078683120591240506383542193332256343089333,10385792185696870026214208710009015,19229903342308632714966078421950648,549954797872882535423000510619183611535545,93545249053028080751416586306079157500159229190331,2535598632218290407786259177660,10304424831359697510227923646308541,295005056259649692946292927,28558900509164714133658722028544192,2535528504485291532071268737219,204065064717249345662547047667580598868928637088710751741197017287,2535528504485832034396907987144,20771604154251276929176833787715788,223678138060719571755393229,35130401237668093882648038059565262,162183340676215143111669282402397380826,421274478891152534657602946084281875416655959001372134341742289118,33945450215193973842146,6056952209849073042611799618039774196293125253358059905252,4129922732009881355041239884005,696982702843496172789981111226475985133801,525619979149547,20771663611648759716404789316116716,34536322565475725697262,100367099473929917360499226163857219823,28640030157249989430477396732698867,302259497341694917129953524,295010369642523277441130742,309521022099574049157308664,143572526677257799496838896751829082366,20771623995146403237001118296858880,412262447948007033103245569,3289325788390779390254415660384625806639015022215555045964089647554819,559522975822507974100159328433941140901595751688101692879669977356,1017766366024558415000062848292606423134966480504512784,15255103678543313638742456420062008920461074705,1916614522122050365728239021614737618952466,3451274714273402190276491674257504324282637246649178645749626995073299,93547256457698592356981539955834224057236826644759,10142403245063246333712832389964056,2198811229291168968606778941721,2297877869817215028660267409690,295012731402225464567685406,2198845085706867772596064837922,5345955096275116910142360772721727248643017370496037576996,2198847497065253061516075753765,1267796895159029499184875364649,1822429098544362923278727668010,85080734133484514815473901388221538605,1214254436833060366877486708486755272646959,4463129911874487832894739084621588969969063030464640475445,696982703574168036743981461126198185713974,230931693194456982004687159,261155133310233358740513080,1677069027765109367660732376777032851972409,43390417065222692013110874960003064891241569967924566760743227,114741616453826454426903715431179524102084602814781,2535598631334360073257547161920,85080733846266708632088552369308885337,25110883744710449034428309771001248531961752753300976356155830,948683696190316937620494595511403392825959414437219286588604869436311096192000492,121354641300827131762266255639550714460970265174624102232485954162952409766306362203693567]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 602119609919253798704786342959411750642157110096273514877296687566956573456097990974631509902831534560015908468001729540404545463134254549890168306727475281394178040265889460312697727281246426001835071432857270861660186981031574345991112187973141820298130202957655507134156576381821941274991030827152628297008774400701042777750279752537942610544248996808899477421373112002780385285741485739387699470311222831564452565331733936246712782302416041987011778325714017239435031057619594923972535861235635985019164341164998554791614112614143216749323682167215726600726879814903147034466060008918480741885112212253363637596462581087765734762973359743954780273770372348632784796068763371473273231860373238974456333970505342967444148853414789108568404312642417510181725425067551706440886343581216242271519540121671648929424979735521954163017095159045561979524728937519203449989066350223397182813754846887490206984252665759792198586992718666375539080056195405799772870942429426874405249742493108894611484892305491035423472118963321923856243934339917072276659246946270892003164700527846041786552715242612798443872273450667542172943134376044275519992356339956116414226422271584438563873470532872837937070857396141694266062267701505956868926313828940623335373036882940869264628660471653396837990206104489213522635254909077591337848623779763240411351963532048341022281168379672011321611854392647984317056403592403085445261749576809810145384245382260214436816938960590193915627430400941289253948989439251189536846916373726228189250941262745650052465500016331318307185711869268850175676373581521115491815718988323820071042343186026627229154864987590641962861340547021583572304228712412329896426585687792094915443511867136245119703786886254353754813845672541518635448122947280301279119326236668605976052973462701343515597187288370471197746176672181508135633334696952158843921707151255044158692510516533745824356165491886734711550049194894081147066163372278909285360746212630384507811465848859473220398806939271385099441743450818537507372580025903708388820477939138474195087472017451668163909472559806030370181455923826298266031066099707502153123740401654043122175823404638910607874433871314048731236787224193992099000131510382498455949101547399198989686840076138833303191035659298550729194304335297286748538967566205301268626032143606629436021099053345684878691481819809374088213689743342003277124199744376821187750298488016799228028706802319354049559678881368362582958919731303704320902499284257177867337726091052794575077020771583894920899730528595288357587043976530363826739754823128460990187790254253025439026587153418403189614003762940364688283436328938758960956639397831361622798905288443075640274982830616048539413895510843283838168456982987716209086869293745461483793308963402804737931643123096776143537448995842252498749913712747256319970468197316118971479157713749593965783254681107448843570463879910323790667786553428955432677903290434444637602365590147207883447347097605119960073678789656997492376008307877080672020107243484237338978584780416612567003744944429529881178143991544434581805192128398795339249359116985166728118233295270958368715035604554055057113435529210398848399705397252210844919367397068950164684654880771536588217608620685937369342999197186107727541997224906944170727381177721692994358138754163364692448796577464068503699795227834139823314)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2416724943979443842336330506787,696954784917943419850766515666373256733222,2476803163725979085152078170582867552330975444838304572156,2535552680640932999160428192533,41291926506063636116398445952219213195094130287411,13915605832572136051106827075350680238531709012286082639538060839134815061,1393960087801413921185279660305341567787877,249912469606897050685832703600873988980,153686358946561259130876489245951670243739387940345773135507663267990583211426283187200894,25110883729734806909078645584648076416049711424767589104378803,2535567187750840335532506899387,1712160676219120453825149485548474299100993113827077860742570388644863]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 38638603774879551656607567005452934145300791336094090239278905563344016335955898341324512362162109225572213225040325147092506796962645711423351202239451462579109354498840785905033754350868140139875787695970707166642744340003425479711938065964342267836564666211057888591089925771051756775624959365980375008762699654004734479959074622342487977489747743223554319426402242308932277034352834781364282078495334868034149121735728275446751619560680934181021360807096274927090584026800007014624376595014654485406855531727682451918372632226835640641277854742945335575306563203791386470480661646831184724984606812558468030491901715934374788778195240775330593356374747212265495684369262700933832577169249955680465484312582553688140055127775209681665189665282586579226631350975813152964102161075661002097594002204470760043333084312146895096285400969116354775651754113204867514247263688746042845441522676135204196834925697926993050549352406416802824877785154741445878993382182015777762496291239657470382754336598283526967999650590180183400560470763533831768508225418495336204409542697415287124740564056357412739668969025970766000062256215485292569164978270054595814446099118557851939018819269345806300070182067220075811387807815527289006770382538294572052940725758759353930147551467391357300755994853893089171254566267267163527398647260668968344035570572278675926604497372076896268986974303797918847416494961228045793645759838353053270618651875900863283448639836983798600630991986130896645150949361496502878497237269636760323914524346681203509560413268279645949790126740665516761804232673148468008254191045376007216794839626680424670654964832319078856653311348694882918677219366879879713257834050094225968909509046202839197336352145357575135641890584893528068187208380292065430657634392137515299730013406322400564198752810811128946948490679454025683011712987269114187381367001029558530545429702658815748569293028584841068139250047649110447162126625881338260370692017808729712148980145385069554397314988731824365268378068937220078209885063061348385241852314714317231120395176620023613598451243100964250453434298035384639008561027188182361842707662102125697488744413542100313270010792659621119362361499371312622000625195865000187531273540570193127508864649529171734296627145281092017773110058561426155040467794018373888506697978772409389937995687827873872451833045534351288731450967110628900155452085521774984172663681737045252560378853090220711916064741740835401812406335326409500676008604321454467060479235938474771375260454138930183155695670616077274832602233896933539883226928090721967018232733116142253901451293146297615554276232160699766683674369769563122844697516744198598241433361101910757645647359615103797113340513959883783361853292902746704828248028308465207469270565984984617784227378673469894907301944388350482387762046532694383510539601604)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2178967915869959563756218246151,5040518369665793692715454110888896775879976172,302342307892675566986049729561246925293170828528477613,44195406266051465063765466433289369260631832789463964829771185,12716449748340705475293988459319641457147058147484519767654378748007612006021154082982646862210559]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 68633017373490040685023047337164064243930153595876747083815871575742054707020487981398167834173567549436813322604086039558979884746560645079786868092753951722952131456757332840025938992706256873541055323284178875262390898097231598204820738118883154305845562717582460088739436615558736031908898809059802639122305654295759192554378913878432848499400207094656958900702942314856530163200713147250439595156895717675313697798212653498287379145097034991335617990246684279919688211365951429117323663806971550062275746580539112585795714265229167559002571362338172080826661316920489700303221531558471692225527083247296065793795206730280009970508794321647507480696098467599101628334517669226841464742023827092136867374692904131896850412542867325960142434729742456013922988748964426019795077251484534894613388598484893903839384014750083010921008519000386672863282935077450093583926306223339662714716433422407546047860411393240471528483726456925479812081729099148603128817383823349874177601483649363443629797266353505128148346504668013112516658709210447888476683644215318547939578632689047385070486725776616728775951188373995562126719830630186224297001664653657376701593820839819227239012389945904201947641848571743002475093223467727508799389112670619349538216624451107278566356538205027825773372693790876229283776699776668673324228648555177522795448091003865450443721385240312188380934452927999880944398283562646987935197484153913338034721643352341110188831747924157072072245080431220802608025632166581965035854429643014948279805147039029925901570191327399045002121934899245949694878998084270252394571639440276303012977932473416961377741530574723841128087352646276608803092990359329805911016589960595318260696538145861378184222594295368523370183593615453728104118940178806749669292527131856338928950534687078315742376942556067340493748013079986650108581661566625952832547975664104204245266772364136426399672033900881143013866720071762357024246563578716791596502959035949707942114058297571063224852479304712424224698705074161554814511589074734893438665379042465126946066183798217844871206319563964249547038604724809195218946248045931181781848388648302356928965438972159143110543601419210611157998706075809890645518062642743976222144335027380481419823222312571727981383945082944241118753124572611641162723054993790376447117961236479001767862287056929349202106219297650183442311351321212292106693020869749171930694764333042975531103423332062651491367652305075786902551823638766053424658685624001664321405198989351609425721614262610577447323442456534328839902000718410435720210162216128942652151104489582109256737212415018657515814096330764099380451356109091897789093070368808356793211019740790538684852096180526352536510600439365576450202076861124969729312322222140935685404495023820)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1881862310573575060661037983289,279811905220483191107787495941193787004,2967213709425546970352984613767909817356556106687125546670,921934236854870328169498194633204938979149788461262512,374181326176717577183066418948996534931978930908194534,253431808374917801602885869391344760769360496693920388403538847531,253433214911612122732888766379718853981213126573609690333201196955,2965847565194945295224839770696515107681222685739864894285924234848210,1110787995878109743920830162261934053550048,9635065410110130610344713068551730943549532141,70000234387415148518641823168108221015375633163760342202776710290408175363257051995195810053116815359]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 60391992461139808772985209568479600531481099743475273437697847425429993093729713741836251471342807420271364087632016682394282678920459898532317730324001581665590034110124990130831212806785586998775556609261663208092710495477142218949937096134170438019276407264522646823838515152112617603563729184371044809546689266839011235127940791077446353605401750574847135798330704473981834158369913352385871076784437354514608063425547421819362451755102745724563043494134921641307418081424321611831052000084515545513543355520789339638065693578708281519292362754429440498977681252604519656698312715224265500170397340156243766706305069700595630029532282772607228017717587042633409150156272705688422229959669038869063043986371469216596386248239395897709020191142240799255951790930712221604144976480578498851664864691718982010340012381093025769713674944434554995103509813034856910357354373722157397296679547005599835584780656316897934687483435673147350933216225517521732940685198372212492720866849328788897504677447986731018853568336237773293281956921470119174886924687013838537065459673652307303483291646542482451664661469181182865454801798096552152249842494725855899224238986244806510948828561197712956550405868627417065698594972607083664199324322694220884777872837728053445766274117305592773814043638647913038407700755020458407495919187663386866367427107869667318490778160409135267225606714364308542107263462503626521216602513808650825112464218564286093551464291328051062105881986504435160606150945913273021112230604277897410560110207064273466723328998860025064137240782561003795754834676787646642666546638299483922945393300531278685715379954633826184046611566036818083160729593138419573423161612948914717998150658324237485998283152689712089816856278354623030119317543552014863846430204919384985836536228431973301556180105299505911210272331105229694139355628899683464893440794946102557303799337768622516295728312825182889565510064066363000829293910131968059794469032515659162309071762335977646288857947147021763085229864618397307861834814669821134064198761052801285053403780658142817495717605984011472064496720157288840740144633081611003121873170481885935866268288900765125391797004612072933387714962017723324726358197173972290157468205098266047121114604241327470584931296312370915677191552184098995379316215929777633074880867525700880665844334796387251118345863223122683324262113621114529749195252714557950485013202193606389883183162100953369192232919427922434573034398438110224429824747565923302814003474761618009525106157737201766446926387062945204676835681343131036577115294515991776773203823131205082174267903501496831621443244222591104148663222445858582768309821552364470513454317148116626753255498268623226018423021757541010082152048224661609643261223234453854990330398279254404216311004405362003008194452038049979596551775123655978485)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [14006544980596807131831995575203800998754052301,1862084283279506311371218119085,36907020006430122923101773628081900060199906339307,1725645590887304469768887814739409355943506135010708140674718854703602,383169561469484327293143563002755676507962840852720124,3089870225935042518252816188980519174711625719963101817343]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1343032096663406172720680158744463679544553849042709971950883899881683917325277743618482583816157325548549995798256337964943523592095255322100981867240905812499580452224677682624569047347048672745335145859730883362798650766613804384517419364210685886309694692466530633450126470243467435151726258907694077380561737928482710428499314005415044116122112799498011107012942735200800286926711784766227193442989615456871331201862325911577974482670030494398499730106405743355798319632184238576129112852806449101347327239856576874034587413035298736139326110351978072177186076317201951081545887725214933366042897830706164323928301898860755669097513662759772086685146864612511387875454391098365465150747379219449246474662311458688946531838528077879910071829229608363350895351520405701966448641865004215868563941809872486236307857673385327311284421477138134483526583322817732416539025047892824857529379656852226540842071403556214755160942365035523886837814436062412535391882970008984569792011403267991502830591201866141505069317058870778665707201205523286949894836612075295711034554163811162583977538092487204119308487348957704302267421103804240147979343226579357842057213306142026309616723955766989531982883260723693263681526852673261498863415515307132739599954569946921375556966933283868587704032426407406825451510937685301186660035454593397309427086218559010471356152322146779216978109032154704677678638135183843224442871318651860887700623657256203484113677045246141144400246488778861880680124314252508677535622545834568604493449861157849732589082490833375196467701256162417762661527567174843391333922593497515967872284870479493152975423957485076300289519557696709275948250181327594569351291911613665402863259673020773683724102030388632249629910489539969672859153033604417564892895028154322251280392130238279348534942225229135990778681569040796051603383216198067697638923011391449155388612405303928374235503367406385187908083490208398016182954837419894246896777386434540199886294999845845183524478069082185875552519811388755559716114760583906067412121527721202497457042475048218406046250696610536142732584361278465258598926684465591031976742081574075964733248675894448648626141836438611507513874579361224500417854902736715187878122931226387688823620382157277890956291019199916189746481000989093381051186216047959267549578891600743888773105938896645315510043877261804367681637422242163289563260831839541329856952356272464011055334650261569115960160407683432930780706328063857658174179716542708021632258284486167364289630682832721889515258813978037127874596386165390103188316103979568760671101533131566959615001766871926337321631299510550240976453934744944520416355333086028742219867734861736579154364464194599624859824271427292662404252224465464954256885347229284678586632822021168830181593425018239153486940106343966993252540)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [85080896432358496339493670092348058154,295005056259504555800029739,302804980937307720503273449312971905141958002363989612007055059675,302342309096937590430646712345094702402634319229512542,213351479155282403686107757792408136634,3138925049019517099495077778022782204290925762788507151319,3138853211464161964291213582751278492652589859822239116258,404819031583396481490015648507473739792713428079402289436436098027,263306443122794891360718083260316355747250678126564458286864034808,1339513579541529631083042660366229931879419,27166999261621028731397557999442675420494963972072965888933978655217314815]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 63337839772626429683098650063520395815793018583839266268164237828815633075522690443536165687415400190491439847599772397211381984071824432803036317500981060405007638459606846236069299822413700200343192557137410341953658243266879036236114046562944460860922680418939207495189720856240126193599548499154206882902643448506990618111020575323232722508404948335054427434890076825734898994954830062852246070264720329256056807096335158743382630153168252652964494523968331956389265319941481195360359318260844974024383681552327351551447793939853474617624198138749841003699417344947771420515549682613616015619128640752082757219966361335293517356495353454224818166025427695162779628716313624096183617953669855510286416933307297492699488938709654354841567570120947750272306793262526286862963894346559009472002027002716969461331884078631088917698394516871253834258731582586847140347292795491341461861728091448526129991364711695393662524090755307160596102483992461541286121257351303565300019007422804663458831627973897757041102798828033040608016537232009078567232941025393676281428383325819271502139087436291689579441266552351689917813235506408657596421961930846079544175624690637601222615579361636365948194290201954878787869190845626266185231446819123627595716243460740703605785440622418899783010556695565162423218154343681838789185209815379400046959604387897049256386922490280753973207070937459066070695942546232577853931304933778264405986967901312512717748561257293304112113267113509265813273226461740979856737226437304647468494944198643611287447055662560241918979234406142429469744152820464124833754104750716482238554479268310628947996295089868487675048643134646024245296276042993335267309405008977563653153547111953951315713064394289264057674912194680021989478714088602606268185381949610695523050752626155305995210851727765682207915744342582953795007969943584483962085609163590906294776881520469708828871733268153455041324950177507586582653731559497860645525776073368760925797264135149767165135313346669139996633941007617848444726461485576501027000645624030454620120871363764341460892389533082369318951421613072156938418629312625423865778962652002925060281551320164538931709690866464561528085073661104488730257746199909527475759467322009594774464598943370383043424231460092886260460899850451316742845401094875524140449139681092811507123529284418080055839881585131765690127767434546144221767207159580592246550221365413628686732000943809794320500409926866398851118855325910260030947016025287906614632526989246025149432047432174969307641980029899180593172730664454851886285838505454594043910550250253033999735315618787135897994700414837179421018323630290907659130924734558527722378627563383572506427114267852109194226120102175753127927368315289302991228077111579190671812460054943472094037160220879189299994255716240773552394668145362236703454)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [696982703249649478249851419846925911845905,2159119771468162565584593775693,36907020006430122923101773627786716121825488039059,17606716251562299090001936396479679,36011359208764097850560,25512618240807593852028498724582515929798638667621985417587978,25713951401924615923041276388652543953925793931906725917912423,2965908460113579309128482471631286788894424175531016345695069680561518,115806115271087021382927581638548529955274766816720241605995756447392164375952,421286934009735289251176768726313998352892929145028635300490505617,107432869283412245751415297939776890089305470364970527605723348360326330464345026426465727,115806115271087021382927581647684030236743202124043458420440013012102640201169,13114423162895035169951909375846467530525299750726427542856585923013575829399561203163,28272936899792465096494473698638448577263675975457624020766164445897059807,1043055926365987647474974828233161349398330244743856262851805035209598804172947854225274695140,59061844491225414500895187246776053823470860165802053767216474993708177396257547052838081042762329578,115806115271087023793457259653156253901109891511198300174761712102207922793983]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 55692857628550667514236897053652139055288776552654005697842338011829589112261639920759604700699261943577028335063599547583245311073968082160933649569113801156042369156498406480097877521303392330157349009476297564254217389249834203110919628833719819094248175323436915040738780061208924718657718533254281012098665277524819531634832362008137938860225474222997439953310970105182689663158265761198999582208122708164131812310824091760971295361741679780305641948102004183755442329588025248483533038424804493904245308151825941000526028925968435572633281692656397133117396549322250778353830582739746374949712363734743194858293422803112979047060157165867336489526972153650950917703362208943231802581210593384669810798859053095262830768395462333285831224590055146600521888455868145187325895039318869495205547470090709701793333363696458685645812585733411527720196907514867960184406506059938390778891565809069058117685535599381186337489832499834807556441270024733464258385230344586756448680181988488993528236155568812064904758798592315841585018716419998614187226125543047989244408227913337902625635959035390399303433661301095063083222443584840484396785707519946972144218669554538725752825303839228944303108859788755988711935861476158895222165194506689552327303615709973005482993661985744857544381571318450706018035254328333335816389902318011840979465382625394552579663926433735044560939031325786677937236181125465328922420228163874821262849271513747738030913564607714307252116192644535816514338858007600829082787689599262885634437074539107044450533380159394006754746696873068315426786543341402590984560335604194947875282266304155284525901848214270221109920937198470365108271796587731128221400824891984330579922642196638661478181115045361269850317977762243753109076484602326368001677665957236885763445456778383647658190595666668928023883959326268479515287313921332606481179902966164520643324960071654755949358773652579192743705668273566654547838029665628780383441084087147963467273227990401453384472197393634968481804888466981453471368311384180976287876152161121082230299254921645074133919014249913462216083648327799771246601784932969767237525911319182832132309396937672969750744676787658492392997504805298786083369087588433810524747715386539200647064891598680665139298996436766817051439355371301987003372775602205019098710287199625474195821544467940795008679435984709201313765672000431840646785161179751665313129696177584097737553310135605807517513843522059327900674347536691220308712721536316412028606438014689027589557669480274911153073836373876537629017309018224647362119339906001344921148615656109621579059104280743332626946286386047793717031368072761050426454894900124548618895878063867470426652556499163112347232062667675924864880213573357678761780185554384096890887385016389399494984560049407786571601162965062053060)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1698674120867315849110955044742634410937414387033888890744679371796028,3451182553564373307901027239074850723980893084387963666787325732056641,166171350073457306536847184107223805609,46772557646054522059632551093897104812108839022434,2925359921745456565798515006047941057954427264396749558437740521353091,2965799845563077246335151512623811244119177219878744784221447066644374,12811002848354075173238800179488899609166403850351322416143466846543572894,190898818498162542372112816879196893679202807027445734901906042787,2965799845562782992224066681737906519322603698859699890558355731017698,573434810602183898214657573412076952174459710627921516068951951383893554044060973543026317105083416211455]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 55271736989375632458573885079464809795146325057725952479455241534113303786322635351782346899261172197603844999704482049520151884455960213502165771431934558212133897866693275567897666575415495607156977985803716544286571063305085482363461590350373205175052395550627368374937687144890166175178457224331253640096457372939997732290998022508729229275887817893486493014489950564351437626247562918520561700662752638870827796587357785920910037915391128622022232905547930252975895805143616569742571739721490099690819868212392622209028441188451696697990938412498367796945130767211416042310729693995421429501546092843617282689696129207168163937473192637517909941113444206091309497261449379322615150897152976472134077781574306698796114336859341370165572538712056501378306319049540455419053867676405464578587657200293842060289690890531151076798202282679347766437198489315760614291945161877732228629752621987655627181004611995274664091320355291981517153250975912954866043161502271759710888715683460878663573851744089771472791235703881660626961001764479832658669160651659760385460058889761088418331922776563702095497854676362654837327324327993542349163935796514058202592965463897649288985450984731853765318230939155696602533699619706488123272307154032066122620403971572003514359081216864736947459557370377636436295607998189398314268877514604940469157231710438569840482850982235464685117391413730239745981183570171090801378939489525016860090976057047188708110393555406005772516300047513131639771002482171001626635959932258389291937301840786868973265691696757685666410163835164524679695284860853315129321862701614889020513385407197568046076603517932314985193146593231525438252954053357271687982534434877677051949175548104115560921855983814385584405819948533004306544118808001194338759236880830671107009680011463754478799761056884652748760310828733820672301602863471685352881214801772960288643849245652714624294083498910297122134194422007684703146585631498443784245915847200246359564422135736915700834039665012825896042107517606560226172558543596521191479507493628741114702416154228326241186620699988218413462525395991382187806907218921635166296470750463121773268641890112436025597419012175773674206666157845537160700124464363035930299522671438568824495444688160955350225996132870022003057462029744691830056830827709085119190087821760981803247466294473978919548501572639867762125036410811958584544080490903790043522844294463463569725712638401037931010826436793562965268855951974972614682301575310801699075915560674586205383242326068745426687855217164910730482288703806249503001419923842191106995342655968801328978029971171462465420751368807368406279597670732351120525151212048004084006346974556744039848825635161211133129945550694638916515052326264648145586350078108819999323862108974412718512720073498474455053309053416782280617)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [45676431418056344870979787469359892547366889615602,359215549589029320119793110751469594378587797996335437,2942693780771514369882911193942313570546031382040553091562,1043083780960308018436268539400362033781336644840699937152424895491111069919807980924664443391]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 27718335482260087623857183518479401884537575702762469962790804879949046138701708367024481375861957357855324679810992618572360045597022314505339897120302451442507197547101228233369482466767104895012744328166649639232054420457577110272972030808355409167540350780046076635547904987523871010498483399735091744185914947797545030713472777003284846337610134249943582932092032371545254616745517095625165195964497409104613454486282218320699418040357720326995665166676294716480702991818986172059774154641216293543278877407027185983388525816243533404285234744764386750064538543622581219095635068938254635642346696134921309770074753414612642926152250799899383641375266295258913591461661030421853898869407601931919023871518575740424931741077285536525624831251742869300911101973453547286440027371585974215696606293078115004826445803785175656337357564808560947975182090976435855136113425759525605026938808507572203723151741162252819159899824517469605761520419256249112021314062856699024144583901900670249562350735559116039958827199729061754768496672668749553105724154599082552413433601565162119198025062327630310482015332614880138274978658010162300212543078207342171073992866666397974223158895657081929639884374418505283557590097815290388100726156730987741341868891457146453041186268870862995584122712999418116584658915510818856557615479449326990562253170561535849242319803297552497804902280553354056085398182204089308207076514384349378725488124271264977417432082087678819704798548259879792329980764978401872681638298941076884051912372264237993806700604644768342825773326224441216750755084112849655673672492868921002452069575499042727225527239542656644802009275702205124792128546514969441355419135676893941873740294437487205886428342732875519668223602895877285246643003343481446827263100144453422501133725270962591756774961883501313015840016583126038241505658838677371996724131160939937043394662442540496096279194215160948855370392383424548187999481537519862135790916996883805698411362752149264141461589852743007052935713113496539843718706126674195511745523166005012183695949465163882541268924699581702942924840530182505755907785719215464219712564083446078193700745607423211992232064369596948326142510081863879955721880166064499641769000011755467015403625667865337664387140831483194422281331393259947551462842536088970273745671777460499734986066217373468839030959686272503951337452968649651140357540312402785550700269124110060844141258101274834654480684944967298706759188935000000107016101754529283351680536915338901275793028755241573371162060355974858680129425961048945860360336063771590146602738091393713040268649429013485997506701475353616827169891315094412915595894210160533716849529164721988038216627262454976316680272052680305283879269638784217241)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [4505251465628677114636446976048183118997648078]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 207 s49 29184 (Replay.Compact.unpack 207 29184 2622222074328659577030885028038272673334176325254013034296189702432849736138992893785800706128892960594658103665505460286655806158302564387766436441354250133827405055217416742946767145277566285709660405866023867773630699929691281093589820772867198709925937925388439321679112531767409623249834229485844382180544507190189947889133010139082744426734338716212393724089609472581270410655799822009858208464789117664154374044014135937035180844533344444156337339136897886253995407417301634426974743924522635324602988398073946500289318527642947644507992009410287198813111240705696049930870448146312675156375894052612445522067272234167135212549076123267872551500041835348827585807749711831129850543250578386823378869288635956941731678173694785132027577105041130357957104866649369899164482651500420483733702876308359038670566452585562415718748183055891431906088158138320464816373731560992969938940730115131808366248114742513538415565468664266326339941863352618899068341280020063051624142850182965142867228573807137264932064389568892309393429850916907008512735126684163334058479276629448637796841975866726600467919437)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2540252960614826006883720499200 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29390
  rw [show get s50 29390 = 2540252960614826006883720499200 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have bit9 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (2540252960614826006883720499200 : Nat).testBit i → i=12 ∨ i=19 ∨ i=26 ∨ i=28 ∨ i=32 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=92 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2540252960614826006883720499200 : Nat) < 2^k := lt_of_lt_of_le (show (2540252960614826006883720499200 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2540252960614826006883720499200 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=26 ∨ i.val=28 ∨ i.val=32 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=92 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
