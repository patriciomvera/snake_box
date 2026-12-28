import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080930868) (lf 286725) (lf 286725)) (lf 2617548809) (lf 1679555) (lf 7986798679)) (node (node (lf 113810124972175) (lf 13423370312) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 1794259) (lf 3449251)) (node (lf 118209782210711) (lf 68723570860061) (lf 16980353181) (lf 3539273)) (node (lf 53328528777233) (lf 106115691421857) (lf 16644907238) (lf 100065222246416))) (node (node (node (lf 4630618117) (lf 1335396) (lf 4630618117) (lf 4630618117)) (lf 1925307) (lf 14027432077) (lf 16980598971)) (node (node (lf 1466515) (lf 117661166649416) (lf 1466515) (lf 1466515)) (lf 11363716799950764785700) (lf 122060220809414) (lf 3490077)) (node (lf 17044376608787) (lf 106115557138605) (lf 15101321423) (lf 3514795)) (node (lf 88521223381137) (lf 680003) (lf 8389501005) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 14966989007) (lf 1139548160517701820)) (node (node (lf 1482905) (lf 126458870415456) (lf 1482905) (lf 1482905)) (lf 101717107859607) (lf 1794139) (lf 3309867)) (node (lf 121506840682651) (lf 35738356211743) (lf 141302345474257) (lf 3408241)) (node (lf 811043) (lf 56630687948871) (lf 7449747505) (lf 10940022812))) (node (node (node (lf 110511187435657) (lf 12214689846) (lf 110511187435657) (lf 110511187435657)) (lf 4362477613) (lf 6510223377) (lf 17249050817)) (node (node (lf 47832447049751) (lf 16912449643) (lf 47832447049751) (lf 47832447049751)) (lf 864792845495992472) (lf 68725987057693) (lf 3277119)) (node (lf 8191210140627843104918) (lf 12819325087) (lf 13208400242012121219142) (lf 3187075)) (node (lf 3691372583) (lf 8486466154191170060422) (lf 111830139851395718072385586) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 162730271342600) (lf 1925327) (lf 206716307161204)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 14698569875) (lf 3178761)) (node (lf 7896026205551489900690) (lf 68723839311917) (lf 53332690034719) (lf 3342667)) (node (lf 53330676293657) (lf 106115557171361) (lf 893035) (lf 109960827043856))) (node (node (node (lf 1351813) (lf 1925155) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 15906611405) (lf 68727732019261)) (node (node (lf 14161240211) (lf 13422649416) (lf 14161240211) (lf 14161240211)) (lf 12416622757) (lf 999917328870719638) (lf 3522847)) (node (lf 102815008792731) (lf 139101174472877) (lf 14967070879) (lf 3424613)) (node (lf 123705863938193) (lf 1728707) (lf 139104127393965) (lf 13087473688))) (node (node (node (lf 4899020807) (lf 12080472116) (lf 4899020807) (lf 4899020807)) (lf 11879702695) (lf 16040714439) (lf 17249034431)) (node (node (lf 1482885) (lf 138553498501216) (lf 1482885) (lf 1482885)) (lf 855785096552431766) (lf 16846135515) (lf 3375413)) (node (lf 12684894365) (lf 11732412989545260630046) (lf 1013431976714698912) (lf 3506545)) (node (lf 1859747) (lf 118211393167559) (lf 202317387923504) (lf 10469531676))) (node (node (node (lf 24740957921293) (lf 12885450816) (lf 24740957921293) (lf 24740957921293)) (lf 4362477585) (lf 123709085573265) (lf 141304224751841)) (node (lf 118207768879251) (lf 8254890043) (lf 123709890977949) (lf 3473729)) (node (lf 18144022470681) (lf 12819226783) (lf 131407277777123) (lf 3416479)) (node (lf 6912532487) (lf 5436416009) (lf 1859795) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 1679437) (lf 17181909176)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 14765670596) (lf 3375385)) (node (lf 2214797321) (lf 68723570810909) (lf 52232909938719) (lf 3490135)) (node (lf 106113677910173) (lf 9445602264933595545776) (lf 1941739) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 5436465223) (lf 14020088513050675216444)) (node (node (lf 12147990675) (lf 123159664394326) (lf 12147990675) (lf 12147990675)) (lf 11437512784544503578662) (lf 8120885321) (lf 3408169)) (node (lf 981871590655615122) (lf 139100905906333) (lf 14966972575) (lf 3408231)) (node (lf 123708011454617) (lf 11953832472922519257092) (lf 7449927727) (lf 10201366552))) (node (node (node (lf 4899151881) (lf 105565330604086) (lf 4899151881) (lf 4899151881)) (lf 12819226791) (lf 8781650092566125265038) (lf 16040845503)) (node (node (lf 30238247673875) (lf 16643981412) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 14967070875) (lf 3506485)) (node (lf 52231030431771) (lf 106115691372719) (lf 1153045214430625952) (lf 3252619)) (node (lf 3557072901) (lf 118210990497927) (lf 1007735) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 123709085524113) (lf 3162371)) (node (lf 100615582834823) (lf 12819325083) (lf 15101305037) (lf 3178821)) (node (lf 35736342749209) (lf 11806208975238779502624) (lf 127008828350631) (lf 3539325)) (node (lf 100617059360903) (lf 128107132035269) (lf 8121131109) (lf 123155906297886)))) (node (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 5167947789) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125476) (lf 103367511432038389123694614) (lf 3490073)) (node (lf 12416458905) (lf 106115557187741) (lf 123710025195679) (lf 3318163)) (node (lf 123705863954585) (lf 9445602263833815416992) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 7449731143) (lf 141304224768221)) (node (node (lf 12147990681) (lf 15772336214) (lf 12147990681) (lf 12147990681)) (lf 105015777091763) (lf 6510157849) (lf 3162411)) (node (lf 10478164998020239958042) (lf 1564735) (lf 12986944728738600452128) (lf 3539303)) (node (lf 1335331) (lf 918844288368394372) (lf 131407143362735) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 117659958689846) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 6510223437) (lf 140753462083774)) (node (node (lf 30238247673863) (lf 136354877866086) (lf 30238247673863) (lf 30238247673863)) (lf 106115288703129) (lf 1810525) (lf 3473719)) (node (lf 105014166282391) (lf 12953575599) (lf 13134604257418382426148) (lf 3449251)) (node (lf 810742502000967812) (lf 127007486173319) (lf 1007667) (lf 15771861020))) (node (node (node (lf 87420906365063) (lf 15772155968) (lf 87420906365063) (lf 87420906365063)) (lf 105564995960976) (lf 1728595) (lf 3293443)) (node (lf 118208171532435) (lf 1548349) (lf 123709890863261) (lf 3293511)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 1044962122311188646) (lf 86871082516496)) (node (lf 819750800901554310) (lf 1044949476249747592) (lf 7852564533) (lf 15771877406))))) (node (node (node (node (node (lf 286727) (lf 12214255651) (lf 286727) (lf 286727)) (lf 3288637449) (lf 1794253) (lf 7986798647)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 3557187603) (lf 1728659) (lf 3514795)) (node (lf 118209782145159) (lf 35738221977645) (lf 9298167940976811278492) (lf 3162443)) (node (lf 53330676293661) (lf 106115691389105) (lf 15638249672) (lf 105562780467216))) (node (node (node (lf 4630814725) (lf 15435874339) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 14832738501) (lf 2056411)) (node (node (lf 1728659) (lf 123158724870216) (lf 1728659) (lf 1728659)) (lf 1387172460931489828) (lf 122060220809366) (lf 3522845)) (node (lf 32437673631771) (lf 106115557138589) (lf 123710025097375) (lf 3539297)) (node (lf 106113677893785) (lf 811075) (lf 8389500973) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 16040730831) (lf 1153060608667254972)) (node (node (lf 12147990661) (lf 15033262176) (lf 12147990661) (lf 12147990661)) (lf 855785096552530086) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 10537361549) (lf 35738356146207) (lf 123709890896033) (lf 3441009)) (node (lf 1351843) (lf 56630687883271) (lf 202317522370640) (lf 98966515908636))) (node (node (node (lf 684626317392527492) (lf 15772074038) (lf 684626317392527492) (lf 684626317392527492)) (lf 401453) (lf 101553310987325458780586000) (lf 17249018081)) (node (node (lf 47832446984199) (lf 16913358972) (lf 47832446984199) (lf 47832446984199)) (lf 1116998273120780468) (lf 68725718491165) (lf 3375425)) (node (lf 8191210140627843104910) (lf 105015642808479) (lf 13208400242012121219110) (lf 3219847)) (node (lf 6912598055) (lf 8486466157489704943750) (lf 2056419) (lf 98966650126366)))) (node (node (node (node (lf 1335429) (lf 548899) (lf 1335429) (lf 1335429)) (lf 162730942447624) (lf 1794243) (lf 141303956185273)) (node (node (lf 82209907429036952849072136) (lf 819267) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282405043) (lf 1810643) (lf 3211529)) (node (lf 7896026205551489900678) (lf 68723839311901) (lf 53332690001999) (lf 3293521)) (node (lf 53330676293649) (lf 141300197728433) (lf 909419) (lf 117657408552976))) (node (node (node (lf 1613957) (lf 1335403) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 15906480269) (lf 68727731888189)) (node (node (lf 10537345171) (lf 15772221512) (lf 10537345171) (lf 10537345171)) (lf 846777897163571364) (lf 6510272585) (lf 3211559)) (node (lf 120407194837147) (lf 139101174472861) (lf 14967038159) (lf 3457381)) (node (lf 123708011454621) (lf 1859779) (lf 130307833036972) (lf 109961363914776))) (node (node (node (lf 1677795333) (lf 15772057652) (lf 1677795333) (lf 1677795333)) (lf 12819243183) (lf 16040845519) (lf 17248936159)) (node (node (lf 810733705035399300) (lf 15435874404) (lf 810733705035399300) (lf 810733705035399300)) (lf 855784546461073558) (lf 14832853147) (lf 3391797)) (node (lf 14832378013) (lf 106115691405495) (lf 1153045214564941984) (lf 3539313)) (node (lf 1351717) (lf 127007486189767) (lf 974965) (lf 13087506460))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 532529) (lf 123709085556937) (lf 141304224751809)) (node (lf 87421443301511) (lf 12819341499) (lf 16980353243) (lf 3506497)) (node (lf 35736342749213) (lf 7084410014100092207262) (lf 128108608643271) (lf 3441021)) (node (lf 56628540203047) (lf 12101424440460528091144) (lf 1728691) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 5436448837) (lf 16712007864)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 1761367) (lf 3408153)) (node (lf 1261025489527685128) (lf 68723570745373) (lf 52232641437727) (lf 3539287)) (node (lf 123705863954589) (lf 9445602264933595545760) (lf 1958123) (lf 15771762704))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 6376005711) (lf 14020088513050138345532)) (node (node (lf 1286291) (lf 14362116182) (lf 1286291) (lf 1286291)) (lf 11437512784544503578646) (lf 5839069209) (lf 3424553)) (node (lf 981886983818403986) (lf 7084401006900703232156) (lf 8265145767599913156766) (lf 3424615)) (node (lf 123708011454609) (lf 13758963909) (lf 13503516619794991923246) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 12214362166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745419407) (lf 1712209) (lf 140754267521246)) (node (node (lf 17044108140551) (lf 16912449636) (lf 17044108140551) (lf 17044108140551)) (lf 106115288719513) (lf 14698569883) (lf 3522869)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 6913040483) (lf 3375481)) (node (lf 6778429477) (lf 127007083520135) (lf 974947) (lf 10469802012))) (node (node (node (lf 112710479126669) (lf 12885721152) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 1008921229322191048) (lf 3187075)) (node (lf 118207768879239) (lf 16845889723) (lf 16980386013) (lf 3293509)) (node (lf 53328528793625) (lf 1441187619047702576) (lf 131407143297191) (lf 3383707)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 8121131061) (lf 10604019742)))) (node (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14027432133) (lf 8389615675)) (node (node (lf 10109185075051814371347) (lf 16644595832) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11363716799950764785700) (lf 122609976631447) (lf 3522841)) (node (lf 12416393353) (lf 139101174472891) (lf 123710025162959) (lf 3408225)) (node (lf 106113677910161) (lf 1597507) (lf 8389501029) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 7449862223) (lf 1153060609606910172)) (node (node (lf 1286297) (lf 136353804124246) (lf 1286297) (lf 1286297)) (lf 101717107957927) (lf 8120967193) (lf 3195179)) (node (lf 85837127663781805736280076) (lf 35738356244535) (lf 123710025212113) (lf 3285391)) (node (lf 303139) (lf 1630279) (lf 16040714415) (lf 138548666662936))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 5436448785) (lf 137454927200446)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184565) (lf 68725987057755) (lf 3506487)) (node (lf 105014166282383) (lf 12953575583) (lf 13134604253569890156580) (lf 3473785)) (node (lf 94569074278532) (lf 127008023044231) (lf 811091) (lf 136349911810076))) (node (node (node (lf 96216999387271) (lf 136352327729216) (lf 96216999387271) (lf 96216999387271)) (lf 105564995944592) (lf 6107619411) (lf 3326211)) (node (lf 118209782145171) (lf 35738222026805) (lf 139103322218653) (lf 3342663)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 1071984270166769830) (lf 9663963152)) (node (lf 1035927981531652258) (lf 1044949476249731208) (lf 8121147495) (lf 136350046027806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12215148598) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162730942447652) (lf 1695939) (lf 7986667575)) (node (node (lf 113810124955783) (lf 14362894422) (lf 113810124955783) (lf 113810124955783)) (lf 3959873587) (lf 14698602707) (lf 3547567)) (node (lf 6715326495144419672198) (lf 35738221977629) (lf 1826911) (lf 3195211)) (node (lf 35736342700049) (lf 106115691389089) (lf 136355080093896) (lf 9664225296))) (node (node (node (lf 1122437) (lf 15436374118) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 15906480325) (lf 2056379)) (node (node (lf 10403111059) (lf 13422592072) (lf 10403111059) (lf 10403111059)) (lf 12416622771) (lf 118211594469526) (lf 3359007)) (node (lf 50029859676187) (lf 139101174472885) (lf 15101321375) (lf 3375461)) (node (lf 123705863938201) (lf 1614019) (lf 68726792429645) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 12080414772) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 14027448463) (lf 17249034479)) (node (node (lf 1286277) (lf 15772418144) (lf 1286277) (lf 1286277)) (lf 855785096552530070) (lf 14967087323) (lf 3391789)) (node (lf 12684861595) (lf 34638576148511) (lf 141302345474209) (lf 3457393)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 202317522370608) (lf 100066027552796))) (node (node (node (lf 900803497552822404) (lf 136351656640566) (lf 900803497552822404) (lf 900803497552822404)) (lf 35737416605713) (lf 123709085573321) (lf 17249018049)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628740248) (lf 15101305051) (lf 3408193)) (node (lf 8191210140627843072142) (lf 12819292335) (lf 13208400238163494748198) (lf 3375485)) (node (lf 3691307015) (lf 1646665) (lf 2056403) (lf 100066161770526)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 162730942431240) (lf 1925339) (lf 17181909224)) (node (node (lf 82209907429036952849055752) (lf 1597540) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 1728709) (lf 3457297)) (node (lf 1253401) (lf 33538661785629) (lf 53332690001951) (lf 3359063)) (node (lf 88521357631641) (lf 141300197695665) (lf 876643) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 8707854109071898083468) (lf 14020088513050675347548)) (node (node (lf 12147957907) (lf 136352864600136) (lf 12147957907) (lf 12147957907)) (lf 1499191) (lf 8120967255) (lf 3227943)) (node (lf 120407060603027) (lf 139100905971885) (lf 122609976598687) (lf 3539301)) (node (lf 106113677861009) (lf 1613893) (lf 1957999) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 136351522422836) (lf 1677860873) (lf 1677860873)) (lf 11879702671) (lf 14966972559) (lf 17248805055)) (node (node (lf 1237015) (lf 876644) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 14967070931) (lf 3424565)) (node (lf 8117414157133615939724) (lf 106115691405471) (lf 9445746397716005126304) (lf 3359091)) (node (lf 3557138469) (lf 113812943986823) (lf 1007733) (lf 109961632350236))) (node (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (lf 401425) (lf 114912724066449) (lf 141304224555201)) (node (lf 100615985504407) (lf 12685107355) (lf 14832853149) (lf 3522881)) (node (lf 53328528793629) (lf 1581121) (lf 131407277777095) (lf 3473789)) (node (lf 56628540137479) (lf 128107132035271) (lf 137454121795762) (lf 109961766567966)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 6241787981) (lf 140754200363192)) (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 6376054807) (lf 3424537)) (node (lf 12416393367) (lf 95507501207548606221221916) (lf 123710025195735) (lf 3178841)) (node (lf 88521357598865) (lf 9445602264933595480224) (lf 1925347) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 7449747535) (lf 114852565098911132447113276)) (node (node (lf 1482899) (lf 126458199326806) (lf 1482899) (lf 1482899)) (lf 11437512780695877238806) (lf 8120885273) (lf 3457321)) (node (lf 981886983952621714) (lf 9298023808194401632412) (lf 1843297) (lf 3457383)) (node (lf 7084274890716363292816) (lf 112713432342661) (lf 16040911055) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 6510223439) (lf 140754267521214)) (node (node (lf 30238650343447) (lf 15435915366) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184567) (lf 16846119067) (lf 3359031)) (node (lf 86441664369572614550765582) (lf 12953575607) (lf 1053968771877191842) (lf 3408249)) (node (lf 6778298373) (lf 127008023109831) (lf 974899) (lf 126454307012636))) (node (node (node (lf 17043571204103) (lf 126456722931776) (lf 17043571204103) (lf 17043571204103)) (lf 105564995961004) (lf 941365585509941392) (lf 3227907)) (node (lf 118209782161559) (lf 12550824091) (lf 15101304989) (lf 3342661)) (node (lf 35736342749201) (lf 1441187619047702560) (lf 1071984270166999238) (lf 83572547584016)) (node (lf 127005338427527) (lf 936859236700815496) (lf 8389566565) (lf 126454441230366)))) (node (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 14832771277) (lf 2072827)) (node (node (lf 1237139) (lf 16912449603) (lf 1237139) (lf 1237139)) (lf 1387172460931489842) (lf 118211661586583) (lf 3391773)) (node (lf 828750302635278472) (lf 139100906021045) (lf 15101321431) (lf 3473761)) (node (lf 123705863954577) (lf 565315) (lf 7315693645) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 7449731087) (lf 1153060609606910140)) (node (node (lf 12147957893) (lf 138552827412566) (lf 12147957893) (lf 12147957893)) (lf 101717107957911) (lf 8120770585) (lf 3244331)) (node (lf 10478164998020239958028) (lf 35738356244511) (lf 123710025212065) (lf 3342703)) (node (lf 319523) (lf 56630687899719) (lf 1076488969238724782) (lf 86871887822876))) (node (node (node (lf 110510650499205) (lf 12214632502) (lf 110510650499205) (lf 110510650499205)) (lf 401455) (lf 6510223433) (lf 17249050873)) (node (node (lf 47832446984211) (lf 16643981419) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 68725718605853) (lf 3522871)) (node (lf 7010483411371519295630) (lf 105015911309471) (lf 13134604257418382180388) (lf 3506553)) (node (lf 98967120789636) (lf 7896134315035445444742) (lf 811059) (lf 138548935098396))) (node (node (node (lf 113809185431687) (lf 138551351017536) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 5839151123) (lf 3350935)) (node (lf 100615985488007) (lf 68723839311931) (lf 16980353229) (lf 3375433)) (node (lf 53328528777241) (lf 106115691421881) (lf 1071983720075411622) (lf 10939924496)) (node (lf 1035923583015338118) (lf 12175328519692063703106) (lf 8121147479) (lf 138549069316126))))) (node (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 1333091880531165192) (lf 1794255) (lf 2039929)) (node (node (lf 927837191354310790) (lf 15033172035) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 14430134419) (lf 3383707)) (node (lf 7895918115861830975622) (lf 68723839311925) (lf 53332690034775) (lf 3293515)) (node (lf 53328528744465) (lf 141300197744817) (lf 136355080093896) (lf 13087408144))) (node (node (node (lf 1155205) (lf 876579) (lf 1155205) (lf 1155205)) (lf 90673421238059478307602444) (lf 13758931085) (lf 2072701)) (node (node (lf 12013756563) (lf 126457259802696) (lf 12013756563) (lf 12013756563)) (lf 12685090997) (lf 122060220711062) (lf 3490079)) (node (lf 87421711769747) (lf 106115557073053) (lf 14967070935) (lf 3391845)) (node (lf 106113677893777) (lf 1630403) (lf 68726792429613) (lf 10201096216))) (node (node (node (lf 1677795335) (lf 126455917625396) (lf 1677795335) (lf 1677795335)) (lf 7449600047) (lf 14966972615) (lf 17249034463)) (node (node (lf 1482909) (lf 136354475212896) (lf 1482909) (lf 1482909)) (lf 828762948696850582) (lf 14832853203) (lf 3522861)) (node (lf 10805813389) (lf 34638307647519) (lf 1153045214564942032) (lf 3482023)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 202317522141232) (lf 105563585773596))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 4362477613) (lf 114912858284177) (lf 17248821441)) (node (lf 100615582834835) (lf 1116998273120764056) (lf 139103322218715) (lf 3440961)) (node (lf 1318945) (lf 12819292319) (lf 13208400242012120989734) (lf 3391869)) (node (lf 6912663591) (lf 4899528773) (lf 2056371) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 140754200363192)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 1810629) (lf 3358995)) (node (lf 1677910025) (lf 68723570810925) (lf 53332689936415) (lf 3473751)) (node (lf 88521357631633) (lf 7121298999747529801888) (lf 1007723) (lf 9664495632))) (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 1695823) (lf 14020088513050675347516)) (node (node (lf 1253523) (lf 138551887888456) (lf 1253523) (lf 1253523)) (lf 11437260579116744491030) (lf 6510272537) (lf 3375401)) (node (lf 837756402579759250) (lf 139100905971869) (lf 14967038111) (lf 3359079)) (node (lf 123705863905425) (lf 55530505183301) (lf 7449927759) (lf 123155503644696))) (node (node (node (lf 4899086345) (lf 138550545711156) (lf 4899086345) (lf 4899086345)) (lf 16040468655) (lf 16040714383) (lf 16846282975)) (node (node (lf 17044108140563) (lf 1925220) (lf 17044108140563) (lf 17044108140563)) (lf 101717107974297) (lf 16846151899) (lf 3473717)) (node (lf 1302559) (lf 12953575611) (lf 1153045214564843680) (lf 3391859)) (node (lf 6778363941) (lf 127008023060679) (lf 958515) (lf 117658213859356))) (node (node (node (lf 112709673787525) (lf 117660629778496) (lf 112709673787525) (lf 112709673787525)) (lf 4362477585) (lf 123709085556881) (lf 141303956119745)) (node (lf 118208171548823) (lf 16845873339) (lf 139103053766813) (lf 3547567)) (node (lf 18144022437905) (lf 35738356260897) (lf 128108608413863) (lf 3506557)) (node (lf 88859811120685952352403462) (lf 128106595147913) (lf 8389599349) (lf 117658348077086)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 6241755205) (lf 2056315)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 47834326425623) (lf 3473689)) (node (lf 101715631349911) (lf 106115557187765) (lf 15101321435) (lf 3490139)) (node (lf 106113677910169) (lf 9445602264933327044768) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 6375989319) (lf 14020088509751603462204)) (node (node (lf 10537345157) (lf 14362173526) (lf 10537345157) (lf 10537345157)) (lf 11437512784544503480342) (lf 8120967241) (lf 3522857)) (node (lf 1286173) (lf 9298010295745849426076) (lf 6510321745) (lf 3506535)) (node (lf 8265006124671624773784) (lf 13490495621) (lf 16040911023) (lf 15771828248))) (node (node (node (lf 110510650499207) (lf 109963377180726) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 5436448841) (lf 140754267390142)) (node (node (lf 47830836387863) (lf 15772467302) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 9224371956933029675162) (lf 3408183)) (node (lf 105014166282395) (lf 106115691307167) (lf 13134604257418382426180) (lf 3424633)) (node (lf 55528894341157) (lf 118211393151111) (lf 1007715) (lf 10469859356))) (node (node (node (lf 25840603766799) (lf 12885778496) (lf 25840603766799) (lf 25840603766799)) (lf 97318457409680) (lf 1008921229322190992) (lf 3252619)) (node (lf 100615985488019) (lf 16845856923) (lf 139103322218701) (lf 3162439)) (node (lf 53328528793617) (lf 11806208975238779502624) (lf 1071984270166999206) (lf 85771570872336)) (node (lf 127005875298439) (lf 1044945627757707400) (lf 8389566517) (lf 10604077086)))) (node (node (node (node (lf 4630585349) (lf 819235) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 15906513101) (lf 16980599003)) (node (node (lf 1269907) (lf 16913031292) (lf 1269907) (lf 1269907)) (lf 1387172460461703204) (lf 122609976533143) (lf 3440925)) (node (lf 1269787) (lf 139100906021021) (lf 123710025162911) (lf 3490145)) (node (lf 123708011454623) (lf 581699) (lf 7315693613) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 14027448519) (lf 1153060609606779068)) (node (node (lf 1253509) (lf 15033204832) (lf 1253509) (lf 1253509)) (lf 105015777091735) (lf 1549291054145536024) (lf 3260715)) (node (lf 103914654638235) (lf 35738356211759) (lf 123710025113761) (lf 3375473)) (node (lf 417827) (lf 56629748359175) (lf 7449976881) (lf 10469269532))) (node (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 4362477615) (lf 5436416017) (lf 17249050849)) (node (node (lf 30238650327047) (lf 16644923512) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184537) (lf 68725987057741) (lf 3178813)) (node (lf 8191075032088930599054) (lf 12819325111) (lf 1892455) (lf 3539321)) (node (lf 1368103) (lf 8486430125394151096454) (lf 679987) (lf 10603487262))) (node (node (node (lf 96217938927759) (lf 13422362691) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 1761491) (lf 3416479)) (node (lf 118208171532423) (lf 68723570860085) (lf 14832738461) (lf 3408201)) (node (lf 35736342732817) (lf 106115691421873) (lf 136904835915977) (lf 98965710602256)) (node (lf 3288653861) (lf 1695949) (lf 8121147447) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239e0b5834106e9 0x14ca474c5010fb5 0x17ac26682cb0936 0x133614582c48937) (w 0x76605b80b903b1 0x23ae1a783590445 0x1c9a476c6670aa1 0x23be3a087278ed2)) (q (w 0x1c32478c52b0941 0x177415a470d8ee6 0x1dcc36a48f38aca 0x23de3b4876691eb) (w 0x194a47cc1e10561 0x2cc00c48fb8bca 0xaca47ec4910056 0x240607088ff84fe))) (q (q (w 0x128a481c61d0c75 0x3ac00c490581de 0xf24253490781ca 0x23dc3a049098a36) (w 0x243633089029217 0x213c487c65d1205 0x19a44384911909a 0x19bc43e49138cd6)) (q (w 0x1ff248ac9131192 0x245e464887d033e 0xd361a683570445 0x15821abc1970239) (w 0x1da434e49198aa6 0x1874330863e8d3b 0x1fec0cf887a9237 0x1d6434f491d918e)))) (q (q (q (w 0x1da4372469f8d9a 0x199432e887c923f 0x6c40cb87f09243 0x249630e863e9247) (w 0x1eec493c3251235 0x1d342f049298f4a 0x15fc309474d8d0e 0x24b6333854a9257)) (q (w 0x18fa497c19f0a4a 0x24c632f861d065a 0x15fc499c65d0c19 0x228c46488c7126b) (w 0x1d6436649379182 0x11fc29784a29273 0x24f642087e31277 0x2484472866110f5))) (q (q (w 0x250647a86c8927f 0x1c7a4a1c3670589 0x247c365471f8e42 0xa644a3c371128b) (w 0x252e49d88ba9293 0x253633f86cb053d 0x12424a7c3cf0949 0x187431e49518766)) (q (w 0x25561e884a692a7 0x14744aa49578a5e 0x256e32f892492b3 0xa8a4aec8f50dc5) (w 0xdc42e786e71272 0x3043e149499292 0x258613f829e92bf 0xa6615185cf0531))))) (q (q (q (q (w 0xa8e39787730e7d 0x1a824b1c52f094d 0x23bc2e446838d06 0x1b0438c87068d43) (w 0x624b2c20f07fa 0xf4400c4967816a 0x65c1ad839692d3 0x83c33e86c292d7)) (q (w 0x1b2c3b487548d87 0x25be1ad816492db 0x156a4b8c2930589 0xcbc31f49738bba) (w 0x25d63108222865f 0x257a482c52f1209 0x13fc207495f8176 0x106c1fc497789da))) (q (q (w 0x8a4111497987ee 0x25f63b486ca92f7 0x226e418889b0031 0xcba4bfc3d10949) (w 0x88a4c0c5010c3a 0x25141bd435f86be 0x210c0d888389307 0x25a61d38968930b)) (q (w 0x261e45881b110dd 0x1d5a4c4c5990c85 0x262e37387578eb2 0x1dcc397498d8c12) (w 0xb1a4c8c725131f 0x187c26b49938bd6 0x1b06360820e932b 0x153a4cbc4f312b5)))) (q (q (q (w 0xcba4ccc1990a4a 0x108c207432f89f6 0x153c2a88447098a 0x122409684d69337) (w 0x67c292896e825b 0x1f843f580188913 0x3bc07980e90fd7 0x221448387ee92df)) (q (w 0x2012483c96f1032 0x25be0e281c7058e 0x26761ea83cb1141 0x22ba4cfc95d06e9) (w 0xad42e886310cba 0x1a1c34086d50ed6 0xc1414e86c90d9a 0x1994436468184fe))) (q (q (w 0x22942fc86810d9b 0x1f34248883f09b2 0x64062802b0192 0x3341608857013a) (w 0x11fc0ef81c50946 0x1daa340c60d0c26 0x18c414e89399272 0x26862fb84e10622)) (q (w 0xac247ec97711f9 0x1b5443687ed0682 0x1b2434386650a5e 0x9fc4d0829d0ba2) (w 0x1d643b549778622 0x269649c86309347 0x17b40e986170532 0xc444bb88570576)))))) (q (q (q (q (q (w 0x259a4bbc5f503be 0x25dc41f89678192 0x103c27e88af114a 0x183430984d9098a) (w 0x22ac23f88fd0f9a 0x13844bb49a7838a 0x9ac4c1829892ef 0x26ae18289a983a6)) (q (w 0x25dc457866b10da 0x6405a883f114a 0x5f44d384910056 0x183434088fd0f9a) (w 0x22ac1ee847f0c26 0x15bc02081c5074e 0x199443746818ae2 0x19ac43749779352))) (q (q (w 0x269e1888305117a 0x21044d389771165 0x7144b3817d0c1a 0x120c062801892ef) (w 0x25dc3e789a791fa 0x267434083cf1172 0x1040e283a70972 0x2bc00c46818ade)) (q (w 0x26761d38977817e 0x26724d6c26b06f5 0x1eb44cec041038a 0xdea4d7c3cf0d02) (w 0x60429c49b182ce 0x26d63a085c89367 0x19fc22e826b0b36 0x17e4183829b0d96)))) (q (q (q (w 0x197445e88b303a6 0x2164437884104fe 0x183416b82df05ba 0x26de45087ad0c26) (w 0x26b24dcc4d90c61 0x26f633f89bb8dca 0x624dfc5e50cb5 0x17b24e0c0f90192)) (q (w 0x271632389c3854a 0xd04473895d055d 0x271c4e0879a938f 0x1e64251830b019a) (w 0x1eec23f88fd138a 0x874156836d05c2 0x14bc4df89049383 0xe9c4bb89c0937f))) (q (q (w 0x26f64de87669383 0x60c18584e10c62 0x128c08a87bb0f32 0x11fc47e85ed0c8e) (w 0x270413e85cf0bb2 0xe9c15681f9043a 0x270602081df038a 0x27163d082d10f45)) (q (w 0x271416b82dd106d 0x271e0e28976938b 0x128c4e4c6470bd9 0x271c3d182c10576) (w 0x1041d389c108fe 0x18e631c85ec9383 0x8124e0c65d1381 0x19fc35889c784d6))))) (q (q (q (q (w 0x184a4e5c29b0d96 0x25dc3d249c19382 0xe9c4e08665038a 0x26bc4db83d50082) (w 0x1a062b785710d02 0xdd448fc91f0ecd 0x15bc340860c92ef 0x1b2c3b486b08d03)) (q (w 0x26de0e989ca935f 0x18ba4e0c26f06f5 0x1d6437349cb8b36 0x1a1438949cd8d66) (w 0x184a4e7c6dd0932 0xdb44ce856f05c2 0x74c3d849d1852e 0x27564db87b093a7))) (q (q (w 0x1e624ebc5f90f61 0x269e3db8305134e 0x1ec44ecc1831351 0x1e624edc0c50f32) (w 0x276c00c49dd818a 0x18942f649db8906 0xaec11189a713b6 0x7141d389d103e6)) (q (w 0x15bc30985710082 0x26743d583cb0f6e 0x269e34084af0956 0x274624086230bd9) (w 0x13f414c89a50f75 0x17644ed849109b2 0x275c1d989d313aa 0x7e415d89d1081e)))) (q (q (q (w 0x1edc30981df038a 0x16a420742bb8422 0x14042f284810c82 0xc143dd879911fa) (w 0x269c15d82f9060e 0x15bc02081c5074e 0x1eac1e587b70ae2 0x1a0425784ab133a)) (q (w 0xaec4b387a08577 0x267402081c5074e 0xa6a15dc681095e 0x17dc18884e1134a) (w 0xaec33287a48797 0x1a04257860d133a 0x141432d42bb8ade 0x1a0619c865a8ae3))) (q (q (w 0x128c015809d0031 0x11fc26484cf0922 0x23f60bc879a899f 0x194a4b3c4d90921) (w 0x13c3ba499d8c3a 0x1af43a88674934b 0xcb411149a7800a 0x1ace3ac86b293a3)) (q (w 0xc744e849d58e86 0x19fc3b38630863b 0x275e3b3862e93a3 0xac24edc5d70ab1) (w 0xcc411149df84fe 0x74c2ad431f863e 0x19ee33e867a93c3 0x81233ec7210e21))))))) (q (q (q (q (q (q (w 0xa44111471183a6 0x25de4bb86308523 0x278e14e894506e9 0x24024f2c59b1165) (w 0x9ac1bc49018c0a 0x1896312822293cf 0xdec4f4c91f0c5d 0x18ba4f5c3070bee)) (q (w 0x19fc4eb49ed8b46 0x1a6e342869a93af 0x27be135859b13d5 0x19d633b86750009) (w 0x229233bc12902c1 0x1b0c39e49f18b36 0x27d602887cc93e7 0x7140f982910589))) (q (q (w 0x27de14582aa8523 0x1b7235bc6850d6d 0x1a1436946dd8d0a 0x269e4d3820e93f3) (w 0xac235ec6bd041d 0x175c2ab49fb8bba 0xc5e18b822293fb 0x1d124ffc91f0c6d)) (q (w 0x1c7638e87458e8e 0x135a500c65d11a5 0x280e31185290256 0x1ac2502c26b0e21) (w 0x1a143a54a078e4e 0xa52342c6ed0b92 0x11843c440a7814e 0xb444fb4a0988ba)))) (q (q (q (w 0x283616884cc9417 0x283e0c4817d0f8d 0x19c633986710009 0x812339c1d311a5) (w 0x1d1c35a4a118d62 0x284e1aa86548d6b 0x15c2312c5970c49 0x1d6434a45718c2e)) (q (w 0x18141a082b68d2b 0x285e30e8654942b 0xabe15b85d5055d 0xade43782d510b1) (w 0xad250cc0d70fc9 0xb443094a1b84fe 0x287e13589ea943b 0x1a02510c3670cb5))) (q (q (w 0x1b5415a4a238c2e 0x176431846878d0e 0x1d9c512c29d0dab 0x278a33fc67f0d96) (w 0x1d9e13e86cb8672 0x2112513c9a911a5 0x1b445124a298bea 0x184a512c5f70ede)) (q (w 0x1dcc3574a2b85ae 0x28be1348796945b 0x18b2518c34113bd 0x11fc2514a338b36) (w 0xbdc17a85ec946b 0x28e618887c6946f 0xc5a51dc2dd0c25 0x7140fc43178642))))) (q (q (q (q (w 0xc864a0829c83f3 0x28f61bc895d055d 0x228a51fc6b70409 0xdea520c8b10966) (w 0x155a521c30b02f6 0x17742ac4a458ba6 0x1ca4524c29f148f 0x1dac37787590da6)) (q (w 0xb7c30946d38ee2 0x179c11482aa9497 0xfd2114c22f0c7a 0x4944b24a4d88e2) (w 0x19bc3084a4f8246 0x294e115827694a3 0x12824d1c9a30e51 0xa45054a558a36))) (q (q (w 0x121428a84a094af 0x296e24384a494b3 0x3ec44d4a5d81f6 0x144026878894bf) (w 0xc6419382228f13 0x298e292865694c3 0x85414681db0555 0xfc02082c694cb)) (q (w 0x17143ac874294cf 0x9440fe47338e66 0x17ac4c982c514d3 0x1cce399856294d7) (w 0x29a2536c0350239 0x129416382c514ce 0x23bc2e24a6981ea 0xe641a88a6094df)))) (q (q (q (w 0x11ac2a84a71872e 0x1ca253ac4f714e7 0x268c2ac47298eb2 0x17d42d381cf0c6a) (w 0x29de09281388eb3 0x1cd253cc5990c79 0x54409c47358e8e 0x29ee28f854e82a3)) (q (w 0x25ba3acc3130eb1 0x29a65348a7d81ea 0x194a397ca2d0e5d 0x15bc1634a2d8b5a) (w 0x1d1c395456f894a 0x29fe012811c8e57 0xb0a124c249072d 0xd2c11141f383e6))) (q (q (w 0x2a0e1aa82c29503 0x238a542c3ad0ab5 0x92c4bd4a878c7a 0x18b448585c892f7) (w 0x2a2e20f85509513 0x129a33dc67b0009 0x14742534a8d8a2a 0xd4412482c2951f)) (q (w 0x2a460fb82c68493 0x25a549c26d0f29 0xd941af4a9580f2 0x2a5e10d833486bf) (w 0xb0a54cc5ad0ca9 0x18741b2865504aa 0x133412882c69537 0x154c2b142518516)))))) (q (q (q (q (q (w 0x2a7e28e84a2953b 0x1bb2550c26d0f05 0x117c2e446ed8dde 0x2a962a985649547) (w 0x1dd2553c601077a 0xd542664aa984da 0xa2c54d831c899b 0x2ab613687969557)) (q (w 0x2abe01a803b011d 0x422558c4b31159 0xb0a084c10b001e 0x117c3ba410b807a) (w 0x29f61568a7c9567 0x88a55ac24f0c49 0xcda55bc3290636 0x293219bc2110436))) (q (q (w 0x93c50b4ab98776 0x179c32a4abb956e 0xd541cb8249049e 0xe4c52983968493) (w 0x8e2124c3550492 0x2af62cc81cb00ce 0xdde2cd89ff06ed 0x1f12354c6ef0d51)) (q (w 0x250a55fc8670616 0x195a4a1c28b01da 0x1896312822306c2 0xa520fdc1c503f5) (w 0xe9c1f14295838e 0x16f62c985bc87c7 0x15521efc3a707bd 0xe9c1ee45558756)))) (q (q (q (w 0xee61d283b887bb 0xf820fec1c503f9 0x16442d543e1874e 0x76e0e181da8b57) (w 0x29a0eec1c303b9 0xb3426640a785ea 0x1336167894285eb 0x7ba4a1c1c312f5)) (q (w 0x70c0ec41ef837a 0xf161cf83c483b3 0xec21e3c39f078d 0x162c2d943b1873a) (w 0x25ee2f989608b67 0x27824abc0ff12ad 0x38450a4ac18bf2 0x8a61968228942b))) (q (q (w 0x1b4a4cdc3a51335 0x87c53246d38bf2 0x133e20584ce94cb 0x2aea1bbc5f506ed) (w 0xab4534438b8716 0x1633c800494d3 0x83a04dc68f0135 0x1aec10746798d72)) (q (w 0x83e35f820e8d1f 0x89a35cc6c5044d 0x1c0c1fe42278d8e 0x1afe38283fc8d77) (w 0xff2362c70707f9 0x1c5c26143fd8e12 0x17863a785e08987 0x26a352c7730d49))))) (q (q (q (q (w 0x1da435c409b8ee6 0x17863b485e08d73 0x1a62346c7470d19 0x1c8435346998e42) (w 0x130e39084c28d4f 0x89a351c6ef0d45 0x1d8437b42278dde 0x19e63b086788d8f)) (q (w 0x1a3a35dc7610d75 0x1d8c35f468f8ec6 0x1ab63a886ac8d7f 0x1bca107c73b041d) (w 0x1c6437c46ef8e32 0x1bde38c870a8de7 0x1b12002c7190009 0x225c00c46c58e32))) (q (q (w 0x101620280188df3 0x621d4c3a90031 0x203400c43a5874a 0x1c1644a80188e07) (w 0x621cdc39b0031 0xeac00c43a7874e 0x100620080188757 0x62205c40b0031)) (q (w 0x220400c4707911a 0x1c2e43580188e13 0x6238bc89f0031 0x215400c4719910a) (w 0x1cee44880188e43 0x623a3c7a90031 0x20f400c474f9112 0x1d863c380188ea3)))) (q (q (q (w 0x103a00cc7cb0031 0x20442074017802e 0x36006840e8ec7 0x1d8a009c013081d) (w 0x20b437c440f905a 0x15560e485548df3 0x1c0a053c1c7014d 0x20ac38247038372)) (q (w 0xe6e407839a8e0b 0x1c1a1d5c1c90755 0x205438447079042 0x1c2e404870a8e13) (w 0x1c6238bc8350e2d 0x201439047199032 0x1cee412873a8e43 0x1d3a3a3c79f0e8d))) (q (q (w 0x20043a8474f903a 0x1d863be87608ea3 0xb2200cc7c10031 0x17e44db42918522) (w 0xdfe1bf838a8ec7 0xdea1c5c1d31491 0x25741b84769931a 0x15723b9c3411202)) (q (w 0x25cc14d477d83a6 0xc1c3ee478783a6 0xa044d347a9860a 0xa740e887cb8506) (w 0x1c9c3c348058532 0x226a3c3c5f912fa 0x237c0068013002e 0x20463938558901b)))))))) (q (q (q (q (q (q (q (w 0x27bc1bd85d70dca 0x20b62fc81d30b36 0x20f607880e70749 0x215607880e71135) (w 0x1ca4435ca470535 0x18bc3b8876b13f2 0x22062fb81d30b36 0x22161a080e10565)) (q (w 0xaca444c5f51395 0x1484009488d8dba 0x8d431f48918a2e 0xa7244bc5ab112b) (w 0x227e13f860912da 0xdd24b6c35f0589 0xc143b449739316 0x25ce4b986089317))) (q (q (w 0x26de137859b1545 0x267432b825706d5 0x144436249cb8c3a 0x263447349ef8a26) (w 0xc1c18587c2931b 0x225e44b863a948f 0x29262f785f111a5 0x2a8e3f6834110ad)) (q (w 0x2aee2f885f31089 0x2b0e2488425112d 0x2b1e4818ac58c3a 0x48404d4ac989e6) (w 0x1dce18287728137 0xd0413f83211201 0x3c407387508643 0x27564ea85c89597)))) (q (q (q (w 0x2b360268461041a 0x195c32c822b1569 0x14bc1ad83970726 0x2b361368acc956b) (w 0x2b3e367872b0ab1 0x220414d8ad18bae 0x2b4e2cd81d30bf2 0x2adc1bf8359072d)) (q (w 0x260e4c1829a86ff 0xe4c13882731501 0xd441cb4a818732 0x2b565408ab704e2) (w 0xe4a56bc46d0131 0xc1c416437f86fe 0x2b660c4882d84d6 0x220644085d915a5))) (q (q (w 0xaaa569c2f906f5 0x29941468adb8052 0x8a4125822314cb 0xec2114c3990726) (w 0x1aec0ea8add8de2 0x117422a85590aae 0x17242eb861909be 0x23dc3a288890c6e)) (q (w 0xdec37286e90e4e 0x2b7e135859b0bea 0x23dc2ac85d70c59 0x16aa570c5f50e4e) (w 0x62456f4ae38466 0x18fc117897495cb 0x7a44d349758c86 0x187432b49a783c6))))) (q (q (q (q (w 0x8a6192822895cf 0xaac014823303b5 0xa6321863f0bce 0x2ba613982710445) (w 0xff2575c0d10ce9 0x2a72576c45508b2 0x162c2e24aef83ce 0x6ec1024af18b12)) (q (w 0x15c44d4af3837a 0x237c574879495eb 0x29945744af79062 0x69c3e24af9871a) (w 0x11c33d4afb8f02 0x3441594afd8096 0x784361867b050a 0x82c0ea81cf03ca))) (q (q (w 0xa1c1594aff841a 0x2bf457f40d181a2 0xd4c16240d181a2 0x1fec14582cd0202) (w 0x14bc573435390ca 0x16aa57fc7f315fb 0xd6c5734b018852 0x1c2a581c6610a5e)) (q (w 0x79c2b24b058192 0xe6a584c553160f 0xfd2585c0b50192 0x10a431f4b0d879a) (w 0x2c461e488f0961f 0x25a2589c4fd12a1 0x135c250809f0192 0x2c4c40684eb0a4e)))) (q (q (q (w 0x187423f88311622 0x12ec45d84b9115a 0x4c00b870a962b 0x79415a4b17801a) (w 0x1ac02e80989633 0x2c763308ae69637 0x207a54ac0571529 0x6ec0e08b1f8ab2)) (q (w 0x36606c8aea9643 0x17b249dc1011275 0x3fc4aa4aeb851e 0xedc05a889b12ab) (w 0x54a591c47f0922 0x166c2ab4b258d52 0xe8c445889d164f 0x1b7c18a4b29873a))) (q (q (w 0x1b7e1748679062b 0x1b7a595c355071d 0x1b7e31b862d0b1e 0x1f1a596c3390729) (w 0x3fc4bf4b2f818e 0x2cce29684a69663 0xc0459ac61b0c61 0x2c6c54a889a8603)) (q (w 0x11b4276880c952b 0x2c454a8b2308ce 0x2cde06387da9647 0x2cda59cc4bb02fa) (w 0x2bac44d4b3b89c2 0x12841e783d10aaa 0x1b0c57685390a0a 0x18b418086170c32)))))) (q (q (q (q (q (w 0x226446f88dd105e 0x2bae46885f50b36 0x252c4ab80f91135 0x252e45d80c90ff6) (w 0x3241e880b51135 0x11fc28284a0967b 0x1140894b3f9176 0x33440683b307ea)) (q (w 0x2c4425084a50a4e 0x2cfc29c8b4188a6 0x2bac3b8869b167a 0x9741318b371672) (w 0x2cec25c88ad0192 0x22ec23f8b1511ca 0x13142814aeb8976 0xec424884110942))) (q (q (w 0x19e42ab86f1075a 0x18b418081d50bae 0x1c9c47b8ae1167a 0x2cdc09b8aeb0e36) (w 0x11fc59d84b9115a 0x20bc29a825d04c6 0x17d42cd88bb11ba 0x2c5425d88e511a2)) (q (w 0x73c0f086de8603 0x14435b8ae10416 0x1714456874b0e82 0x196c57c85ad1646) (w 0x185c1ad852f0cae 0x20bc41882970c5a 0x23442fa859b11be 0xc8e3ed887b0646)))) (q (q (q (w 0x17244a5845d1159 0xd4c191876d0e8a 0x61c43d87fb0f2a 0x59c0be818902e6) (w 0xc04472859b1176 0x61e25d8b1511a2 0x17442d881e30e65 0x2cfc29c43238bae)) (q (w 0x17243a4871f167a 0x2d457a43539176 0x149c40683b307ea 0xc8c46c83cf0942) (w 0x118457687950d86 0x226446e882f08a6 0xd4c23f8b110192 0xba406387db0626))) (q (q (w 0x22ec31b862d0c32 0x297a174c5f50b36 0x2d042e443238206 0x1db434d8745167a) (w 0x12e445682e90ee2 0x166c45d847f030e 0x2c5425d88e511a2 0x12ec4728b3b0602)) (q (w 0x19844a94187962a 0xc061e784a085d3 0x15621a9c36715cd 0xbf459a46df8b1a) (w 0x104c4fe862c9297 0x1cac3ad4a5f8b4a 0x2bd629787fc95d7 0xac257cc4130761))))) (q (q (q (q (w 0x154c2ab4b158672 0x2cde02882089647 0x2a9259cc52f0fc9 0x162436f4aa58bf6) (w 0x27f64fe862e8dbf 0x3400b80130e0d 0x754025820c9677 0x2cfe2fd8a9c967b)) (q (w 0x1c5a5a0c0c70f89 0x1ad41054b438192 0x21e458b4b458d2e 0x2d1e06a82b4962f) (w 0xfd25a4c7350eb5 0x5c1d34b4b80ae 0x340098718969b 0x2a525a7c8b9002e))) (q (q (w 0x1b841a44a95831e 0xde44e6820a8693 0xf4408184a48dc3 0x2d463018aee939b) (w 0x18d25a9c72f0415 0x8225aac5590bae 0x268c2ab4b5783ce 0x1694209862d1347)) (q (w 0x10e42b24b598bea 0x79c301855315de 0xc0623f830096b7 0x15925aec6fb0789) (w 0xbbc5324b5f8e62 0x27dc52b81da85df 0xfc08241db85a2 0x2d44fbc4a30942)))) (q (q (q (w 0x341dc4a6588fe 0x2d8e009872096c3 0x25da5b2c6dd0e71 0xdd24bbc4e10616) (w 0x14bc55149e993d2 0x2d9e29787ec9547 0x2da61a0852f0fe5 0x15925b5c52f0fd1)) (q (w 0x154c30181e716a6 0x2db634c811296a7 0x19744a94b6f8db6 0x40c064870896e3) (w 0x184c05a85830ade 0x2dce168828b08fe 0x17225bac65d15cd 0x10fc2394b778b36))) (q (q (w 0x3fc06483a696f3 0x4342518a650942 0x299623f80b5102a 0x167c2e14b7b96e6) (w 0xff43608aed087a 0x48420880050cf6 0x4c12281250246 0x1c240aa8153055e)) (q (w 0x1a9447a874513ea 0x1b8c37480c70192 0x2d9c293852b06f2 0x22a440988a51546) (w 0x215c05a887f1156 0x11c0878b7b0a0a 0x2dcc436826b0096 0x1a54089410f8972))))))) (q (q (q (q (q (q (w 0x2d9c1bc80d50dce 0x43c53288571546 0x12e44368b7304d6 0x165c329410f830e) (w 0x71c0e182aa8247 0x48e2c98122848b 0x61c4fac2db0c21 0x61c0878a658cca)) (q (w 0x2a8e3328610821f 0x625b3c0c7141d 0xf6c5b9c0c70192 0x3fc3de4b7b816a) (w 0x12945bec0c716e6 0x184c05a858316f6 0x61c5b382db08fe 0x43e087817302fa))) (q (q (w 0x2d361e483d11699 0x2c1a5bdc0c70f79 0x1cc42a98b7f8c06 0x2e0e1858ae49703) (w 0x2dec5c1865d0ff9 0x1f9c3f987e90fee 0x11544f985b2970b 0x17242e281e703c2)) (q (w 0x1ba447a8745055e 0xbf418483790dc6 0x1efc572826b0b36 0xd0406387d70f92) (w 0x31c3ee47d781aa 0x1f5c06387d293e7 0x19745a08b2f13e6 0x61c5c282d113e7)))) (q (q (q (w 0x1b8c47a82b2970f 0x214c4308b829713 0x2e2e428885d10ce 0xc045c6c64b0af5) (w 0x2e0c4654b8f879e 0x2e3c46d888f11aa 0x23d415781df03ce 0xd0413583790dc6)) (q (w 0x17b25c8c0d50cba 0x10441478017099e 0x25942aa803f074e 0x143c1808a350942) (w 0x11fc06485050a12 0x2e4e05a83a6899f 0xecc1fd83f300ae 0x114c57684c1162e))) (q (q (w 0x202443b88690192 0x17642e88b468983 0x23dc570862d03fe 0x14e4391871b0dba) (w 0x98c36184cf0982 0x202443b8869100e 0x21cc2cd85f510f2 0x2e025cac347068a)) (q (w 0x73c43a83bb15c2 0x141426783010942 0x21a4403887308fe 0xd1443c880910ee) (w 0x2e3c43a44cf868e 0x14e25c0c1df03ce 0x284238ec5c90e3a 0x130436181cf15c2))))) (q (q (q (q (w 0xd1c5ca84cf0e3a 0x166c43b8807068a 0x15c1fb44c190e6 0xeb405a8b0507a2) (w 0x23dc31685d70aae 0x130415786d70e4e 0x13842fa859b1702 0x2e44439878310fa)) (q (w 0x19745888b8b01aa 0x2e14168847f0c16 0x13060c3810f170e 0x1c5c3838b8316f9) (w 0x3e41cd87050e16 0x133e0a78a350192 0xdea508c6190c59 0xc242d189ff93fe))) (q (q (w 0x138418589fe96fb 0x133a5c0c5f50b36 0x2e1629789570cba 0x13062608187021e) (w 0x2dca5c3c05707f1 0x9540fc4b8f816a 0x27ca5cac5790aea 0x2e5e0c3865d1716)) (q (w 0x1f92031c03300c5 0x61c1688b97972e 0x27ce4f98b7a9733 0x2e6e1fc897908ed) (w 0x2e443f98b530fe9 0xf3c1dd804d04d2 0x2e761368b529723 0xf3c5c8887310ea)))) (q (q (q (w 0x2e6a5c8c04d0776 0x27cc5c884a500c6 0x22429a810d1622 0x1552031c0c908fe) (w 0xb440314b918b2a 0x61c0878b990c16 0x61c0878b850982 0x12841d589c880c7)) (q (w 0x1c145c144c194ba 0x2c1438389c98736 0x273405a8b731686 0x19745cb80c908fe) (w 0x61c5c2810f030e 0x79c51e4b05821e 0x236c5b9c3411687 0x23d41574b978ffa))) (q (q (w 0x232c5b486e303ce 0x2e5c1858b8106f6 0x10025b4c65d04d6 0x2d423683b31696) (w 0x2da44048783162e 0x12842528527019a 0x2c4406486130afe 0x272438b4b4b88fe)) (q (w 0xf4405a870b0e0e 0x32432e89f31696 0x1c724e4c2ad170a 0x166c2708b4b88c2) (w 0x3345b4887310fa 0x9b425084a50a0a 0x2e0438b4b698cba 0xf4405a870b0e0e)))))) (q (q (q (q (q (w 0x15fc32e89f316d2 0xab45c280c908fe 0x184c58289c904da 0x18e087818700c6) (w 0xab424e896f14d5 0x13ac1478b62893b 0x187458988970bda 0x3244318b411716)) (q (w 0x2dea4e4c47f1622 0x1f5e1358b810fae 0x27ce3fe80d5172d 0x2e44308861d1385) (w 0x2dca4e1c60d0afe 0x1f5c3f988cb01aa 0x1f5e2bf826b13e6 0x133e2978957099d))) (q (q (w 0xfd405a80570e15 0x149c58b83b308da 0x11fc58880c90942 0x3241e88b9293e7) (w 0x1e0c1368b4a94d7 0x29ac25089f30a0a 0x21f4597859b09c2 0x11fc3eb88731012)) (q (w 0x11fc4e489c3099e 0x15fc5c8861105a2 0x95c2de44cf8c1a 0x270e5878b708faf) (w 0xfd24e4c03307e9 0x18c26749f388da 0x29e2031c10f030e 0x7fc2e2410f85f2)))) (q (q (q (w 0x133e3a28559153a 0x29e61e88103094d 0x2a8a582c4870751 0x61c0318b2f85b6) (w 0x18c5978b6680c7 0x2aac0ed4063830e 0x12e44504b4185a2 0x7ca5b1c0631697)) (q (w 0x31c3e741f386c6 0x22f445b88831706 0xd8e031886f1166 0x2d0431e82331415) (w 0xb4432e861d1556 0x206445c83631683 0x2d9e0c3806310b2 0x2da61b18933030d))) (q (q (w 0x16643768ad316e1 0x2b4e57787330e72 0x79c301855304d6 0x15940688b5c96f7) (w 0x11c47a898f0d66 0xde437086e30dce 0x16b42d78a170672 0x154c135865d16f6)) (q (w 0x15fc45a81e70c06 0xf945b3836316d2 0x61c437818916c6 0x22cc45b8883102e) (w 0x3543f740d180c6 0x61c53280d086c7 0x61e1b5865a81a3 0x17d41d785a50aad))))) (q (q (q (q (w 0x12ec25c88ac8b4b 0x2d7621283b894cb 0x552018c0310789 0xac20aac0d50682) (w 0x2d8e301833f03d6 0xdea5b3c1ed0569 0x149c250426584ca 0x3541a082ae96d3)) (q (w 0x2e06183862e96f7 0x15b45c1c44907bd 0x27400683a6970b 0xfc24884f109ca) (w 0x111c24f83dc9717 0x1c7c3ae4b97807e 0x2e6e232854e9733 0x16f432a4b9f8a46))) (q (q (w 0x2e8e33486109743 0x18425d2c8f71111 0x111c1f14ba78cc6 0xdfe1aa837e9753) (w 0xf7a5d5cb850ca5 0x268c31b4bad806e 0x268e2fc83070b36 0x1045d7c64d0591)) (q (w 0x2ec623f84a50946 0xdfa5d9c0f50945 0x15cc0fe437f8cc2 0x285a2b9c04104aa) (w 0x19ac3084bb58cc2 0x3d44c984a4976f 0x11242b685bc9327 0x2eee23085c89773)))) (q (q (q (w 0x4725dec44707bd 0x1540ca8bbf81d6 0x15d415d85769783 0x2f1623f84a49787) (w 0x42e145810b1419 0x187432e8aab0c7d 0x2f2601e81fc978f 0x2f2e19585011235)) (q (w 0x2c9a5e6c22f0721 0xe3a593c5530bea 0x195a0cdc19b15d2 0x13cc3214bcf8cca) (w 0x2b560d98ad497a3 0x15625e9c1031789 0x27244844bd58aa6 0x123c278801308ca))) (q (q (w 0xac25ebc3d109ca 0x22025ecc1bd037e 0x19bc2a54bdb860e 0x2f7e015849097bb) (w 0xe6a5f0c6630a8d 0x134c5ef8be3813e 0x4642a54be58996 0x196412c816497cf)) (q (w 0x2f8e05f8be297d3 0x155a5f5c7251651 0x17c45f6c60915d6 0x222c5f7c3a3073a) (w 0x166c5f74bf18b32 0x17fc5f9c88b17df 0x19025fbc89917eb 0x2c943894bf197e2))))))))) (q (q (q (q (q (q (q (q (w 0x2fe623f8904964b 0x4c25fdcbf31139 0x12625fec1a50332 0x2c961d0839f164a) (w 0x22725ffc26f06f1 0x148432c4bf797ee 0x5c006839a9803 0x2fee2798bfa9807)) (q (w 0x2782602c4f31139 0x17cc4f0c3a3073a 0x30263aa8608980f 0x222c605cc070e4e) (w 0xe8c1cf8b06981b 0x303e25d8886960f 0x1902608c7271651 0x17fc6054c138a02))) (q (q (w 0x20ec60ac5f310a6 0xe6a60bc88b1616 0x214a60cc09f018a 0x22343894bf597ea) (w 0x306e25a8882911b 0x1e9a60ec9f90539 0x14c40064c1f8976 0x86c17686251386)) (q (w 0x203c0998131042a 0x306430e865d1126 0x12ac43f4c218736 0x30962bf888e9847) (w 0x298a51fca3f0e59 0x309e334861d06d2 0x305c44c8be51841 0x30a6234854e9843)))) (q (q (q (w 0xa7c615c9f90e59 0x128c22384a4985b 0xa7434f8138985f 0x30c616f86108d3f) (w 0x832619c57f0c19 0x27c6104c358d62 0x17dc188869e9843 0x2c2c41d469f84fe)) (q (w 0x2274270811f0d3e 0x1a7e3e4888702fa 0x1a7e34f8be30f4d 0xa6a5f1c2df1545) (w 0xa5c1704c379856 0x30ee583888e9873 0x21fa61ec3d511e1 0x306434f4c3f8972))) (q (q (w 0x2c1a34fcc2110a6 0x2e241ba4c198c06 0xbdc17886569883 0x240430289ce9887) (w 0x1fa4441834101c2 0xe841cf85250a3a 0x220444549cf8a0a 0xb7441d8c45860e)) (q (w 0x308434f889d174e 0x2ca2623cc171132 0x30c2624c88b0bea 0x311c4348c4b8cde) (w 0x311e34f8c171132 0x1522626c6ed0e59 0x18b40b3845309b2 0x1d043b683790b92))))) (q (q (q (q (w 0x1cb4393872b0dda 0x222c2fa859b1652 0x36c24c4c4f913a 0x1832628c3a1073e) (w 0x26445834c538cc6 0x15fc4478c559652 0x315e30284b310fe 0x1d342b086171459)) (q (w 0xe8c1d0839f131e 0x220c28e860317d6 0x9fc44e85f718ae 0x214c3d386631076) (w 0x4cc27a8bde945b 0x11fc54f80a50736 0x27840e98c2c814b 0x147462180a497d7))) (q (q (w 0x304439840a58cc6 0x21fa608c89d0bea 0x30ec616c57f0966 0x29444186051822) (w 0x1e9c44586630c1a 0x2264610869f188e 0x2964298be5182e 0x160a34fc19d0a9d)) (q (w 0x11fc2504be58abe 0x2f9444783db1823 0x4d25f2c51d07ca 0xf444ab84a1090a) (w 0x2f9443f4957801e 0x198c28e8c4312ae 0xfc2514957814a 0x28dc09a4be58942)))) (q (q (q (w 0x3c2bf8b310aaa 0x31222aacbe509a2 0x30fa598c6ff0e4e 0x255c443847f0aaa) (w 0x28da2aac0a51126 0xf6c05d81331722 0x11fc5f284a509a2 0x3c2aa87a701e6)) (q (w 0x10942d54555814a 0x3fc1eb84a692af 0x13ec27b81310026 0x5e41bc43d7801e) (w 0x11fc5f24a378682 0x54c35386da982f 0x3545bd81710682 0x306460e87388d4f))) (q (q (w 0x20ec13f85f7060e 0x1a9c5b546db9476 0x14140f386db0f4e 0x1832353cc17023e) (w 0x18a42ab46db8cca 0x1a9c36d88688c53 0x1a9c499889c8d4f 0x1a9e2aa80a510a6)) (q (w 0x129c22084850025 0xf41fc8979094a 0xf45c64b6b806a 0x18345c6c4a517ca) (w 0x183260ec5e907b6 0x15d401e84a70c96 0x223c1ed8c1d0af2 0x155605285550d4e)))))) (q (q (q (q (q (w 0x152a353c03d0949 0x4bc2658c1d834a 0x313a610c109026a 0x185c19c886904de) (w 0x194c32c84890f0a 0x4c2da808508d2 0x152c2a784fb09f2 0x3c44981330326)) (q (w 0x152a244c6631886 0x1354265865702ae 0xdaa244c6630912 0x195c2a585b70356) (w 0x4bc26a84cb0ca6 0x3c6218489026a 0x21a2244c663014a 0x59c0d58b250682))) (q (q (w 0x54a592c0e10c0a 0xe5261fc34102ea 0x1e1461f886904ee 0x1aa4592855108de) (w 0xbb417884990e26 0x13e407082150436 0x22443f481350262 0xe7c28284d10a4a)) (q (w 0x3c08f83a11126 0x1832354c6630c0a 0x308407587a7185a 0x198c3548c430912) (w 0x220c052800f10a6 0x11744da44898aaa 0x155c43f872704d6 0x166c1d1839d0afe)))) (q (q (q (w 0x15fc61146a98bea 0x2f6c41d47138c1a 0x12bc3d349b59476 0x227444589b51843) (w 0x221c2aa8883136b 0x197433288690912 0x30b4354888a985b 0x199432e8869113a)) (q (w 0x220c3898489110e 0x122624488870aaa 0xb74389c4b30f4d 0x30fe0c9854a985b) (w 0x3c5fe80eb02c9 0x148c04282f10e26 0x13d400981310266 0x3c44984cb09e2))) (q (q (w 0x14942a54c43910e 0x12cc3d38199188f 0xbdc1788ba0989f 0x134422081350436) (w 0xbde007854b0aa2 0x100c26884750a8d 0x2e865fe81af080e 0x14142688b250261)) (q (w 0x1c4a592c7e9023e 0x310c62782f71742 0x221c00783e50cc6 0x1f5c32b47139106) (w 0x4c26a87d78ca6 0x2c942a3846b08ca 0x221c007889305ee 0xbde441871310fe))))) (q (q (q (q (w 0x4c23288910a9d 0x132c09884f90282 0x221c007889305ee 0x221c331871310fe) (w 0x55c5cf87d68283 0x55e292861d16ea 0x227444585f518a9 0x504331815705ef)) (q (w 0x294443871310fe 0x214c2aa88830c0a 0x30820a0c489111e 0x281441d415785be) (w 0x55c16e871390d2 0x304389415783ce 0x164075815706ae 0x1ce435b84af0f4e))) (q (q (w 0x29444581e7160e 0x214c2aa88830c0a 0x55e0a08489111e 0x12643878735160d) (w 0x3841cf83a10a1a 0x220c0ab87e90c0a 0x122444788530aaa 0x15544418c230282)) (q (w 0x17dc14e41418282 0x12b444c415784fe 0x4a2aac1410913 0x307c44c47139622) (w 0x11fc5894b258282 0x188426a81329743 0xf4425b887e89ab 0x2c94079847f094a)))) (q (q (q (w 0x226405285551106 0x12d43d345558282 0x8d419980c1164b 0x135431f863b05da) (w 0x3c32f836d09e6 0x221c0a08899014a 0x67c2a54bfd8aaa 0xbb4099812f09a2)) (q (w 0x2ff4434866d0c7e 0x13542aa888709e6 0x2c9405d80a5001e 0x4c2592c1411132) (w 0xf5a098c4d10a3e 0x4c600781310996 0x135409982ed17e1 0xf5e4498131001e))) (q (q (w 0x224c09882ed12b5 0xf5c2698a9e8263 0x4c409780ff0bfe 0x2d242b0412f801e) (w 0x197c44341318c12 0xf5e2f28be485db 0x13ec2a5813f0c7d 0x220c09783d705da)) (q (w 0x22642aa8887164a 0x147442980a50282 0x2c944418555110e 0x19b40d8854a814b) (w 0x239c4ae8884825f 0x6640d287e90f92 0xbb628f8954827f 0x2fda171c29705c5))))))) (q (q (q (q (q (q (w 0x2964298141014a 0x2a7a0a0c27f0539 0x12c444184cb88fe 0xd040b8837489ab) (w 0x2c9623f894e8aab 0x2fc644980131805 0x18225fbc7530c11 0x2f5c2484b499692)) (q (w 0x224c5858c1b08fe 0x1c4c28a899497af 0x12d45f78883113a 0x2f5c1d9848f091a) (w 0x224c0608b0b0f4e 0x222c42985ff014a 0x1c4c25e887e8e27 0x2c2e06087a68e27))) (q (q (w 0x146c5f847138e26 0x14744414bd78a2a 0x145c31184d697df 0x300e4be829c97fb) (w 0x306e22084430cb1 0x1b5a5fdc5ff17f5 0x2f7c1cd45e18bc2 0x11fc25380f301d2)) (q (w 0x12f425887a71106 0x1104232843f10fe 0x1fa4182898c983f 0x6c40cc87c910d2) (w 0x146c2a48c21834a 0x12f425887a71106 0x2fec60f85f30bfe 0x17cc2ff8c209887)))) (q (q (q (w 0x11fc5884c219076 0x1e9c25a8883189f 0x2fec60f85491842 0x148441d8c4310fe) (w 0x199c0d88a72983f 0x273c28b886917e2 0x12c425a887f0f4e 0x1c4c60f883b17f6)) (q (w 0x18743204c2190a6 0x17cc2ff889f05f2 0x315620d85509887 0x18ea610cc2117dd) (w 0x106c20f84910bca 0x2fc4240899498b3 0x4fa62dcc59132b 0x15243e48869060a))) (q (q (w 0x1e9c23580bb025e 0x17fc25884b510fe 0x310a09fcbfb04fe 0x220c23f8491084a) (w 0x22744ca8bfb027e 0x29460f8c2117ea 0x214c389883b17f6 0x1c4e2788be0827f)) (q (w 0x2e9a4cac5f51115 0x273c4344be185ba 0x20ec33185510362 0x1c4e38984f117c2) (w 0x223662880db1119 0x256a4e7c9cf10a5 0x273c4348ba70712 0x198c27b85470aa2))))) (q (q (q (q (w 0x18324e7c13f1132 0x198c28e888318ae 0x17dc429813f1132 0x273c2788547113a) (w 0x226438987a70cc6 0x2e9a4e7c853027e 0xd044464bf585b6 0x149444187e90c0a)) (q (w 0x14145fa88690a3a 0x30ea446c7130f4e 0x1cd4259887f1866 0x1c4c3d38c510e1e) (w 0x141444685d517de 0xc244f6470f8cc6 0x4fc33188988e27 0x22342788546911b))) (q (q (w 0x214c4e7883b0e1e 0x2ca2387c13f1132 0x1b9439389950c4e 0x3014135830b06f6) (w 0xb6c434817b0a8e 0x1f22446c2dd0f4e 0x2f5c2a3888d09ea 0x15fc43f8c2d1106)) (q (w 0x22364c78c19111e 0x20ec13f85f917d5 0x2264429888b111a 0x2264308870f027e) (w 0x4fc44c860d027e 0x4fc3068898911b 0x1a7e292869e932b 0x1345bd87850fd2)))) (q (q (q (w 0x9ac39c820b0dba 0x1e9c43481e7160e 0x273e30182dd05b6 0xb8451889990fd1) (w 0x27b641d885310d2 0x2d1c30e8a630fd1 0x27b416f87a7145a 0x1ce436e89df0672)) (q (w 0x9fc30181e7160e 0x26545d389cf1076 0x4fc44c888d0d5e 0x41425149cf90a6) (w 0x305c23f80b5033a 0x153c1f5845f0f0a 0x220c3d38bd700a2 0x20ec3088c2d05ba))) (q (q (w 0x15fc43f888b1582 0x1c944ca89cf111e 0xe741cf888d0dfa 0x1c3c09f88990746) (w 0x1c3e09f88990cc6 0x1394052848117f9 0x26562428be4911b 0x30924e7c0af0735)) (q (w 0x15f444742f785ee 0x263c1058c1903be 0xfac38086fd0d6e 0x21fc3c2826d009e) (w 0x11942348443087e 0xe741cf888d17e2 0x2236387845310a6 0x1e140278b3107d5)))))) (q (q (q (q (q (w 0x2fc4232846910fe 0x189c229839d073e 0x17a427284d693db 0x27b4052888d0bc6) (w 0x178c44b488d8e1e 0x30640ef888f0afa 0x1bf435b898f0416 0x9b402783eb0e02)) (q (w 0x110c21f887f0f0a 0xe7c5f8846508d2 0x1bf63348453073a 0x13cc37e840718b5) (w 0x19a438780a510a6 0x4fc44c888d113a 0x110428b8bf0814b 0x3162052c70f014a))) (q (q (w 0x312444e46fd883a 0x1bfc39386fd0e03 0xe741cf804f07d6 0x1e14235887f08a6) (w 0x198c38780a508de 0x222a052c13f1132 0x184416e883b1582 0xe8c1ce84b90f4e)) (q (w 0x4fe39580a5110e 0x21fc2bf8c19111d 0x4fe4298735027e 0x3421f5c5f913c1) (w 0xb743d386ff895e 0x1c3e30880a5110e 0x1cc439383eb1076 0x15fc447888b1832)))) (q (q (q (w 0x2ec3e4478590a6 0x1e9c6188869060a 0x74c2fc829b0972 0x1c3c41d827f1116) (w 0x21fc09f86cf10a6 0x183405288870f0a 0x1c3e13585c6827f 0xa6a3c2c665027d)) (q (w 0xbdc4da488d860e 0x1e1443488530c0a 0x4fc32e80a5110e 0x2946118886936b) (w 0x180c44749b5936a 0x1e9a17bc2f70afe 0x121c4a7406380c6 0x2e545b5857893c3))) (q (q (w 0x273a4f6c57f079e 0x197409f49cf817e 0x1e146228868945b 0xbda3c2ca2d113a) (w 0x214c0318a3b0cba 0x220c09f80a5110e 0x18e3c2883b136a 0x18c43f84b91615)) (q (w 0x1e1441d80a5110e 0x22640528c0e80c7 0xf7c25040a580c6 0x18c60a8898827f) (w 0xbde060883a80c7 0x2943d3888b00c6 0x29624284a280c7 0x4723c2cbf117ae))))) (q (q (q (q (w 0x26d6078885380b2 0x1842516c0f11761 0x143424c4b078cba 0xb1c1b380cd0fd2) (w 0x18c1d0839f0586 0x20ec26c89a28743 0xe842f5828b0922 0x263c300856503be)) (q (w 0x1aa4392888f0e1a 0x199444e870110d2 0xe8c1ce839f160e 0x184c03186111116) (w 0xb5c24443a18912 0x223a1d0c0630742 0x12dc2fd887f164a 0x301c39387550c12))) (q (q (w 0xb5c41d88990be6 0x122603180f5059e 0x1aa623f89cd139d 0x18c25b870190fe) (w 0xb223f4c3a11106 0x28b44e74b0b86aa 0x222c24480630c22 0xe8444187e91132)) (q (w 0xe845d388868743 0x2262244c06305ae 0x132a3f4c48917e6 0x2ca64418a2d81ea) (w 0x221c03187e90bfa 0x1fa624488990742 0xd7c27b85a90c75 0xf542428ae717e2)))) (q (q (q (w 0x2a7c547851d0cbe 0x220c44780f50c3a 0x224c40785fd0bf6 0x22641d0888700c6) (w 0x13cc24843a18912 0x2cc632f89029127 0x17c46054b6b89e6 0xe8444584891132)) (q (w 0xbde17b87e9113a 0xe6c1d0c487153d 0x3d42468a9e8913 0x264a3f4c2f700c6) (w 0xb224c9c035006e 0x2d7a3b3c2c70ece 0x77c0fb888f0f0e 0x18c1d1839d073e))) (q (q (w 0x21a43e483050ece 0x26d40b381b1034a 0xedc41e888b0be6 0x273c17b880f00c6) (w 0x220c2fe84b110fe 0x1d9e060883b0fd2 0x1e1e03184b11651 0x24243c283b50911)) (q (w 0xed617b806301ea 0x122644185fd1819 0xb3c41d85f3076a 0x1e1c43f80630ece) (w 0x18c0788958876b 0xb3c41d85f30912 0x12261da80630ece 0x3c424484d510fd)))))))) (q (q (q (q (q (q (q (w 0x220a1dac063076a 0x221c25684b70e02 0x18a1dac063076a 0x223443444898d52) (w 0x2c1c551827d113a 0x263c2b281df058e 0x74c396872513f2 0x180441d85f907d6)) (q (w 0x222c41e888f0182 0x220c30983b70afe 0xe8c407839f0912 0xed444c82d705ee) (w 0x2ec44e742f780c6 0x226407a82d70c22 0x12ac4418063076a 0x2e9c44382f710fe))) (q (q (w 0x18c1da889905ae 0xe7e5e6895285ef 0x7ba1d1c2d7160d 0xd9c16543b58d5a) (w 0x122602e83f487d7 0x129c25183db1609 0x1aa60c488fc89ab 0x1c062e785cb0565)) (q (w 0x1d9e333819f1569 0x3400980170e8d 0xbc409947858f6e 0x179432f8a6285e3) (w 0x119423580128f0f 0x1fa61af8a168f93 0x18ec11a82eb0445 0xa9414a483d8c7e)))) (q (q (q (w 0x1f2c14e42958142 0x21a62428b688f97 0x2b9c43fc2f102bd 0x2542447c4070a62) (w 0x38c58c48fd89e2 0x273e360800512b3 0x2ad612c844f0b79 0x1962218c431078d)) (q (w 0x36c2d688170a5e 0xad454e87df0672 0x23d44c78b7b17b2 0x208c1358af30d5e) (w 0x2c160df81bd0afe 0x22360dd81bf1119 0x223258cc6631035 0x20a45a0488d8bee))) (q (q (w 0x12bc58c4b298372 0x40c40b82d10c22 0x2d7c064870296bf 0xb445d34b5f813a) (w 0x202c572881e96d3 0x2c643084ae5904e 0xc5c4038ae51633 0x20cc41481b905f2)) (q (w 0x2d7c16882511652 0x1c0c1188aae862f 0xd7405882231286 0x6143ef87bf0ef6) (w 0x6e40b3817102f6 0x313459040b19052 0x17d4135859b06f2 0x2ca441980b1103e))))) (q (q (q (q (w 0x295c15582c70672 0xb44128828b062e 0x201a058cb5f141a 0x2c65af80b105ea) (w 0x1562118c2d10c21 0x299c24e43178b36 0x2f425384a309aa 0x6e407a8a0d0c9a)) (q (w 0x2c43ce82d10516 0x18643a6435d8462 0x14c34586bf08f6 0x81c2e4845908c2) (w 0x1c9c2d786b70e82 0x2c84399872d0e4a 0x17d42cd826b0c02 0x204c2bf881f1046))) (q (q (w 0x184c1ae88170956 0x6f41188665100e 0x6ec0018001037e 0xb44413880b0382) (w 0x2c640588b291066 0x281c590400185a2 0x9ac2fa859b15e6 0x3d42524003903e)) (q (w 0x6ec0de8b368163 0xd761358af2840f 0x1276304875f0d6e 0x1c0a345ca6b14b9) (w 0x11fc064868b139a 0x12f425a8813102e 0x20bc0dc80c10f3a 0x17c440f40018002)))) (q (q (q (w 0x1afe25a882e8d17 0x207a3bdc0f51649 0x2a94411480b8ab6 0x209e0de83bb079e) (w 0x250e25d80c10f39 0x2f6419c851d15cd 0x5c3814a078bfe 0x205a52bc00d0026)) (q (w 0x6f450382b501b6 0x2a12503c5ff037e 0x11fc40f88930be2 0x1b5c39384b5102e) (w 0x197c0e081bb140e 0x440180c10f3a 0x29ae32f860c940f 0x201a542ca07105e))) (q (q (w 0x207c4fa8603160a 0x20bc32f857f1046 0x3043ce8a85140e 0x2c7a542c0011006) (w 0x2dc45ec85990b96 0x309c5ba831d0672 0x6e45bd87df0a4a 0x281c41781c11052)) (q (w 0x1abc47a86b10e4e 0x2a1440980510412 0x3043ce81bb037a 0xad20dcc0011006) (w 0x27d440345cb81b6 0x281c417865f0372 0xb74068879c8373 0x6e4257881a940f)))))) (q (q (q (q (q (w 0x2abe16e8610950b 0x1842542ca850f3a 0x6e440d8a85140e 0x206c25d879c940f) (w 0x2a16503882f0372 0x1b64572c6b506b9 0x2bf42568816960b 0x2f6419c83410fbe)) (q (w 0x2a1416c8807160a 0x20bc2ff81b91036 0xb660008803140e 0x200c2ff868b0c11) (w 0x1a2e503882f0002 0x96c40383250721 0x1adc16c8af306ba 0x1d7c36e8bd90672))) (q (q (w 0x281c41785ff0d16 0x190216cc0011006 0x20ba1aec59905f2 0x6e440d865d1286) (w 0xc40341b985b2 0xe001883285b3 0xb6c1c8c8070372 0x198c307468b9546)) (q (w 0x204640886b09287 0x201a1c8c68b0721 0x6f42e5468b8cca 0x2bac5904a07837e) (w 0x17fc40f859b0c12 0x20cc2f780011006 0x61c8882f0372 0x6e640f859b1641)))) (q (q (q (w 0x2ec15083110f7d 0x1ffc2fb81bb037e 0x6fc14f42a18002 0x43ff85f70376) (w 0x11241ee439192fa 0x22343ff43dd8aee 0x17dc0dc488d8002 0x202a0dcc0010ffe)) (q (w 0xb5435f480b875a 0x172c40146bf85b2 0x1b5c0df81bd0d7e 0x182441745cb8722) (w 0x1ffc2fb82d905be 0x1e741c887550002 0x17dc30445cb8b96 0x1d5435fc0010ffe))) (q (q (w 0x28143454a858722 0x1ffc0de8611103e 0x172c1c886b10002 0x26222e5ca85105e) (w 0xb5c5d1468b85f2 0x18fc28087be9313 0x1ac2542c2f9060a 0x6f45028aeb929a)) (q (w 0x207c2fc81bb037e 0x2eda582c0010ffe 0x2c144038b1985aa 0xa7a582c5cb1066) (w 0x6ec0df8b1f93f2 0x201a594c0010ffe 0x18f416f82f90ec6 0x6fc0de85e50c22))))) (q (q (q (q (w 0x16642e588330cba 0x704594872d0ab2 0x43ff85f90376 0x184408c888e966f) (w 0x6f415a80cd0cba 0x3843ef8085037e 0x1b2400988f5056a 0x13f4275829f0e06)) (q (w 0x2ec24880bf015e 0x1cb42ad83ad166e 0x20a40df81bd1652 0x2c1440181c10376) (w 0x1ffc2fc85cb1066 0x253436b47df8002 0x17e43ef879d140e 0x43ff81bb037e))) (q (q (w 0x1f7e40f8b051006 0x223e0008a850ffd 0x18224a6c4ad1035 0x12b44174a078be6) (w 0x11042a84a858fbe 0x4c0d8812f160b 0x224c1828425100e 0x179430f87030f7e)) (q (w 0x18fc05f80bb015e 0x1ffc41482f917a2 0x225a097c4f30002 0x166459047038c3e) (w 0x43ff85f31206 0x1b3c3958b2189e6 0x2a1440d812f0536 0x172c41981bb037e)))) (q (q (q (w 0x1ffc3ef882f0be6 0x1272097c79d0002 0x201c00087ff0be6 0x20bc2e588330cda) (w 0x20bc4a6812f0fbe 0x1f7c41784b50fbe 0x12761aa8bb4825f 0x200c2e5c2d51545)) (q (w 0x4bc2fe882f0c0a 0x207a16cc2d90fbf 0x6fc0de894d8ec6 0x1f7c40380010ffe) (w 0x20cc30e865d111e 0x20bc3ef880705b2 0x207a097c12f0bfa 0x6ec0df829f0bf2))) (q (q (w 0x2bba16cc0010ffe 0x17e45ea86030b7e 0x15fc401881f1046 0x19ac5db860d05aa) (w 0x201c00087ff0376 0x6e441947df84d6 0x2bcc10388130fbe 0x1cac35a86c9131e)) (q (w 0x2eda103c2d90d9e 0xc144a642d985be 0x2ec3df82d9100e 0x43ff81bf037a) (w 0xe00182070f3a 0x1e740018be3100d 0x20a452b4003840e 0x1efe07489e0840f))))))) (q (q (q (q (q (q (w 0x3d440185ff0569 0x205c0df81bd019a 0x1f7e001882f025e 0x20a600184b7105d) (w 0x206c0018b21105d 0x1242414c72d1052 0x206c23f84f31016 0xa7c367872b0976)) (q (w 0x205c0e081bb037e 0xc41785f3025e 0x204a405c0010ffe 0x4bc40b8829164a) (w 0x1b244fc88f50fbe 0x17cc0dd81bf053e 0x43ff8003105e 0x81a405c80b0f3a))) (q (q (w 0x194c21485270a56 0xbe42d6863f12a6 0x27e44c7829b0ac6 0x6fc0de875f0ea6) (w 0x1ffc2f981c10376 0xc41785fb0002 0x182430e812f102e 0x17ec00087ff0be6)) (q (w 0x202c4118003105e 0x1f7c59241bd9066 0x12ec25b879d1026 0xc417812f102e) (w 0x208c2fd86088383 0xe4436b87550382 0x6f400087ff0be6 0x6f20e0c003105e)))) (q (q (q (w 0x81e001882f0d7e 0x17fc40180f5153d 0xc417812f102e 0x1d7c4fc82a08723) (w 0x206c0de8391040e 0x4bc40b847f0382 0xa8628e84a0840f 0x6e4392898f104e)) (q (w 0x6f40978817103e 0x70440d8003105e 0x81c3ce84bd1026 0x205c23f8003105e) (w 0x2b9436741b9825e 0x201c4468832837b 0x7060dc865f0cce 0x201a103c6870d91))) (q (q (w 0x6e433381c1037a 0x1e743bd88128373 0x4bc40b84bb096e 0x17fc40181b91036) (w 0xc41785fb1046 0x182458f875e825f 0x20bc2f981bb037e 0x4bc00087ff0006)) (q (w 0xe17b87a68003 0x30ba085c2d10215 0x1814442412f88fe 0x6ee2fc877c8373) (w 0x5520dec16b0ee5 0x18744e1415582e2 0x7062ff889e837f 0x25da17bc65f1591))))) (q (q (q (q (w 0x10545ac43918306 0x1afe1688bc68d0f 0x262a392c66d15a9 0x17fc4c647738be6) (w 0xe2e2fc838a8ef7 0x297a3bec5f513f9 0x99c5be479d8bea 0x9e4108827a8f4f)) (q (w 0x6fe32e81be84f3 0x1e720e0c5f30381 0x27452d427b882a 0x1f7e2a98ac08f3b) (w 0x1e263c489a50f55 0x2c7a3ffc42b0b55 0x17e4575480384fe 0x1562403c1d304fe))) (q (q (w 0x16fe401872d0b7e 0x79c2fc8807040a 0x201e5a881d30aa6 0x8145a885f90b7d) (w 0x822102c55303ce 0x26722dfc1e9008e 0x1094321480b8cbe 0x205e23885509027)) (q (w 0x17e414f8c2b0ab5 0x8fc4fd85629037 0xef42b0423f8482 0xef64678b3a8483) (w 0x2e4a40fc61d0bd9 0xa1c15a48238192 0x19142f6482781ba 0x17f42ff88588c8b)))) (q (q (q (w 0x219430288ba9053 0x276c444482f9052 0x1de40c087bc9067 0x5b40bb87768303) (w 0x12dc45041818302 0x2c142a54779895a 0x223632e899c910b 0xe2a447c35b14c5)) (q (w 0x614132489f8e4e 0x25365c4837284cb 0x12224bbc3cf14b1 0x11a40064489876e) (w 0x197c1a9498b88de 0x26360008a4e86a7 0x269a402c0011009 0x433849a58002))) (q (q (w 0x19ee000867a8ce3 0x1233ac0010ce9 0x436040058002 0x1b0e00086c28d83) (w 0x19e235ec0010d79 0x434746798002 0x83e000820e8d1f 0x3624b2c00112c9)) (q (w 0x43e540d98002 0x600089ce8f97 0x269e05580b71135 0x15924e1c0050d81) (w 0xb5c49543bf877e 0xf3c160857a939f 0x74c45942c1964a 0x15fc160892a93b7)))))) (q (q (q (q (q (w 0x1a2633886888583 0x5c00680130e9d 0x19ec1fe49e1918a 0x12b427987ae93f7) (w 0x1314225878493fb 0x10a43308bb515ce 0x293e19282e9124e 0xad452bc5dd0ac5)) (q (w 0x249a52cc6dd131e 0x14ac3c249fd93fa 0x1ee252dc99d098a 0x1eb44fec9fd13ea) (w 0x249c214866114b6 0x27f252dc32505d2 0x19844fa49fd8cc2 0x17ac14789f694bf))) (q (q (w 0x19444fe87ad0556 0xc94174823314b6 0x293c475835506b6 0x1cca119c7b70f3e) (w 0x2542a981e71552 0x16d4221844f0f66 0x8cc1c284eb0f0a 0x16b452f87b90bfe)) (q (w 0x8bc11b87b114b6 0x293c1aa88eb0f46 0x249c17484290b32 0x8ce3cf87b7064a) (w 0x8de24380fb0945 0xa7a147c4231025 0x179c31d442383a6 0x204e55987aa889f)))) (q (q (q (w 0x4ca128c2cf04a1 0xb12054c0a909a6 0x4ce2f580f505a6 0x23a269c0f51469) (w 0x23e02d8ae900da 0x27de11a822f0729 0x27f6108821b0665 0xacc527c95d11cd)) (q (w 0x941fa4a5b8682 0x36c1594025876e 0x184252fc27f0c0a 0x1fe21c1c3870706) (w 0x18f21c3c90106b6 0x233a542c5910b2e 0x74c1064ab383a6 0x48c1ad85329583))) (q (q (w 0x472204c40d0812 0x79c4ef440d813a 0x79c06a82ae9593 0x48e28e812295ab) (w 0x2b9660b847f027d 0x82a575c5a312c9 0x74c14c4aef83ce 0x2a163358a8495e7)) (q (w 0x2c161618bc90589 0x17b251fca3f0ab1 0xa2c2ca859708fe 0x2c864d7820c963f) (w 0x9fc10689af0535 0x82a594c5f903a6 0x3444254b37809a 0x238c60987d89677))))) (q (q (q (w 0x7e601e81f896b3 0xe9a536c03d14d9 0x224a015c02b013e 0x11fc5ef4b5f88fe) (w 0x2d625c4c4f316fb 0x165c17c8305060e 0x14bc32d4b598b22 0x165c28e865a9727)) (q (w 0x2e4c3fc4bb18b26 0x164c2cb83390682 0x2f1e4a283729727 0xaae15580b90669) (w 0x26925e4c221042e 0xa6a5e6c2810506 0x212c2f98ab39566 0xdbc165827d0516))) (w 0x36f8672 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776136663468947104060695799192578456436740),(1,548888),(2,1823994134176776196),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,114362699792517),(20,9445872497403912192181),(21,896324638614970502),(24,12027664488512367419431),(49,1491011),(71,38883833842328280688153713251624009861),(77,124824616366435576399970323),(82,122060489285782),(83,100067639189659),(84,116010960257179),(88,968389381894627481),(104,99512312578073),(108,14647012062339038109700),(132,963870386419859607),(133,1121500773102297223),(135,1153060609605869629),(145,140753260781783),(150,9224371956933029240979),(151,14430101654),(152,36574359997421964816564294),(153,7933050317332106633369),(159,69521425950599287018160262),(160,1387172460931506229),(168,703178657696796512912180240413),(170,86441664383096057816621070),(171,1387177408733831221),(192,711654512695975969),(195,619041958920176370007749804190),(205,4746561749540568281227065086435473),(220,11437373174605322534943),(221,1603340847750348853),(222,26296534901074886576562205),(223,139104932700348),(224,66524480462901),(236,94569074237593),(237,1121499673590669484),(238,12080947332),(247,10847144912193109417990),(249,8523224525002509770911),(252,100067236438167),(253,126456052433063),(254,126455515504774),(258,108209781791927237838544932),(259,11400619292548458135574),(263,1806001728584532012),(275,130870204740245898366582796),(276,633901773306150848435022217376),(280,140754199961781),(281,1139516820744765464),(283,122060220588179),(287,886458764233247912985744498726),(288,108203214782563297027350601),(290,103366442524835),(292,9445602261634724921488),(296,824258249356419222),(306,11806208974138261053457),(316,12886352016),(317,14021128846212858519629),(327,1153060606586691772),(328,70730683699002957085638806),(330,102266998014131),(332,169328817643556),(336,123709488251078),(337,3023207),(341,5111642645317146362009050959610009),(343,1396149973036613654),(347,9187442420738211446838),(349,1121523314164293729),(352,9187550532426693943479),(364,139104932602009),(369,1116998273120780341),(372,139104060186812),(374,1013428127148531847),(375,138001260150965),(376,981889732597473426),(378,106115154485398),(379,16980386002),(384,127008492937417),(394,117268165960611931365933084),(395,13134644794213075271716),(398,9335106447525834768546),(399,9335106447525364908189),(400,35062058795060036347797535),(401,9150553435095270719608),(407,9445872513899069612189),(411,1135011022027219100),(420,14757679017633627095070),(422,8633945526239057166495),(425,1139534415682527391),(427,7121271962204766388360),(430,1139548159443050557),(431,1053947328447479970),(433,7895918079571503816727),(439,6247564045057659861313181220069409),(443,309515538592784015738666352672),(447,76473192036147686804832416),(449,136902151233713),(451,767593855870141577715102703669),(453,1603450799383158837),(456,37783433390982034291671069),(461,80273342496835),(463,77380587377136758519431341),(464,123709487759507),(465,139104932520089),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,1459208065542299652),(474,14647174191377277050886),(476,112163609419908),(478,119860593524836),(479,108203214751035349178564615),(482,12027664488512367419398),(483,12027736546106405347334),(485,37783433305389451108974621),(491,138003609215111),(494,574474002033391393989526339718),(495,1035941177416278150),(496,1035945575462789254),(497,1035945575865442438),(501,824256599485046934),(510,15053020595190753755202),(512,923326993851793540),(514,932334193106534532),(516,9445791434811387683007),(517,986377388634980484),(518,828750302635253896),(519,119860593524899),(529,1387172463682953266),(536,12027736547755672788998),(551,1153060608667254963),(580,936859236700397701),(589,554664542999747723825853546654),(590,139104194404535),(608,636366167704014071917781762180),(609,129661795582611912733114394),(613,15101255830),(614,100617461948569),(615,70622499260160738609035990922351648866),(617,122060220588185),(618,8523395679379461947524),(682,11806208974138932191257),(695,576949881706115761722038304918),(696,130854635397215),(697,16040648871),(722,13134644785966536564809),(725,15906472108),(729,1648378493358686254),(734,131407076245678),(735,1333122116966621191),(741,16711688375),(752,93998484012079937745469490),(786,77379886531457549583270047),(788,881451091441475228111125119037),(796,9482765988852080984242),(802,1157556511042060466),(824,1751936540138848260),(825,138546787033125),(826,1787965337157812228),(827,67102393593621030745907350),(828,1751958533056086060),(829,1842008532686258180),(830,3514711),(831,15385147571205036277813),(832,137454927200319),(833,3514653),(834,176478864670768),(835,4612235513113841639501),(836,1193490186344906756),(837,1153060607592603709),(838,3481873),(839,1769972931565568044),(842,3449113),(844,3514649),(845,3547417),(846,3416349),(847,1153045213624918161),(848,196270073970736),(849,3547421),(850,3383583),(851,968389381894496391),(852,711652310518341665),(854,3252519),(857,3449129),(858,3481897),(859,3547433),(860,126034501461787381667758092),(861,14352044320389790793794),(862,1783483730447679532),(863,76473745623137274023026850),(864,1819512527466643500),(865,1842030525603495980),(866,14942340130748496445506),(867,3187015),(869,57730487823990608393289760),(870,1157562006854238272),(873,1715930838434488356),(874,14020088509750529458227),(877,16712007873),(878,3547447),(879,1603345246199783460),(880,2398355979149968146440),(886,3547457),(887,3318085),(889,3318087),(891,3318097),(892,129202415255684),(894,140754468610253),(895,12147499033),(896,1396180210076278806),(897,1153060607593504972),(898,80273342496875),(899,80273342496868),(900,900800198816596040),(901,864771401797632064),(902,3383639),(903,202317522141249),(904,1333121018596032550),(905,14020088513050674995245),(907,1134987379439861884),(908,963850593599782998),(910,32644576221334235246886944),(911,3514721),(912,819735405523927094),(914,626468390340754003970409906321),(915,3416421),(916,3449189),(917,3481957),(919,2941225),(921,35667370448773167937093670),(922,3481959),(925,1035908187637710950),(930,3481969),(931,684627416702812184),(934,124826092412252981700476978),(935,1008886589873487968),(936,810728206269186100),(939,3449209),(940,37783433323428591448727581),(944,657604719426961424),(945,3726535069854014521382),(947,8302003213204404322463),(948,36574359997397222918848544),(953,36574359767707044047749149),(956,117661166936161),(957,36574285980734597969993757),(958,114861087508179586625601596),(962,981897982155882520),(963,1139534414944387231),(964,109961364504585),(974,14430027923),(979,4612208486566060204064),(980,1134992872366907445),(991,1040449724912705683),(996,8634089656273023344775),(997,51177630859696522518938014279056539652),(1003,1153058958997176526),(1007,1603338098971279413),(1012,77380587579822930671272098),(1013,711649014467035166),(1023,15906209933),(1025,1950122414017257508),(1026,6247269392052798159050050571173894),(1027,1612345298225913909),(1029,139104194666718),(1030,1117012568181407864),(1032,10957888456720655335460),(1033,900803498022150168),(1035,9445746396615218036881),(1037,3726683693039764258852),(1039,139103389237426),(1041,109413554995334),(1043,11437512798288398827539),(1044,117659958976631),(1046,563005483121025056),(1047,136353804632183),(1049,940942028867043206284452528164),(1054,633901773896631326170330546338),(1065,7416419867933875028103),(1066,9150409303414520447096),(1076,14698602694),(1077,881506399539432151564364980260),(1087,4503234731599910820776388678795406),(1088,68726255222837),(1090,1153045214430617760),(1092,1711436586065633340),(1094,139104932970718),(1095,1153058958661394591),(1096,1053966022829768839),(1097,139103322128580),(1098,9445872513899875238061),(1099,1153060609606779084),(1101,1116972980930379896),(1103,1878170376652759093),(1139,11806208974138932191261),(1140,1139547059998621724),(1141,1053948428495978658),(1142,1013430876397641888),(1143,3023205),(1144,118211594543302),(1145,886458764233247921232484286486),(1146,3383607),(1147,3416445),(1148,11437512784544503578671),(1149,140753462083795),(1150,123709152665801),(1151,11437512784544503603222),(1152,11437373172956055117855),(1153,140754468831452),(1154,118211594150041),(1155,689133764974657566),(1156,1013428127551529110),(1157,3121521),(1158,139104060408001),(1159,139104932954332),(1160,8707854093673298853940),(1161,1157564209166024768),(1162,1157562001754161216),(1163,9297884160865784561694),(1164,13208400242012121243718),(1165,139102986444988),(1166,9150310206077084893214),(1167,3121473),(1168,141303955292224),(1169,869283249036984350),(1170,140754468700348),(1171,139102986444981),(1172,8117382627535962505240),(1173,136904701452472),(1174,1013431976714576032),(1175,123709823656095),(1176,1139534415548293293),(1177,16980582632),(1178,139104932913353),(1179,8264699857353216622664),(1180,3121461),(1181,14429905055),(1182,810730402070560798),(1183,141295566651456),(1184,2548021),(1185,136904768757944),(1186,2629941),(1187,11400380605617169367072),(1188,19647332235247981995261984),(1189,14020088509750529499195),(1190,292173496603584993957834522646),(1191,1040449725517078678),(1192,120960373596361),(1193,140754468831420),(1194,999917328266420359),(1195,15906414764),(1196,11437512798288398925831),(1197,139103322210492),(1198,2629943),(1199,10268082204),(1200,1387172460595945508),(1201,118210788843670),(1202,262470492037476332793191841836),(1203,14094467165),(1204,7933005284632488460420),(1205,9445602261634255151257),(1206,70728949673531531723030678),(1207,101166009729078),(1208,855785096552300691),(1209,36574359997397223053164576),(1210,633901773306272447823716139170),(1211,1040455223679312073),(1212,1044947826982305928),(1213,1387175209375014948),(1214,3416373),(1215,968389382095683719),(1216,140754468380829),(1217,287221736372624968617094840352),(1218,6641553030194527731764),(1219,7895931627206777421888),(1220,1139547610023387289),(1221,8634089656273022886021),(1222,2150128559605231334346751075393563),(1223,3383655),(1224,2941285),(1225,7932928714642126086279),(1226,122060489285767),(1227,16980385980),(1228,1153045213624918169),(1229,77379886544987041975279776),(1230,140754468847838),(1231,1400655222401368096),(1232,4612235510911798231069),(1233,37782658546663396620116021),(1234,262474420603587145679784525828),(1235,1116979029519417464),(1236,454899300519288864),(1237,454899300049354781),(1238,175926223011872),(1239,2531625),(1240,1441240395807162416),(1241,106389051217826614903808017),(1242,7416419880578728534151),(1243,13577366643733887983633),(1244,14020520860264573075516),(1245,228702781145120),(1246,209461327659040),(1247,1071974921566150809),(1248,1441187618913255441),(1249,262463237744553761983627837444),(1250,1121498015665127448),(1251,162732083298340),(1252,7674750867053080666247),(1253,77380587507742247090569374),(1254,968389382095954055),(1255,1121523314298642585),(1256,15385147574505182036028),(1257,83566440783896),(1258,163284725137456),(1259,15385147574505182167100),(1260,3726679187791339233309),(1261,117653515968549),(1262,83571809419288),(1263,11437512784544503603238),(1264,1008926177124515936),(1265,35061247124809994111172640),(1266,117656133673046),(1267,175926223028256),(1268,309521886338974364513270726688),(1269,37783433354935644281241632),(1270,75264266387692935362191542),(1271,122407650373614628820762655),(1272,109959552278600),(1273,7564070402610823307400),(1274,140754200043701),(1275,9445800424966601416864),(1276,3547445),(1277,262470492037476332790507159556),(1278,864795044384989340),(1279,309520072655024979795983597600),(1280,141303955292260),(1281,990912328638914717),(1282,1333121019401379878),(1283,206716307161141),(1284,109960827248721),(1285,1121499673590669476),(1286,1121500773102297238),(1287,864776896871931929),(1288,14020088509751603462235),(1289,1153058959533809847),(1290,11437373174605322436639),(1291,140754468847806),(1292,6715326459403781218327),(1293,11437512780696078565398),(1294,136904768413877),(1295,4612235516959917514784),(1296,1126030763625996447),(1297,130856782880831),(1298,1927609366165815349),(1299,9297717495241562824736),(1300,98964436066356),(1301,136904768413849),(1302,123709488029849),(1303,1134986279256596529),(1304,93696104744499372399837215),(1305,14020088513050675290204),(1306,14899929238),(1307,11806353092075787255839),(1308,7084252354570109820981),(1309,136904768397465),(1310,19647332212727234408218646),(1311,35062833720461608985346084),(1312,1008923977697722393),(1313,11806479192864883712025),(1314,13134617772615780835396),(1315,810733703222796349),(1316,16912425077),(1317,136904768495769),(1318,8301940165559205372040),(1319,11474167580812160262173),(1320,136904298733752),(1321,103915728519312),(1322,1013428127752904902),(1323,13208400242012120834086),(1324,1072180899965941582507935055894),(1325,292173496529775496914805170198),(1326,118210789040275),(1327,11437373172956055117849),(1328,8633945525139679756445),(1329,1153058958661370015),(1330,136352864411673),(1331,896317493198864519),(1332,69521167673649961752739993),(1333,139104932921569),(1334,828754151395762311),(1335,196270208417840),(1336,5192876272810673208979631618916509),(1337,9445746396615486808224),(1338,9445872500153832251552),(1339,85837127803408787548921885),(1340,999917328266616967),(1341,9445746393866908729503),(1342,968375087236669593),(1343,828750302635278469),(1344,5192876272810820787439669213397137),(1345,869295895434641574),(1346,1139547610694557884),(1347,9445858995404277252220),(1348,37783433390988083417710640),(1349,9445800442560800989344),(1350,1013430327111630998),(1351,123709488152726),(1352,8523224525002509566087),(1353,136349106503729),(1354,5030552625516973389041000359534712),(1355,9298023808193663434908),(1356,140754267127919),(1357,9445872477612367298735),(1358,13208400242012121243686),(1359,123709488251030),(1360,105562780467249),(1361,16711688376),(1362,13208413748962578186278),(1363,13208332683068834390054),(1364,83572547788824),(1365,633901773306132834036647108770),(1366,138548129792049),(1367,140754199945369),(1368,1117002666804437017),(1369,11364252759093217239090),(1370,16040902799),(1371,9335106449725394895010),(1372,8301940164456271118407),(1373,12080586869),(1374,6936768500364279586829),(1375,9297978754048064987190),(1376,1333121018596032520),(1377,9445872513899875238098),(1378,1153060608734363858),(1379,140754468700370),(1380,11437512807084961751093),(1381,6752319063033396625460),(1382,486442088486084625),(1383,11400610314489684574244),(1384,11400641844085592465444),(1385,2821383208459921340043965777265016786945097760),(1386,11437445230550092865561),(1387,61964864639088881522802824),(1388,4612140935320428781593),(1389,846777897163571333),(1390,1747438441694011396),(1391,309517050082244044739341418528),(1392,15385147566807594008612),(1393,15906472101),(1394,1035949974515990728),(1395,140754468716734),(1396,8633945523490613641361),(1397,2535571103424878000936832075251758),(1398,15053020599039849799746),(1399,1333122118241878024),(1400,24696938544),(1401,169331569164341),(1402,1135029716073283614),(1403,9150454357554480742416),(1404,1459210814321369092),(1405,7121262956098378498064),(1406,1153060607257723039),(1407,9445872494655266652190),(1408,15906611372),(1409,139102650900639),(1410,8486358059002946273454),(1411,16980582584),(1412,13208400238163696074807),(1413,869295895434543254),(1414,7674777890300112208007),(1415,9445872513899875115196),(1416,118211594543305),(1417,139102315454665),(1418,11437841578103627202598),(1419,981897982156210240),(1420,139104932602039),(1421,62871559003799854209179781),(1422,139103120662718),(1423,129207046168757),(1424,169877768011784),(1425,13134604257418516668484),(1426,127008023060630),(1427,1603350193733673028),(1428,3726512549107098583048),(1429,7121289990349184696480),(1430,9445602263833278414911),(1431,16711688373),(1432,139104060448988),(1433,968387732626989206),(1434,14020088509750529458235),(1435,1333091880531075089),(1436,1004420926617862174),(1437,1058399244517802009),(1438,1333121018260299781),(1439,13208413752811003355174),(1440,9335174026259391226018),(1441,31132238211059700178616342),(1442,154484605239304),(1443,93696104699460626340372505),(1444,197370458325108),(1445,963880277930328089),(1446,579421832775745762476176982148),(1447,981902380337037398),(1448,1612349146651205687),(1449,3800484181233130405896),(1450,7708197100478817945882237258399780),(1451,1333122118241779720),(1452,129196978839605),(1453,1612345298226110519),(1454,130305551278212),(1455,139103322169540),(1456,8634058124478226432197),(1457,11437445232199360462895),(1458,2941239),(1459,93696104915636158038458375),(1460,136904298651829),(1461,16980476129),(1462,1932061834005889032),(1463,1400637077976170504),(1464,139104932954300),(1465,31132238179530653422575638),(1466,139104932839614),(1467,1657393389127729200),(1468,1008921229187940551),(1469,11437274089914821238809),(1470,14765711493),(1471,1612345298024710199),(1472,114852565098911132446892085),(1473,1076486768202145926),(1474,1076488417469587590),(1475,8560226109437932347527),(1476,139103322169477),(1477,579423948211471653439678988439),(1478,77682044239939851223875719),(1479,12147802140),(1480,1884387),(1481,1058464114294644791),(1482,8560329705973257519238),(1483,122608969900183),(1484,3088737),(1485,9445746397715132653728),(1486,3800484181233130151944),(1487,9445746389468392456351),(1488,139102650998985),(1489,139104932864184),(1490,1878069772278341692),(1491,16711950520),(1492,1035950524204638342),(1493,77380476876833894348415110),(1494,1035941177416278153),(1495,9482630857770965188758),(1496,129207717519550),(1497,999917328870596761),(1498,139104194404542),(1499,139104932602040),(1500,131407277514926),(1501,1657384043010195473),(1502,1035950523265114246),(1503,6789122482486937452679),(1504,828749752879423623),(1505,9187550532977523703905),(1506,14430027926),(1507,1391648023146627120),(1508,623992811276112504166825623705),(1509,16980123805),(1510,262474420603564631530274086916),(1511,1126036810940031166),(1512,1153060608667295932),(1513,118210789040263),(1514,13134604257418516668452),(1517,68726255263797),(1518,9187491980684071280800),(1519,14765670533),(1520,136904298635417),(1521,16711688345),(1522,122060220809351),(1523,9445746397716004937881),(1524,77379443665485141428658326),(1526,36574359997420865170718788),(1530,136904298733749),(1531,226507516461172),(1532,14429708441),(1535,1441187619047473169),(1536,1153052361591742654),(1537,1878064820314873906),(1540,228706539716724),(1544,14899929286),(1547,14899929223),(1549,140751515803838),(1550,9445746397716004708505),(1556,9445746397715132317841),(1557,2924853),(1559,118211594543254),(1560,140754200043673),(1561,140754200355017),(1562,228701640097800),(1563,13171497719174300844068),(1564,864792845495762997),(1566,127008023134415),(1567,9445746397716004724893),(1568,292173496603584993957834391574),(1571,1153045214430232735),(1573,136904298733721),(1574,2924865),(1575,14430101705),(1577,16712007905),(1578,9445746396615486775456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde2029c68900a5 0x17c430446898312 0x2bbc088837897af 0x1b6447a86b50dc6) (w 0x8325ecc1e7055e 0xc1c5434beb80a2 0x2a1e2c8859705f2 0x2fbe2f98b1f1095)) (q (w 0x14745d884d306d5 0x2ec65fc8221043a 0x7f40fd804117a5 0x1a9e02086a683f7) (w 0xf7a39ec6c30e79 0x16c44b24bf18082 0x1c443978a9c97e7 0x2f544c888068e5f))) (q (q (w 0x17dc2cd880783a6 0x297a5fdc8cf153b 0x2fec425499f933e 0x165c292865297f7) (w 0x2fec4314bfd8b26 0x235c30982d705ba 0x238c2ca85931786 0x198c4624bc39266)) (q (w 0x23125e1c60d1786 0x2f0c3db86630dfe 0x2b644254bfb8c1a 0x231449988e317f6) (w 0x1b6c43c860d0cc6 0x1b6e4678bc30f6e 0x133a5e1c3b90921 0x1dac3b6898f0e52)))) (q (q (q (w 0x1f62267c5530eca 0x30162708bfb8176 0x1c72120c2a30481 0x103437c42a38a0a) (w 0x1f640308bc1016e 0x5e40c187930ff2 0x2cea37cc1670316 0x212a3c9c8cf15b2)) (q (w 0x1be4467882d0182 0x2a8c43c84af0f6e 0x2cee58388e295b3 0x1e4c59d4ad995b2) (w 0x2cee56c8aa310f2 0xddc18580b90fb1 0x20b4425826b1726 0xcd40ec8bc8980f))) (q (q (w 0x301c43181db0516 0x238c602882d1096 0x22e44678221042e 0x2cec3db86f915b2) (w 0x7665838aa310f2 0x76e0ec84b91155 0x1f640ed80bb0f6d 0x1be655188790306)) (q (w 0x1c741458505030d 0x20b460285ed1096 0x238c23f8bf90b36 0x1be42558b071172) (w 0x88410e85930b2e 0x2a8c43c826b0b2a 0x1edc0ec88ab08ba 0x2ff20ecc8cf03b6))))) (q (q (q (q (w 0x13ec31d41db8cc6 0x231237cc5910b2e 0x13520ecc1d9174e 0x1f660cc80ef14fe) (w 0x47256cc2f906e5 0xa542f64b3b80aa 0x884204847f1793 0x182c32a82d50b2a)) (q (w 0x164c2cb86db03b2 0x25f42fb84228813 0x22e452f86d7119e 0x9fc47184090246) (w 0x212c3db8863150a 0xb6c16f82d506fa 0x76430586550672 0x10262c985970db6))) (q (q (w 0x12bc28080d10665 0x254c2048221042e 0x182c2cb85910c76 0xcca542c6db03b2) (w 0x76c37c836b05a2 0x85c4a98a85118a 0x19542c88221043a 0x165c36d81d90c16)) (q (w 0x1e4a10bc4090b26 0x21e410b88e3095e 0x20b446746f98812 0xdac0b882d11096) (w 0x1be446281db0ff2 0x88410e821711c6 0x1b6c0ec860b0caa 0x102443c85930b2e)))) (q (q (q (w 0x74c2fc829a83b7 0x1b944be88cf042f 0x9ac543827f06e6 0xb5c16e88631096) (w 0x102443c81db0f6e 0x164c2cb86550672 0x76636d81d90c16 0x17dc2a981d3062d)) (q (w 0x164c2cb8a1283b7 0xc5e140829a8443 0x832204cb1f10c5 0x1522130c1cf04c2) (w 0x79433a46db88e2 0x9ac1b946f98d7a 0x16462c88b6a8f27 0x2f6c5ec84091095))) (q (q (w 0xce443c88d704d6 0x196c3338301019a 0x147423f84a3119e 0x12d445588b90246) (w 0x1edc2c98597097a 0x76446f859111c6 0xbfc3174409918a 0x12ec20447f98c36)) (q (w 0x10263db81d911be 0xdca110c6670441 0x170a3dbc30904ce 0x23dc2d0862d082a) (w 0x170e3ad87450eaa 0xe1a416c0c10811 0x2f6c46743878672 0x212c43c859111c6)))))) (q (q (q (q (q (w 0x19522c8c82d118a 0x199c2c98597070e 0x2fda110c22110c6 0x17f4110838791ea) (w 0x16440ec88df0be6 0x886462882d1096 0x102409186671761 0x48e46282211172)) (q (w 0x8863af89f91565 0x48c0ec84ad11bd 0x23160c187728b23 0x19d2471c061012d) (w 0xdbc1bd4a1381c6 0x3d410e81fb04d6 0x1d7c4fc86ed0812 0x2fbc46b85fb0c12))) (q (q (w 0x76446f85911172 0x237c25b88ab164a 0x102407a812303b2 0xdbe43c85911172) (w 0x1bb41ba818317f5 0x235c2fd86090ebe 0x48c25b88ab164a 0x22e420480f517de)) (q (w 0x76446f88790b22 0x7fc14d436f86de 0x1b744fc837313be 0x9fc304875f0dda) (w 0x17fc416884b0be6 0x218c2c888b91726 0x21e40ec88df06de 0x22ac1e781fc86df)))) (q (q (q (w 0xb2425b84a50d4e 0x87407a813305a6 0x48c20481d911be 0x4ce1b785911172) (w 0x196c46b849f0af9 0x3340fc82b503ce 0x165410e85930b2e 0x76446f88630bfe)) (q (w 0x9fc110860883f3 0x164e1dd8aa48443 0x237c2f985ff0441 0xd54099422183b2) (w 0x212c1b7822110c6 0x20b44254133905a 0x4ce099887916b2 0x1024110c2d31615))) (q (q (w 0x16560e9880286df 0x1824431875f119e 0x235c0fd85fb06de 0x87425b88ab129e) (w 0x212c2f981330246 0x11fc0ec88df105a 0x7e2091c5911172 0x17fc06682b30672)) (q (w 0x237c20480f510c6 0x17fc13f838703b2 0x102409180f510c6 0x212c2f985911172) (w 0x48e0ec88df105a 0x4ce36281cf0d81 0x76621d84330b8d 0x2b9a0fcc52506a5))))) (q (q (q (q (w 0x94c0fe41fb8cbe 0xd4e0b2821d8076 0xdbe3e283eb0f79 0x824106823d03dd) (w 0xe1e026820c847b 0xa6192866d0051 0x1722204c61b0c5d 0xc1414c443384de)) (q (w 0xa14360443b83a6 0x165e16782c68b23 0x2bc2401c2fd0811 0x8cc3dd482d84d6) (w 0xd5416242338f42 0x15e2431c2d31097 0xa2c2cb487983ee 0x73418182988b2f))) (q (q (w 0x22e603c80429157 0x233e131825d0d79 0x1af218bc2ff062d 0x18b246bc33d0686) (w 0xec0fe48df8bb2 0x277e1aa8b1c8077 0x2a16330865f10e1 0xc360e6830d0531)) (q (w 0x159a543c3550cad 0xb4c541456783ce 0x2ace2db880a954b 0x88a475c12311d5) (w 0x48c4cd42238246 0xd36091834c9337 0xc7a148c1230521 0x48c530431f8246)))) (q (q (q (w 0x29c60918a7094c3 0x2ada1afc12306bd 0x48c18e4ab78246 0x18960918624863b) (w 0x25b2555c1231555 0x48c006496d8246 0x8a60918228801b 0x25d2540c1231501)) (q (w 0x48c57449758246 0x4e091801295d3 0x224200bc123002d 0x48c5b048918246) (w 0x2c760918b8a9617 0x1afa58fc1231681 0x48c1bf46bf8246 0x2d060918b4c86ff))) (q (q (w 0x1c920cdc1230335 0x48c41e47258246 0x27b609189ec907b 0x1f223f4c1230fd1) (w 0x48c4c547c98246 0x23e091808e9317 0x48e30d82850e99 0x248c3d7819f0f35)) (q (w 0x68c0d887d08e9b 0x2d3600687509247 0x1b025acc26b0b91 0x2a943904b61867e) (w 0xc5633c8314954b 0x2e2e00680170e41 0x345c9c0170e2d 0x2ec623584650f92))))))) (q (q (q (q (q (q (w 0x2d325ecc5e30ca5 0x2a925a6c0170026 0x71c0058011038a 0x1d142e24aa5802a) (w 0x2fde1b4822297df 0x3ac042887f02c9 0x2fee183863690ff 0x2e4e00680131725)) (q (w 0x5925fec1850eed 0xda45f44c05956a 0x1194235840e97d3 0x2fa65f48624980f) (w 0xdfa2aec59b0ab9 0x6943e3437f954a 0x8cc3d24c0b8362 0x111c22486528467))) (q (q (w 0x112c29943e387c6 0x62606cae7142e 0x303e00680170026 0x2782609c31d0c7d) (w 0x2e2a60ac5290a62 0xd2c1114b8b8026 0x171e2d885c68697 0x1d3a1a5c3510695)) (q (w 0x1fca1a8c0f701fa 0x148c5a64c198332 0x14643c24c1f8a32 0xf761ee85789843) (w 0x2492611c3651079 0x166c42249258cba 0x394075889a984b 0x11a4237880c81cb)))) (q (q (q (w 0x30b6291880c984f 0x225c31d841f0a99 0x153630e865f0a4a 0xdda21ec43d1319) (w 0x1bb43a5498d84de 0x6fc2d58b709877 0x2bae2d08aea9887 0x311627484f9002d)) (q (w 0x1712624c35b179d 0x30fa628c5c9086a 0x14844064c5789f6 0x2ad432d4c598a2e) (w 0x299c1d34c5b82ca 0x19de1b0867694cf 0x306c4068623111d 0x67c2a5854f083a))) (q (q (w 0x2032447c35b0a4a 0x181442f4c5d8a2e 0x149461f4c5f8c02 0x1a163428372987f) (w 0x318627384f71019 0x318e4638a751159 0x2d82632c26f1775 0xda450b4b618676)) (q (w 0x16d44ce4c678b6e 0xc7e18f863e98d3 0x183a125c24b12e9 0x29d42d549758afe) (w 0x19542258ae698d7 0x1ab44674c6d8c3a 0x201211ec23d041a 0xb5441b430d861a))))) (q (q (q (q (w 0x1a2c1c546ad85b6 0x9542de468b8532 0x20e0418222900b 0xca447585b71769) (w 0x4c3844223956e 0x1f42637c017001a 0xd845fb4c7182f6 0x2fde27d895a86c3)) (q (w 0x1712639c2d70c21 0x16f450b4c758e82 0x18ec545889698ef 0x29be5378bd49517) (w 0x31e623285230a8d 0x264048824d04e9 0x2dc565811c98f7 0x107c44b4acb8342))) (q (q (w 0x31de6368c7698fb 0x18ea175c2eb0665 0x90446a4c7d98fa 0x9062c5858d15e2) (w 0x307a477c8ef16b1 0x19a42a8854f09ee 0xed446b4c1f8332 0x16bc5f943b58686)) (q (w 0x3b46028a2091af 0x31742a54a2186ce 0xc0c01783b497e7 0xdec1bc8a05041a) (w 0x74c13586ed0d6e 0xa6e0e6829a876b 0x23ea602c17b1351 0x134409a4c5d8b6a)))) (q (q (q (w 0x13463028826826b 0x18220a0c5f30281 0x180c56448278bde 0x14e00180529593) (w 0x28ca2b3c6030acd 0x17d42ae4c7f8be2 0xdfe156837e8abb 0x2fea5c0c5f71701)) (q (w 0x17d45194bfb8bee 0x23e005808e9467 0x21fa3ecc51f0fb1 0x1624575487f801e) (w 0x223e333888e95d7 0x8fa46bc58b11ad 0x74c10241eb83d6 0x63028000840b))) (q (q (w 0x23a11fc2d306fd 0x101c43f408f835a 0x7ae30181ea86ff 0x30ca403c5f9100d) (w 0x2acc41e487f8cd2 0x6645cf4ab395ce 0x221453a8c2095cf 0x2e7e27d819318ae)) (q (w 0x8124a0c9411591 0x2e8a610c98f0d6a 0x1b8c1b84c5785aa 0x32062f382ca86e3) (w 0x254a616c5191859 0x1cf42d94b0f961e 0x4ae09581608b67 0x2fca39ec1d1053d)))))) (q (q (q (q (q (w 0x14845cd4bf3910a 0x318c5f98c611907 0x2fce463865f115a 0x31860c181890f31) (w 0x1b62631c5ad16a1 0x152a642cb590e8a 0x1a2a643c4e70a32 0x1a2e0e9897d0e4e)) (q (w 0x31d444fc97d113d 0xc145fb87da98eb 0x16a413a4bf785f2 0x120c21681f3152a) (w 0xecc58980730bd6 0x15243fd87db185a 0xdb40b3817102f6 0x26a20f9c47109e6))) (q (q (w 0xbc0f7427597ee 0xc0c121868f0d56 0x26a41bc802f85f6 0x83408881ef84d6) (w 0x1a2c37286b1140a 0x19a4279826b03a6 0x15fc45188a51152 0x12bc259855f1266)) (q (w 0x6140f987948487 0x234445688c704ea 0x12cc1b6824305ce 0x90c43241f3895e) (w 0x21fc41f41f383e6 0x12cc0f9884d1086 0x24d43d541f3895e 0x187c31d42438956)))) (q (q (q (w 0x22142cc86fd0f0a 0xfa40b38b590aa2 0x1d04502820d03de 0x1eac34586e50d62) (w 0x1ebc43f866909e6 0x1ed40e9826b0486 0x7cc3dc87a10f62 0x15c45c41ef8abe)) (q (w 0x7dc1e980fd03e7 0xbee313892084eb 0x21b2181c35518d9 0xb5430843e98966) (w 0x1aae25988568d1f 0x189c48a83e90d1e 0x20e462b88429173 0x30cc45c4a95906e))) (q (q (w 0x7bc31384af122a 0x2fde111891a9173 0x22e43d18b190f49 0x12bc3dc48b983de) (w 0x30b42a54c899172 0x19b448e87fb14ea 0x205a616c87b118e 0x44c02687950366)) (q (w 0x12cc4568c2d01ae 0x21ec463866d09e6 0x1a4c34588d09917 0x19b4279884d1916) (w 0x1e52646c87b118e 0x30b42a8816f08e2 0x21ec463866d09e6 0x32246468ab102ce))))) (q (q (q (q (w 0x7be0f788b90f72 0x225630e88951205 0x7ce0fb83d303e5 0x59245cc4ad03dd) (w 0x11bc2a840818102 0xe4c1258398985b 0xe6625a81ee8497 0x265c17c89d30531)) (q (w 0xe6445c87af0f42 0x17cc2fe86089173 0x27e445c4c898f42 0x7bc1cc8c890ebe) (w 0x83e107834883df 0xd2627584fd1019 0x179430f8b131019 0x22e621284908733))) (q (q (w 0x179c2f58ac3089d 0x323620d83b8889f 0x187432f85251565 0x323e140829c9567) (w 0x1fea648c0b30ea1 0x267a559c8311566 0x108a4cfc34102e2 0x25f446884238bf2)) (q (w 0x2aca649c27f0dae 0x324c279827f0372 0x324e25788c69567 0x228a559c87b1566) (w 0x12bc2598c959256 0xb845598c979746 0x2ace25a81ef055a 0x20c464cc4f317ed)))) (q (q (q (w 0x327663683489937 0x2acc25a8c9b1925 0x12cc40a8c989927 0x32665598c9310fe) (w 0x12cc64dcc331145 0x324c3358c99095e 0xb8464b4ab39566 0x2acc25a884d055a)) (q (w 0x1bf45a64c9383de 0x12cc41f4c97910a 0x324c3358c331933 0x2ace25a8ab3109a) (w 0x1d7c649c9f90845 0x1ee413f8c890f62 0x322655987a103de 0x2e8c2798bf705c1))) (q (q (w 0xc7a64fc79f055a 0x12ac3d5431f8a02 0x327c12187ae9943 0x7be0f78ab31912) (w 0x2ac2121c4430af9 0x6ac1254ab3896a 0x60e680008497 0x92e195866d0495)) (q (w 0xab4031827f0001 0x286606d8a188003 0x32262da85311119 0x327e1ff84030a65) (w 0x328e27584fd1699 0x2312652c4af1085 0x114c5ac48c584d6 0x329e31d85510b32)))))))) (q (q (q (q (q (q (q (w 0x32a605780bf0e9d 0x1c8400c83050281 0x32b603c80909957 0x32be20d84430025) (w 0x2ec0a083050fa1 0x32ce57988be9963 0x224a148c34b0521 0x26bc14c434b8772)) (q (w 0x2f1c10b4cb5841a 0x32de13f8216978f 0xbe418288e90c7d 0xb7c16e883891d3) (w 0x32ee27588969973 0x26465a8899117a9 0x13ac65ec4810921 0x1ad439a8204997f))) (q (q (w 0x1a2c34942058db2 0x103c24085ec9983 0x1f12661c1c70392 0x24ca662c851060a) (w 0x36c3cd4cc78b06 0x8541b54cc981c2 0xbac6214ccb8422 0x2642667cccb199b)) (q (w 0x1ec43d185f903a6 0x18741b4883c9323 0x2f7c5ae849086d3 0x43c10b4cd18c76) (w 0x1e12087c27f100e 0x2d945a84cd389d6 0x223419c85ad055e 0x228a5b2c1e716ea)))) (q (q (q (w 0x17942484cd58962 0x3366615829899af 0x2782553c1e7154d 0x300266dc4eb09fa) (w 0x12c43d54cdd86b2 0x2f7c1a54cdf896a 0x4844fd434b89e6 0x6c44764121824a)) (q (w 0x1ecc2d6899093f7 0x2fdc55b8a9b176a 0x8cc3cf83890702 0x337c25a8a75089e) (w 0x256c313836d13f6 0x31f444b8b6b0b32 0x3372119c4f30c3a 0xf642be43818b76))) (q (q (w 0x27ea227c5b903ea 0x16e630e84f318fa 0x32a4c8c4650a8d 0x11ac2a34a9b813a) (w 0x33761668028976b 0x834656804f0f19 0x1a2c19086b10fe2 0x46c08c85f903a6)) (q (w 0x2abc30888431952 0x9ac30e8c7d117e 0x338625987ae8643 0xbe4481842b0642) (w 0x1c9c4354321837e 0x74c10686b112fa 0x1ebc42180510bf2 0xc8442d8c730d7e))))) (q (q (q (q (w 0x166445f881d04d6 0xc860df82f91206 0x33342c18c891995 0x31b45578c730c1a) (w 0x322663689e08d7f 0x79c671c2050569 0x180406d827f19cb 0x23d417c837099cf)) (q (w 0x46430e8a8a86e3 0x33ae5d184f319d3 0x1542676c5e50695 0x18fc63e8cef8712) (w 0x1bf4677828e99e3 0x33c42f2834b0922 0x17944494cef89e6 0x2f4431f8b5d19e7))) (q (q (w 0x33de15380c919eb 0x33da67cc2690379 0x1bf46764cfb89e6 0xea2676c4f318fa) (w 0x2c4c44b4cfd881e 0x225c1f88cf29627 0xfc62798a750aa2 0x30d6136804d1869)) (q (w 0x52417589fd18ed 0x33ce279895b112a 0x43a67fc5210a9d 0xbe414c49419282) (w 0x74c2ac859905d2 0x1c9c3af89f90aa6 0x17cc2fe86090eaa 0x33562568cd49a03)))) (q (q (q (w 0x240c17c859910d5 0x21ae30e81d30c7e 0x2cfa680cd011181 0x2cfe2f88bd503fe) (w 0x2c5a4fbc9f70b55 0xfd2681cc0f1796 0x1841fd4d0580c2 0x335e66b863e9a0f)) (q (w 0x2002596c25b1659 0x34044214d09848a 0x340640e83250446 0x16642e285ad142d) (w 0x336a685c26b1206 0xdcc19c8d0b18da 0x1d7c3ad86ed0e8a 0x3404438826b0c12))) (q (q (w 0x12b42fe88bf0be2 0xe2c45f4d0185f2 0x1d544fc87270b32 0x17f42f986090ebe) (w 0xe2e2568d0112a6 0x210c06084b50f5d 0x24621c5c38b095a 0x284a1e0c5af0782)) (q (w 0x2a141c540dd81ba 0x9ac3b4438b895a 0x329c17c89b092a7 0x26c6135861d12b6) (w 0x1d143af86ed09e6 0x211a509c65f0eb6 0x232c27980c10d16 0x31f46798550994f)))))) (q (q (q (q (q (w 0x13cc30e865f0182 0x197c1b4878699e7 0x32cc1ae8bd486d3 0x1c9c45f85f103a6) (w 0x1e1e060884286bb 0x1d543af89f906ba 0x18742fe85f10c12 0x1e1a1aec4ad117e)) (q (w 0xd7428087d10876 0x18243af89f90716 0x1ebc2fe88bf0be2 0x280a1aec4b5095a) (w 0x8cc4394a038902 0x1e9406088389a03 0x18243aa868b0466 0x13cc2fe8d010be2))) (q (q (w 0x26c2119c4ad150a 0x1d7c3ad86ed0e8a 0x13cc2fe85f10c12 0x26c467987b09363) (w 0x197c1ae823306da 0xfca119c4b506ba 0xb2a1aec3fb006e 0x12d43d949b181fa)) (q (w 0x18243aa866d194e 0x23042fe88cb0be2 0x21d2653c4ad0466 0x17c43048ca71426) (w 0x8cc46085fd1196 0x19b42dc4233895a 0x1406e8b668b73 0x2d9e19d8b610d7a)))) (q (q (q (w 0x1b6a653c0c90e8d 0x9b41c346db8352 0x1e1c2568cb0870f 0x17f4304875f13f2) (w 0x12b41c588bf0be2 0x5ac05d87d09963 0xed645f88c3076a 0x3b4165827d0845)) (q (w 0x77c1da87f106ce 0x27e435b88bf140a 0x1ebc658878710b6 0x17f4304875f0abe) (w 0xe2c11988bf0be2 0x21aa1c5c4b5095a 0x13cc34543b5950a 0x21cc1da88388f0f))) (q (q (w 0x7bc27984ad0b72 0x1c9c3af89f90466 0x17f41c586090eaa 0x284c30442339576) (w 0x2aec2fe838b076b 0x87c19942338466 0x284e060823290d7 0x24a2658c17b1359)) (q (w 0x8cc27984b50c4e 0x26c2119c38b1426 0x17c41da492983ee 0x284c2fe84b50f62) (w 0x22b2119c2330716 0x8cc1c5c8c70956 0x23be4778bd4876b 0x26c62c189330769))))) (q (q (q (q (w 0x1852509c4af0f55 0x225a680c2d50b06 0x32943d043218642 0x33ce2dc8cf2994b) (w 0x160c6798a6b0f71 0x33ce25989b10466 0x22b4685c58314d5 0x26c64d8823319e6)) (q (w 0x284a679cab30f71 0x338464d4a138956 0x34364d883b51426 0xc8428086bf19b5) (w 0xed44d8836d1936 0x62c3bb43218c3a 0x26a441f4c9b8306 0x32b464d84ab114a))) (q (q (w 0x46c1d48ccd181a 0x2bc05f80bb0232 0x33443ff840305f2 0x225444b8c7d0c7e) (w 0x2abc1b684931206 0xc8430e83b50c22 0x1afc2558c6e8237 0xdb428084eb09fa)) (q (w 0x46c05d886a8d7f 0xc8435f88950c7e 0xed4557836d0c3a 0xdec4a282168237) (w 0x3432190c183060a 0x1afe1da865d0236 0xbee35f82fb0769 0x27d43ffc4ab10d9)))) (q (q (q (w 0xed417d86bf03de 0xb643ff42fb9362 0xbee35f83b505f6 0x21c44fa82d903dd) (w 0xed435f82fb1226 0x33ac0f742fb9362 0x26c43348ba319f6 0xa3c2d543b585f6)) (q (w 0xed41198cf28b57 0x23a40b389a88d7f 0x21ec30e884d0aa2 0x1afc2dc80c119da) (w 0xed446882fb09e6 0xbee17d865f0466 0x179464085730951 0x253a2b9c6570cb2))) (q (q (w 0x287c47045b981ea 0x2f6c55188768d7f 0xb5c58388e1119a 0x22a428e830090d7) (w 0x23a625d84bd1186 0x2a7c45484b71185 0x23a43da80f50b72 0x7dc38248e988fe)) (q (w 0x21242cb80bd015a 0x235445b80f510d6 0x12e426588c290d7 0x244e5e283cf1152) (w 0x179432b82bf174d 0xeb44d149458cc6 0x136447088771092 0x2e242e58231163a))))))) (q (q (q (q (q (q (w 0x251425083d517be 0x20ac331851d119a 0x1c1447488dd0b1a 0x244e489810301f6) (w 0xc04160864b1865 0x230c25c88a90583 0x237443587b51226 0x22dc43088d511d2)) (q (w 0x17e40e98a6e90d7 0x34442488cd04d6 0x12ec46e85cb10ee 0x2e0246ac58b0b12) (w 0x74c36f872b0eda 0x1b7e2fa858f0b12 0x28340fe864d14f1 0x1b7c424859704a2))) (q (q (w 0x233430885cb10ee 0x2c1c47080f50abe 0x2fc416446df85ae 0x1844097864d094a) (w 0xb5c36f84d308fe 0x4c236fc0f50abe 0x162c16788490be6 0x4c62fd88610b1a)) (q (w 0x263c4248753140d 0x162c53485610516 0xeec2fd855f0b1a 0xeec09880f5094a) (w 0x1b7c46e847f094a 0x22dc46a87b501ea 0x2182098c86b10c2 0xedc58e458d945a)))) (q (q (q (w 0xa8453c83c90e0a 0x12f4454847f146a 0x1b7e28e82371056 0x1fdc5ba81710d7d) (w 0x162454f8101057e 0xb44424851d0b1e 0x237423f82d510ee 0x2d2448c45898dbe)) (q (w 0x32442485f3119a 0xa8453c83bb0e0a 0x17ec25e88a908fe 0x1ed42c48ba711ba) (w 0x230c28e82370b1a 0x218445b858b0262 0x6fc571413190d6 0x8de5558a0b16e2))) (q (q (w 0x15d22c4c66f0d1d 0x143c29c458d8afe 0x1afe56f88448b1f 0x14e236fc2dd1451) (w 0x1b0c5758aed03b2 0x766424810d0006 0x18640ec833f11f1 0x18dc4a585d90ba2)) (q (w 0x23dc3a2871f0c62 0x1b9437486eb11ea 0x9ac3d3837b0dc6 0xc2c0c184e10dbe) (w 0x43416f8839138a 0x198c42141d985ba 0xb743e1884f03b2 0x1be60f086f88dbf))))) (q (q (q (q (w 0x23243fbcbdb117d 0x182c36f8c531057 0x21ae13583208dbf 0x235a454c0f50595) (w 0x166c2e241d783ae 0x139c30f8c7c9187 0x21ba273c4e70a8e 0x7242f648d58466)) (q (w 0x10416548e9838e 0x23e628a84e68083 0x187c489c517150d 0xb3411449458cda) (w 0x2a54119884c8453 0x18ec1948c6a9297 0x19b427989b10c7e 0x268e336822903de))) (q (q (w 0x26c462b88850731 0x8a40f7823309e6 0x20c2114c66d1346 0x322a4d1c23318ae) (w 0xab4336894b1982 0x14d41b688d109e6 0x268c11481670f72 0x13cc66e8c570466)) (q (w 0xb3427980288453 0xa4c07d884a8053 0x252e3458c349097 0x1e2c45989db09e6) (w 0x19b442588410f5a 0x212e39280290452 0x32a4d1c3c90941 0x276c4a549b19712)))) (q (q (q (w 0x21043d6878b1166 0x212c279824b1362 0xa4114866d0e4a 0xa3c442840e8497) (w 0x26c4279832b0356 0x19b400a881916be 0x19b430e8cf08e4b 0xa4392824b09e6)) (q (w 0x2c8a014c9450452 0x15ac5c842298e4e 0x15ae56784228497 0x2e6a392c51b1345) (w 0x6c411f484b8a36 0x4c1ef40298052 0x146c6144945887e 0x268e0cf81049297))) (q (q (w 0x237a503c0070209 0x173431b48df8b9e 0x13b450146338c66 0x283618881409407) (w 0x7ea4a6cb611299 0x6cc04b41fb8a3a 0x28a665c884c943f 0x29be3bf8061107d)) (q (w 0x9de10a821b04ed 0x128214dc30f0535 0x182253cc3a70752 0x17c43ab8729148a) (w 0x1c9c2e88c08948b 0x1dac2f8877d0c5e 0x1c043044a45948a 0x1b8c37388f50eae)))))) (q (q (q (q (q (w 0x2a56185895e8e03 0x41a567c2d7174d 0x6144e04ae3813a 0x7140e485789693) (w 0x2d325cdc819079e 0x2102604c52b0a4e 0x7142be4c0d8466 0x2f6c4104c358392)) (q (w 0xaaa635c83518af 0x87c0e181c70426 0xaae5ed87508387 0x2c1c6354c8b8e0e) (w 0x1c2c58381c30ea2 0x70e00a80110016 0x326e30e847f11d1 0x1c2c62b8cc1906a))) (q (q (w 0x440e182dd0ea2 0xdca0e1c0150016 0x28144104cdd860e 0x1d4456486d90d6a) (w 0x5438581e70182 0x31da675c0110016 0xce46358d0d8cba 0x1d442af821919d6)) (q (w 0x1c2c3cf88310182 0x31ae008800b002a 0xe8c41a8bdb0e0d 0x1d443858c6b0e42) (w 0x2c00888310182 0xed2635c79f002a 0x315c41a8ceb926a 0x3043a88c6b104a)))) (q (q (q (w 0x1e7c41881c31032 0x4400580150e16 0x315e64d87188387 0x2c41a8c6b8466) (w 0x1f82687c0150022 0x22a4390834117f2 0x71c00a8d118672 0x344e0e280110016)) (q (w 0x9fc68ac0c11001 0x134c06687210566 0x2c00a851d146a 0x11743874d178022) (w 0x1c8268cc75b0e8a 0x147468b84d30bfe 0x1d7c36e8d19103a 0x54008800b0e12))) (q (q (w 0x207451687209a2f 0x182425b85ff1a33 0x15dc2d68d131a2e 0x2c38481c9038a) (w 0x343c2f780150022 0x441ee4577904a 0x1c2c2bb81c9038a 0x54008800b104a)) (q (w 0x15de1838a9487bb 0x5454ac4b10e11 0x343e40c80110016 0x640e083911a31) (w 0x185c06080bb0ea2 0x17bc008800b002a 0x147426981868723 0x15dc1c884b7103a))))) (q (q (q (q (w 0x8645fc8c9b106a 0x54005870b043e 0x7140e38d110022 0x4400580150e16) (w 0xe4628e880a830f 0x2c38481871a1d 0x30420c3c0150022 0x12dc40e880b8a3a)) (q (w 0x152c20e840e9a1f 0x2c68787089a23 0x61c0088b85002a 0x188c661418787ba) (w 0x61c258881887bb 0x4400580150e12 0x17442bb862e830f 0x1d0c47b87570c12))) (q (q (w 0x166c13588c30e82 0x4400580150e0e 0x2c00a870b0bde 0x241c4b14cc38022) (w 0x1c841a089638fc2 0x7140e383391152 0x4400a800b0e32 0x2c4b187189a1f)) (q (w 0x20724b1c011002a 0xde40bc836b03f6 0x17fc304875f0dda 0x1c2c10f8219055a) (w 0x5400582330e32 0x129a689c14f0022 0x1c8445480f50ca2 0x7140e389631a26)))) (q (q (q (w 0x1c2c1198d0f0e32 0x17c4008800b002a 0x1c641e7870704d6 0x16b466188350466) (w 0x4400580150e16 0x30d2328c187104a 0x2f6c68a48a9879e 0x206411988350e0e)) (q (w 0x20940c386511152 0x4400580150e16 0x544448706830f 0x2bca328c0110016) (w 0x258e304875f13f2 0x15dc06087510e0e 0x20d42f781870bf6 0x2c00a870b0466))) (q (q (w 0x30d63cf81c30022 0x3d42698bbd0949 0x15dc4b14bbd88fe 0x103a661c5f30bf6) (w 0x330c6604d0f9622 0x2c38c870b030e 0x34544108011002a 0x330629584a6830f)) (q (w 0x330e293852b081d 0x61a689c34113c5 0x61e3cf81c3186a 0x2c00a85950e0d) (w 0x18243af85f30022 0xf7a0e1c5f30c06 0x11942074c35887e 0x152c2a784e509e2))))))))) (q (q (q (q (q (q (q (q (w 0x29ce2788a729a2f 0x345c2908517081e 0x2f8c4184d178cce 0x61c3cf81c31a33) (w 0x70e0c3879f154a 0xc9640083251a11 0x70e3cf81c31a29 0x2a96333851d0a9d)) (q (w 0x220253ec2d314f9 0x100c1ee4d158622 0x34640c343dd880e 0x346625c84b70f3e) (w 0x20942bf86650c29 0x1e7c0c381c305be 0x13fc06880ca8c2b 0x12442648b11081e))) (q (q (w 0x12bc38c847f11d2 0x2c00a8615021a 0x2ec3e04d1b8022 0x1d4438388810622) (w 0x226c25d879f0182 0x4400580151a36 0x346e41a8d19102a 0x20941d98cc30601)) (q (w 0x12ec25681c30e32 0x330e008800b002a 0x11fc58883dd081d 0x185425787190766) (w 0x5468d8cc31062 0x346440a80110016 0x18542578c569a37 0x2054008800b002a)))) (q (q (q (w 0xc0262bcd1b1a32 0x2e8420788a90896 0x1c640e18cbf104a 0x226c11984bb1986) (w 0x2c00a8d1b18ae 0x22a668c88150022 0xc62b180310ac1 0x284237ac6f50761)) (q (w 0xb3454144db89b6 0xb6c1924a118e42 0x30843674325852e 0x7bc5cd4c218d92) (w 0x30844b04b9b8afe 0x1cec41085f903a6 0x5419287511736 0x20d408680110016))) (q (q (w 0x1832192c73b153a 0x22a440e89618cde 0x2e6c2bf83249737 0xb6c16a87510e42) (w 0x54008800b0c2a 0xc96454881d174e 0x32a30ac27f1925 0x1c6423f849109ea)) (q (w 0x1cb40dd83ad0966 0x33bc41a859b0c2a 0x1c84454881d0cde 0x1d4416f874705aa) (w 0xc943848aa305b6 0x4400a800b0e0e 0x2e6e0cf8a7a864b 0x128c2508105186a))))) (q (q (q (q (w 0x22a4629881c986b 0x324e20e854a98af 0x188c0ac8d1114f5 0x23ec32984a306d6) (w 0x198c28e86590462 0x2e3a65fc21f0432 0x2c00a870b0616 0x32fc4004b8f8022)) (q (w 0x1c2c454881d17b6 0x440058015064a 0x32fc1c88834997f 0x315c2bf8b8507aa) (w 0x54454881d0e0e 0x15321c8c0110016 0x272c207815909ee 0x14742da8a8f057e))) (q (q (w 0x2e8c33488f903f6 0x7140e4857d043e 0x13de28e854a82b3 0xc2c3f081930f81) (w 0x59c1bc837b0682 0x13645c786368a9b 0x8c4390854d09ee 0x17d42cd88a9103a)) (q (w 0x23dc3768bdb1002 0x16b4461874b0e82 0x2c00a870b04d6 0x20d433183250022) (w 0x1c1c1c8857d02b2 0x22a440e81c9038a 0x440058015064a 0x222448588c282b3)))) (q (q (q (w 0x198c40e439184d6 0x12cc38444f79152 0x56440c81871866 0x2c00a832509ee) (w 0x31c19a41598022 0x200410f82131a12 0xc2c0bd89fe89ef 0x18de26c84f50032)) (q (w 0x1b8c3f588f516f5 0x15442a3854d0a4a 0x4400580150e16 0x160c31b8c07030e) (w 0x79c3318c5307ba 0x13dc168872104d6 0x1cec0c388a9103a 0x54192870b02b2))) (q (q (w 0x17d42cd80110016 0x20d41558297106a 0x2c00a83250e16 0x33ea0acc8210022) (w 0x52467a42ab8cd2 0x13cc67680cb0aa2 0x541f282ab07bb 0xc940c3810d0016)) (q (w 0x20740ac86691746 0xe1c3b042ab9152 0x1e1c0e981a90d62 0x61c08687510196) (w 0x440058707064a 0x205453583f1002a 0x20740ac86690556 0x16ac66b42ab9152)))))) (q (q (q (q (q (w 0xaaa192c4f317a2 0x2e8c1098325054e 0x22a440e81590cd2 0x564635889a82b3) (w 0xaae00880150016 0x71c00a85ff1421 0x71e0e280110016 0x1942192c4e50a95)) (q (w 0x18243aa88f70c2e 0x226c41a85ef038e 0x4400a800b02b2 0xcd417c847f11d2) (w 0x71e109821f0556 0x304109c4b50e8d 0x2c0ac889b043f 0x32c227bc011002a))) (q (q (w 0x3043cf454d8616 0x2a7c4d18d168b57 0x91440a82cd08fe 0x20742d5810d097a) (w 0x71c0ac889b1152 0x5400584f70e32 0x166c52241c78022 0x226c2488707075a)) (q (w 0x4400a800b02b2 0x1394687424588fe 0x22a440e88fd048a 0x12f4384424588fe) (w 0x20d418582450b57 0x1c2c0ac889b0556 0x13dc38c81c7030e 0x2c00a80110032)))) (q (q (q (w 0x98c0f58314838f 0x71e06381c683d7 0x56444d84b5030d 0x91600880150016) (w 0x103a109c1b10425 0x90a131c4f109ca 0x7160e481c5087e 0x20741098d171529)) (q (w 0x2c0ac889b1152 0x7261228011002a 0x158420b861903ad 0x2e043fc8a450ab2) (w 0x1c9c47b898f17f6 0x1d543a9859b0aa6 0x1cec2fd86090e0e 0xc1c25e88150602))) (q (q (w 0x17cc407870b030e 0x30441dd81c70ea2 0x20d4454881d0a3a 0x226c0e487191936) (w 0x4400a800b02b2 0x75e1aa8658838f 0x1c940cf85bd020a 0x4400a8d170602)) (q (w 0x147451a847f0432 0x11240eb42138cce 0x199c28e83df186a 0x43410985aa83af) (w 0x56444d81c90e32 0x71c00880150016 0x98a0acc8a9103a 0x2a94412854b038a))))) (q (q (q (q (w 0x5643cf81c30362 0x207428e81c70cce 0x2c0e487191152 0x29e4005c011002a) (w 0x14bc25441598a3a 0x2c1d483a7038b 0x5e43c287eb120e 0x102c0ac89e10312)) (q (w 0x124c0058401080a 0x1fac48381c4838f 0x7260e389e6838b 0x2c1d483a70949) (w 0x3d465587508427 0x12ec3c280c10176 0x10140ac89e10426 0x84e005840b0802))) (q (q (w 0x45410cc52f0209 0x184425084a5057a 0x17b4109880d0cba 0xeac0e486e512fa) (w 0x100420283a70816 0x72630e800b0752 0x2c1d483a70161 0x90e25d87468427)) (q (w 0x10140ac89e10426 0x916005840b0802 0x98e13f83071881 0x1e1406680c10ea2) (w 0x1c842ff84bb094a 0x71c1d483a7048a 0x1004202815913c2 0x72438b800b0816)))) (q (q (q (w 0x278c26c86d4848b 0xdd437288f70922 0x1302155c5f7060e 0x41218ac2310516) (w 0xaac3a883150182 0xe9425084a50a5e 0x1c5c0e383a9074e 0x1014122880d0392)) (q (w 0x71e00584010816 0xd043f5852f14f1 0x226a0e4c1c70016 0x129418a80f50486) (w 0xea41d381c90e42 0x1004202815913c2 0xef20e4c00b0816 0x724645424597b6))) (q (q (w 0x1c841a081c48393 0x124c1d483a70426 0x4120e2c1c70016 0x14bc58385ed057a) (w 0x12ec25084a5101a 0x1c5c30e81c50e8e 0xeac0ac89e10392 0x100420283a70816)) (q (w 0x12920acc00b0752 0x2a8c16a8a790432 0x2c5c08683a9074e 0x1004205840502b2) (w 0x30c43c241c58016 0x56458b8665038a 0x2c200840b080a 0x31bc6828760838b))))))) (q (q (q (q (q (q (w 0x102c229845d08c2 0x100420283a7074a 0x166c44f41c78016 0x1c5c109c7070393) (w 0x1c7c29c816d1a06 0x14140ac87550eba 0x1d440e3852f0fd6 0x14744f089670182)) (q (w 0xea42058401080a 0x17fc304800b074a 0x1d4407a85f30e42 0xea41d380c1094a) (w 0x90c0e2889b0016 0x14744f081c51136 0x2c20084050816 0xea41d384a102b3))) (q (q (w 0x15fc5ca41c58016 0x209c1098754838f 0x10140e28b4f0bfa 0x84e005840b0802) (w 0xc4460784f50921 0xea41d287071102 0x2c2058401080a 0x86444987168433)) (q (w 0x86600583a9074a 0x28cc46f85d70ad5 0x1c1c2cd81d30da6 0xea424884d90bee) (w 0x31ca121c00b074a 0x9f413f87210c72 0x2f8c58b42ab8756 0x102c202840110d6)))) (q (q (q (w 0x32c15583bd0016 0x90c38b85010032 0xa5c1d483a50922 0x1004202821913c2) (w 0x1c5a121c00b0816 0x90c44d82330426 0x100420281c5169e 0x2d3a109c00b0816)) (q (w 0x101420581c5043e 0x84c3a8800b0802 0x1cec2bf8578843f 0x90e1d581df03ce) (w 0x2d6458b82951545 0x73c5a888d70826 0x2b8439a87450aae 0xe6c36b86d90e4e))) (q (q (w 0x2c20084050816 0xa5615685f50b36 0x28fc0e781d516cd 0x2a8c385826b067e) (w 0xac406d878505ba 0xe6c38282b509a2 0x2d3c30282130ea2 0x71c39d8243038a)) (q (w 0x10142058c6f055a 0xeac00583a70802 0x186c2f6828d052a 0x176430b85d70c32) (w 0x166c10987510752 0x71c39d87070bea 0x31bc10f880d055a 0xe9c20084050816))))) (q (q (q (q (w 0xad2146c3ab0016 0x1b041428123092e 0x73c0ea84d1000a 0x16c42b285590786) (w 0x133c36e898f0e52 0x28cc3b887650ed6 0x71c39d828d0aa6 0xe9c1cd87050486)) (q (w 0x203438385f50b36 0xab41d58c6f043e 0x10140e28b4f0c0a 0x48e005840b0802) (w 0x16342bf86450c1d 0x5140b18106838f 0xfd419a80610292 0x1d84229821104a6))) (q (q (w 0x2d6416282c3160a 0x1c2c323864918ca 0x27840e285cb0c22 0xe9417781c7174e) (w 0x1d44168828b0bda 0x10142058c6f0426 0x2c1d383a90802 0x2f540e58a0b0756)) (q (w 0x1ca43a281c70e76 0x185c519876b0eda 0x1c84168828b0bda 0x1c1c2cd85f50246) (w 0xe9c1d5821f101a 0x10142058c6f0752 0x84c3a8800b0802 0xea41d289670c4e)))) (q (q (q (w 0x12bc4f041078016 0x1c5c06088930e8e 0x2d3c1d483a5020e 0x1004202840b038a) (w 0x41e10987510016 0x41c06084b30e8d 0x100420281c5169e 0x1d42091c00b0816)) (q (w 0x2d3a091c1230432 0x48c4f081c50956 0x2c2058401080a 0x6641bf4107820e) (w 0x146c5f241238a46 0x71e28a8be4838b 0x139a0e5c1b11259 0xf454142138cbe))) (q (q (w 0x86614582cd05ea 0x87e05680bd0e31 0x90e07380f10e31 0x41a129c663187d) (w 0x1f2400b828d801a 0x154428b829588d6 0xaae331854b110a 0x18ca15ec0571959)) (q (w 0xbbe37282cd91ee 0x18ca18ac9ad0b36 0xc2c0bd8335937a 0xe6e0c589c086ff) (w 0xeae0f38553147d 0x298220bc1e71435 0xa5c0ee427184e2 0x12a61358cdc892f)))))) (q (q (q (q (q (w 0x153c27284f11289 0x112c25344c18a96 0x1445ab444b8892 0x13fc276800c89cf) (w 0x146e1ea8a5489ef 0xa622abc5531035 0x27e44bd45618622 0xc4c2d186328ad7)) (q (w 0x19e414486708b1b 0x254a144c3b10de2 0x5fc1bd43b18616 0x74c2ab45a38616) (w 0x16ae3368cee8aaf 0x3c04380650125 0x26c44fe81b50456 0x266c31081490666))) (q (q (w 0x2d74279863b0c86 0x109c20d83ff1712 0x147c2528b5f0696 0x19623f85ab0946) (w 0x85a049c5150149 0x18a2115c27f1842 0x13d42a4460f8bae 0x2c1c5d388c88a93)) (q (w 0x2ffa314c5350c43 0x15b4547463782ea 0x147432b8653057e 0x2e1415f86588c73) (w 0x17941eb8a9f0542 0x14743318c330c72 0x291c19a4639974e 0x166c26c84f90c8b)))) (q (q (q (w 0xfb45a688450a8e 0x1f8c5c2844902e2 0x213c15f81010cb2 0x188c30e8a9f0542) (w 0x147433185e507ae 0xb5441c82ad138a 0x112c2de4647974e 0x194c225c365057e)) (q (w 0x2e9c31c86470cae 0x191e629851d0cc6 0x46401381470195 0x9e21684910906) (w 0x19261ff84070a05 0x19465a083c90019 0x1104338c41d1699 0x13844af46d5898a))) (q (q (w 0x20e45148aa28de3 0x20e45148a508e0b 0x321c64b47098c0e 0x66433484f3183e) (w 0x291c16687408e17 0x152c22984f516b2 0x21142cd85251332 0x32e40cc870b109e)) (q (w 0x11a45a642cd974e 0x45c484470b88de 0x30ec31b473b9096 0xbbc2d14637936e) (w 0x1d763318c5c85df 0x107c41f86371221 0x4642a8476188d6 0x27141a087610f0f))))) (q (q (q (q (w 0x198c4228607021a 0x15423b0c6630c22 0x1c223e0c1af0e16 0x198c3e0877f0ec2) (w 0x14843f18b4d09e2 0x2f9a384c5250a2e 0xd04342476189e6 0x69422987e3148e)) (q (w 0x1f062a585470332 0x1f0c322816b0fc5 0x1f0426c84f5059a 0x9ac3b0884f0b36) (w 0x20dc38488451972 0x1d42166cba718e6 0xb32384c0f301d2 0x12ac41f42cd8cc6))) (q (q (w 0x1f0625588408ec3 0x15f23e4c5b50af5 0x181c38247e197b2 0x1bb456c8b708e0b) (w 0x2d4439987390b32 0x180c0f3826b0aa6 0x134423e85e08ff3 0x2be45ac45e1850e)) (q (w 0x1cfc5918049101f 0x1594398898f0e4e 0x178400283c316a6 0x166c2fa83ab03aa) (w 0x180c0f3826b0aa6 0x2bb464240058dde 0x142ec8619056a 0x1b0c4df884101ba)))) (q (q (q (w 0x7542d68b610d7a 0x166c1d58733039e 0x9ac2a980030bea 0x210c424860303ce) (w 0xcfc19d8339059a 0x4344e283410fc6 0xcca002c2dd1972 0x84410d81bf0176)) (q (w 0x31b46868529169a 0x14427865d16ea 0x157c19c83410fc6 0x4344e28cb905be) (w 0x122c2f6400585ba 0x3334158889504fa 0x16b43718a1711ea 0x187432e87f906f2))) (q (q (w 0x9ac05d895f0306 0x213c2af8b910c02 0xb344218cb905be 0xb84002c00503ce) (w 0x213c583836d055a 0x86e61982fa8093 0x213c32e8049108e 0x2ec6674049908a)) (q (w 0x197430882d717f2 0xb843084333909e 0xccc427865d0757 0x17b412584a48667) (w 0x160a125c2b9057e 0x2d3458888f107aa 0xdf444a81bf09d6 0x2004125833311d6)))))))) (q (q (q (q (q (q (w 0x1974308860d0c3a 0x3342125c47f109e 0x149c5a68ba109fa 0x11fc1258b7518da) (w 0x92e427865d0c3a 0x19743038ac51221 0x33c465242b9909e 0x2c1c30e865d05b2)) (q (w 0x3f424d4333909e 0x20dc1f887510596 0x27f40248149018a 0x16f412a83331072) (w 0x2dd412588410afe 0x120c2f5861d0c7e 0x328c4998a170572 0xed4427865d18da))) (q (q (w 0xae6427824b1082 0x211a199c4af1389 0x32e4002811b0afe 0x210c19984af0f42) (w 0x92c420865d09e6 0x213c5838933108a 0x20dc0248838800b 0x1444a835f11d6)) (q (w 0x213c32e88010572 0x29e2002c24b1082 0x12626a80ff01f2 0xb8208dc0070195) (w 0x2a6a125c0ef0202 0x2e2403283dd0166 0x1c2a032cba30cd2 0xae62a585510a2a)))) (q (q (q (w 0x13a44a584f91699 0xb8215cc1a90572 0xf9416685830c72 0x12cc3d043338c1a) (w 0x10fc338437d859a 0x18441c2854f17ba 0x194c47d86230942 0xed6337851d0cb2)) (q (w 0xa821bec37d1081 0x14742f283d7170a 0xf761c2854e8787 0x21a4385841d08e9) (w 0x16d42b68bdd0a9e 0xf0c32b8583070a 0x14743378c53174e 0x2b543f143f1876a))) (q (q (w 0x2e72245c33906b6 0x93c50f877f009a 0x16f41dd83ef07da 0x2f3c2f287250542) (w 0x2d4439c86dd0916 0x314c6198ab5108e 0x1e84337884507e2 0x191c41b851d059a)) (q (w 0x23aa150c3b50b5a 0x16b446b8655044a 0xfc61b68704876b 0x1d9224dcaa31099) (w 0x1be22f0c77114b2 0x204459e4671850a 0x6ac15546f983aa 0x20fc421870589ea))))) (q (q (q (q (w 0x1e8442084b3095e 0x1fe6426849b05be 0x263c2458a9916a1 0xfc4426481191ea) (w 0x205627f895087e3 0x179460484b9107e 0x210c33286550cb2 0xfc43d087f90542)) (q (w 0x2ee4250484b909a 0x224e32b85e50c1a 0x12e4454cc33107d 0x93c449852b0b7a) (w 0xa8442186651096 0xfc43d0884d0ff2 0x1722127c84d0706 0x1d140468387157a))) (q (q (w 0x134136868d0d6a 0x12e44548846811b 0x23436c83838916 0x5cc127866508c2) (w 0x21343fc82a11086 0x23ac19383f10f42 0x80c089408d9002 0x1d145ea82038b92)) (q (w 0x166c36b86d90e4e 0x211c4228ad50bea 0x12e441f80050afe 0x199430680d502e6) (w 0xfc43d082a11086 0x2c42193c84d0ff2 0x15c3a88087090e 0x114c04c80951636)))) (q (q (q (w 0x93c25c883f064e 0x1fe41508843029e 0xce41f887a1109a 0x1dfc03881a706b2) (w 0x23640088eb011a 0x23434888f50705 0x1fe415088430cca 0x2361f887a1109a)) (q (w 0x172430b81eb1111 0x2b542cd8811068a 0x1d146198847108a 0x1a5c47b88f5131e) (w 0xdb442486930d22 0x20fc00281370cca 0x210c1f887a10972 0x25642687f90542))) (q (q (w 0x1cb43a582030ab1 0x188c40a8b4c83d7 0x1b7415a827d0bda 0x180c2fa859b03d6) (w 0x21145c8855303ce 0x11fc6198b11108e 0x12e441f8095000a 0xa8442181730cca)) (q (w 0x1e8406a884d0ff2 0x185c5e4409587e2 0xa220b9c47f0c5e 0x82c59e81cf008e) (w 0x17045a38bd51646 0x178436e86b70e52 0x166c0b987710ed6 0x2e440f386030bea)))))) (q (q (q (q (q (w 0x20ec6198847108a 0x35415680051092 0x298418c823b107e 0x69c1ca839705f2) (w 0x117422c84610efe 0x1994400808d012a 0x21343fc82a11086 0x23612783f10f42)) (q (w 0x213404686ad1545 0x9640a28162811b 0x64432c839514c2 0x2343f1835b0a5e) (w 0x21343fc86651002 0x115429c408d849e 0x163412e871f12ca 0x2d4426787330e6e))) (q (q (w 0x138430c861b076a 0x180c0f385530b36 0x33406a893c812b 0x104404a8a32828b) (w 0x20442828c090eca 0x2004424883b0fae 0x210c0be84e10cca 0x142fa88470542)) (q (w 0x11c0258288812b 0x16c415a81131646 0x104436e869b0e52 0x2d343b8876b099e) (w 0x185c3118a330eb2 0x154c0f38603012a 0x211442385f50b36 0x12e441f8b111866)))) (q (q (q (w 0x212441d847f028a 0x1427084930cca 0xb7c3d0817d0d5a 0x210c04687c30936) (w 0xdf4023c84d0542 0x14845a6408d909a 0xaac2a784c509e2 0x25633281b308e2)) (q (w 0x1dfc0a2c26d166d 0x211440886af012a 0x20fc619884703ce 0xb343d08665011a) (w 0x19620b9c84d0d5a 0x1abc1c2898f18c6 0x1484232820b0a9e 0x1dfc5a6826d009a))) (q (q (w 0x79c422809511fa 0x23441f8c33108e 0x1ab416687a10cca 0x5cc31185e5109a) (w 0x2364268aa31086 0x2a8c16f84af0f41 0x21340238841011a 0x29c41388a80808f)) (q (w 0x2562e889d0811b 0x128a0b9c0bf0e11 0x26541ef41eb9812 0x2514253420390d2) (w 0x93e6128b588477 0x9c623289771699 0x7aa144cb111699 0x210423f841d02e6))))) (q (q (q (q (w 0xa8625d84ad0f42 0x12c4420847f11e1 0x2d3421f8465107e 0xa84421841d09ca) (w 0xc662768b4c8543 0x1dfa193c8fb11e1 0x13642388845131a 0x195c19c8005148e)) (q (w 0x5ec2a086d50992 0x11c41c84e90f86 0xa8442682cd0f42 0xdf6272884286b3) (w 0xdf45a684651931 0x210c16687a1083a 0xc9a1bec2a1109a 0x314a1c1c443087e))) (q (q (w 0x20fa1dac3e5170a 0x21a432983b506b2 0xe0c5a684c9132a 0x210c2a0837d1082) (w 0xa84426841d0daa 0xdf607780a486b3 0x21340028453049d 0x93e15080471072)) (q (w 0x19221dac4af06b1 0x14d400286270176 0x21341da87a106b2 0x18456543f18542) (w 0x1db43a2824e8937 0x166c24d8a470c66 0x13642398477108a 0x141ac8535083a)))) (q (q (q (w 0xa8442680471072 0xed43d089c507e2 0x93e150884d106e 0x1afa18cc41d0631) (w 0x60c00288491076 0xd6418c87c3148e 0x11c41c884d000a 0x1a0415943198542)) (q (w 0x12542ec86170dba 0x319438e8a890e96 0x1442285f50b36 0x119c3bf826f0c0a) (w 0x20e436a84d908a6 0x11c18c8443049e 0x1d84150884d06b2 0x2ec3d0424f86b2))) (q (q (w 0xc64324824f0312 0x1431380471072 0xd6429a82a1109a 0x10745bc8c10849f) (w 0xed621f8c108633 0x1b5412783191081 0x1f8a18cc3590a6a 0x6240bc87a106fa)) (w 0x6fb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,548888),(2,136901278269492),(5,163),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,114362699792517),(19,584374197137547174708336033953),(20,139103321989303),(21,896324638614970502),(23,2150187977402460415754767190777865),(24,7261909810680282505964770405498952),(29,126455515504783),(32,7342659925882862485639),(35,106114952658996),(36,8523395679379462021252),(41,21761550277852453192908804),(49,1491011),(50,76473745582602129738465432),(64,67103020796430335752716433),(65,6862963503626974257287),(70,633883637574137173534135525521),(71,58337533764408135539343493),(73,123709756727446),(74,15385147572855914594364),(77,124824616366435576399970323),(82,122060489285782),(83,100067639189659),(84,116010960257179),(88,968389381894627481),(104,99512312578073),(108,14647012062339038109700),(110,14647106643980540108804),(114,9150301217023463555192),(131,9798992004),(132,963870386419859607),(133,1121500773102297223),(135,762648444787428043440544735285),(141,810733705035399303),(144,2150128559605231266784510059003908),(145,8301967165713808564359),(149,67103463518288104782012566),(150,9224371956933029240979),(151,14430101654),(152,7181353014),(153,2150185509078721687468452836917285),(154,1004404982089474194),(159,69521425950599287018160262),(160,1387175209710575669),(162,162730271252497),(168,703178657696796512912180240413),(170,86441664383096057816621070),(171,1387177408733831221),(172,1004420924202598532),(185,968372886200049716),(192,711654512695975969),(195,12886237208),(205,477902286077402023408285507729),(220,11437373174605322534943),(221,1603340847750348853),(222,26296534901074886576562205),(223,139104932700348),(224,66524480462901),(225,10939588632),(226,1013428127752904839),(227,1013430327111729287),(228,229256563826741),(229,1013431976714576025),(235,38219868953354845849667079275635949702),(236,75262458255437407633965085),(237,1603350193733673013),(238,12080947332),(245,7933045819779121856564),(247,1139537711398584407),(249,69822882498108619129757831),(252,139103321907359),(253,139103322169534),(254,126455515504774),(257,8486502193434623328456),(258,1400676115739500597),(259,11400619292548458135574),(263,32038858770779428822024222),(265,139103322226907),(267,1387164214594281522),(268,106115154485383),(269,1153060609539760215),(270,15436406927),(271,963869836328353878),(272,869295344537772182),(273,1139537712271302818),(275,130870204740245898366582796),(276,15385107034411081965636),(277,463926290983346229),(280,140754199961781),(281,16979533911),(283,77380587629335038781726882),(285,569519521498012343342699446422),(286,732892543554561939917777207302),(287,1139516820879048857),(288,8486033757492134617136),(289,7896030706402270937174),(290,8043708269819178000437),(292,9445602261634724921488),(293,7932964744540468797591),(295,995410428694290484),(296,824258249356419222),(297,1121520017038631069),(304,1333121019401314312),(305,309520675531379683284700364822),(306,11806208974138261053457),(312,571996308160240326075376631860),(314,8523301086194899755143),(315,12550807696),(316,12886352016),(317,14021128846212858519629),(324,65894390214817070552875060),(326,981897982155833478),(327,1153060606586691772),(328,69822587354720235020370070),(330,1013429776953229513),(332,169328817643556),(333,11363757363133736697901),(336,995410428694569012),(337,67401599377135244511936544),(341,1121520017038975136),(343,1396149973036613654),(347,9187442420738211446838),(348,77379554458542322947858484),(349,1121523314164293729),(350,62871558931741709610090631),(352,1121523315238314167),(358,1121520014354227252),(364,139104932602009),(369,1116998273120780341),(372,139104060186812),(373,7084410015749225414812),(374,1013428127148531847),(375,309517654212968340239404998673),(376,981889732597473426),(378,106115154485398),(379,16980386002),(381,16980181079),(384,127008492937417),(385,1153060606720876727),(390,6247269392052798159050050571051014),(394,4612140932571649769504),(395,11363757363134139375652),(396,995410430037229620),(398,1139514621721690274),(399,9445872513895646904477),(400,30528955906382802507399197),(401,9150553435095270719608),(402,1153045214564933792),(403,9445804944510825390278),(407,9445872513899069612189),(409,5192913420684402065974827638399028),(410,4612172457769041362976),(411,1135011022027219100),(420,1139547059999326328),(421,1139534414877393096),(422,869299742987010207),(424,8264965591174996852832),(425,69521425837985653746557078),(427,7121271962204766388360),(428,995410428694364212),(430,1044949476249731207),(431,105015642783906),(432,105014904504479),(433,7895918079571503816727),(436,9335065932173631832223),(439,53803323994527478711566364),(440,11474726029915203174432),(443,309515538592784015738666352672),(446,549711574064243395961236652065),(447,4612172457769041109017),(448,1153045213558087855),(449,1153043564827648207),(451,162730137034769),(453,1117015866312949847),(456,4612235518061845159996),(460,9335183041156771029112),(461,1441205211435073553),(463,77380587377136758519431341),(464,123709487759507),(465,139104932520089),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,9445854467611837235352),(472,37783396506511531487526941),(474,122060220801231),(476,112163609419908),(478,119860593524836),(479,108203214751035349178564615),(480,13208400238163696214095),(481,9261342013421342351560),(482,12027664488512367419398),(483,12027736546106405347334),(485,37783433305389451108974621),(491,138003609215111),(494,77379554490082915918536889),(495,1035941177416278150),(496,1035945575462789254),(497,9445858992104333172870),(500,900825484429361177),(501,824256599485046934),(510,15053020595190753755202),(512,923326993851793540),(514,932334193106534532),(516,14020088509751603200059),(517,986377388634980484),(518,828750302635253896),(519,119860593524899),(523,11437512807084491972630),(529,169331569106994),(536,12027736547755672788998),(537,1657384041869484049),(541,1387164214929825821),(542,18445188565120529758305334745335291919),(549,8818579613357780181175),(551,1040455772629491847),(580,936859236700397701),(581,767581162075199117013652242457),(587,11074043957),(590,139104194404535),(596,1441220604597878837),(608,77379738971042148947386528),(609,129661795582611912733114394),(613,15101255830),(614,100617461948569),(616,1396163716931960851),(617,122060220588185),(618,8523395679379461947524),(621,14020088509751603503195),(627,10920936402533539414041),(635,121509860581509),(653,1040455223410835663),(676,1013431975908999325),(678,1441220604597608473),(682,11806208974138932191257),(683,463926291520200754),(686,1603350193599184932),(688,1387177408263913501),(691,1612349146650951735),(693,1950125162796326948),(695,576949881706115761722038304918),(696,130854635397215),(697,9445732883066818846870),(699,84121028665405),(708,136904298733751),(711,106389051208812818512216095),(712,14905446623357811671084),(713,13208765039629252206630),(714,1950122417104281653),(715,824258248752439446),(721,11806479192864883712017),(722,13134644785966536564809),(725,1139534414206214329),(729,33551602663459632861003820),(732,8523364151435908800665),(735,1333122116966621191),(737,13909408048608418054221),(739,1657381293090275375),(741,16711688375),(775,107599010185726956556288061),(778,238051045859381),(784,136901546704992),(786,9445732860525622345887),(788,136904298659964),(793,1711436585126035516),(795,37782658434058562125946897),(796,9187528014429228294327),(802,54407417829818643465642016),(803,9187491976833297449012),(804,1135030266232430748),(808,8043748802220925706402),(824,262463237633895815540916764676),(825,138546787033125),(826,1787965337157812228),(827,8191196629828961018006),(828,1751958533056086060),(829,1842008532686258180),(830,3514711),(831,15385147571205036277813),(832,137454927200319),(833,3514653),(834,3984857043629741932592),(835,4612235513113841639501),(836,11806353092076257017881),(837,15385737618081358585909),(838,3481873),(839,140754200043703),(842,3449113),(844,3514649),(845,3547417),(846,3416349),(847,1153045213624918161),(848,196270073970736),(849,3547421),(850,3383583),(851,118211594215559),(852,711652310518341665),(853,900819986871140377),(857,3449129),(858,3481897),(859,3547433),(860,126034501461787381667758092),(861,14352044320389790793794),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(866,14942340130748496445506),(867,3187015),(869,57730487823990608393289760),(870,1157562006854238272),(873,1715930838434488356),(874,1004424226965717044),(877,8302034753246343700625),(878,3547447),(879,636377351706632983346751995969),(880,2398355979149968146440),(886,3547457),(887,3318085),(888,689119468974743604),(889,3318087),(890,1837510434241421316),(891,3318097),(892,35062833720461608985239557),(894,140754468610253),(895,12147499033),(896,11843354695751791206422),(897,1153060607593504972),(898,1121520015763841181),(899,80273342496868),(900,7932910683750807928884),(901,8302016732799110881332),(902,3383639),(903,202317522141249),(904,1333121018596032550),(905,14020088513050674995245),(907,1134987379439861884),(908,963850593599782998),(910,32644576221334235246886944),(911,3514721),(912,819735405523927094),(914,1013428127752904905),(915,3416421),(916,3449189),(917,3481957),(919,35667370426254067268714534),(921,35667370448773167937093670),(922,3481959),(925,77379554458557169307951257),(926,1387172460461703173),(930,3481969),(931,684627416702812184),(934,869283245211238424),(935,1008886589873487968),(939,3449209),(942,9187519003931237310671),(945,3726535069854014521382),(947,8302003213204404322463),(948,36574359997397222918848544),(953,36574359767707044047749149),(956,117661166936161),(957,36574285980734597969993757),(958,114861087508179586625601596),(962,981897982155882520),(963,9445746396615688003737),(964,109961364504585),(969,175926223028284),(974,14430027923),(979,4612208486566060204064),(980,1134992872366907445),(987,1441220604597878829),(991,1040449724912705683),(992,963869282813943860),(996,1044962121036120230),(997,51177630859696522518938014279056539652),(1003,1153058958997176526),(1004,69823768085953089964859545),(1007,1603338098971279413),(1008,9445804949459097403558),(1012,9445872507299181199522),(1013,711649014467035166),(1019,1008875042450710581),(1023,900825485100638272),(1025,14020088509751603241019),(1026,131407076245671),(1027,486445391383289909),(1029,15101255878),(1030,1117012568181407864),(1031,111233129381133994668072964),(1033,900803498022150168),(1035,9445746396615218036881),(1037,3726683693039764258852),(1039,139103389237426),(1041,109413554995334),(1043,206716575621238),(1044,117659958976631),(1045,1135030257842659381),(1046,24696938561),(1047,136353804632183),(1049,940942028867043206284452528164),(1054,77380587633858430155210914),(1065,7416419867933875028103),(1066,9150409303414520447096),(1073,869295345343078550),(1076,14698602694),(1077,3726679187790869446685),(1084,8560329705973257527431),(1087,1139547610426384585),(1088,68726255222837),(1090,1153045214430617760),(1092,1711436586065633340),(1094,139104932970718),(1095,1117016415599321208),(1096,123710025072775),(1098,140754468700333),(1099,1153060609606779084),(1101,1116972980930379896),(1103,229255422976053),(1109,169329153187885),(1116,130306893562061),(1121,1657393389731881008),(1122,4464643543924417667101),(1127,217710416314417),(1130,1139528366354800704),(1131,33551491928950896100589612),(1135,1711436585126035507),(1137,62871559003799853940744334),(1139,11806208974138932191261),(1141,106115691282594),(1142,1013430876397641888),(1143,35062833729470459655233572),(1144,118211594543302),(1145,886458764233247921232484286486),(1146,3383607),(1147,3416445),(1149,140753462083795),(1150,123709152665801),(1151,11437512784544503603222),(1152,11437373172956055117855),(1153,140754468831452),(1154,118211594150041),(1155,689133764974657566),(1156,1013428127551529110),(1158,139104060408001),(1159,139104932954332),(1161,9445858989355889598647),(1162,1157562001754161216),(1163,9297884160865784561694),(1164,13208400242012121243718),(1165,139102986444988),(1166,9150310206077084893214),(1167,3121473),(1168,141303955292224),(1169,869283249036984348),(1170,139104932823228),(1171,139102986444981),(1172,8523251546600273862791),(1173,136904701452472),(1175,123709823656095),(1176,1139534415548293293),(1177,16980582632),(1178,139104932913353),(1179,8264699857353216622664),(1180,3121461),(1181,14429905055),(1182,810730402070560798),(1183,141295566651456),(1184,633901773896041289189545140277),(1185,136904768757944),(1186,8486484173537817460935),(1187,11400380605617169367072),(1188,19647332235247981995261984),(1190,67128407373934418065678652638176313366),(1191,1040449725517078678),(1192,120960373596361),(1193,4464643554369778188320),(1194,999917328266420359),(1195,15906414764),(1196,11437512798288398925831),(1197,139103322210492),(1198,2629943),(1199,10268082204),(1200,136904768757953),(1201,4464643554372194107445),(1202,262470492037476332793191841836),(1204,7933005284632488460420),(1205,9445602261634255151257),(1206,6789226075725002719382),(1207,101166009729078),(1208,855785096552300691),(1209,36574359997397223053164576),(1210,1153058409308299448),(1211,1040455223679312073),(1212,1044947826982305928),(1213,1387175209375014948),(1214,3416373),(1215,968389382095683719),(1216,140754468380829),(1217,287221736372624968617094840352),(1218,6641553030194527731764),(1219,7895931627206777421888),(1220,1139547610023387289),(1221,1013429776952729733),(1223,3383655),(1224,9445746397716005118153),(1225,7932928714642126086279),(1226,122060489285767),(1227,16980385980),(1228,1153045213624918169),(1230,140754468847838),(1231,26296534923593984560586777),(1232,4612235510911798231069),(1234,262474420603587145679784525828),(1235,1116979029519417464),(1236,454899300519288864),(1237,454899300049354781),(1238,175926223011872),(1239,2531625),(1241,106389051217826614903808017),(1242,7416419880578728534151),(1243,13577366643733887983633),(1244,14020520860264573075516),(1245,228702781145120),(1249,262463237744553761983627837444),(1250,1121498015665127448),(1251,162732083298340),(1252,7674750867053080666247),(1254,968389382095954055),(1255,1121523314298642585),(1257,83566440783896),(1258,163284725137456),(1259,15385147574505182167100),(1260,3726679187791339233309),(1261,117653515968549),(1262,83571809419288),(1263,139103120662711),(1264,1008926177124515936),(1266,117656133673046),(1267,175926223028256),(1268,309521886338974364513270726688),(1269,37783433354935644281241632),(1270,9187519004480523280566),(1271,122407650373614628820762655),(1272,109959552278600),(1273,7564070402610823307400),(1274,140754200043701),(1275,9445800431014116835488),(1276,3547445),(1277,1013430876397641881),(1278,864795044384989340),(1280,141303955292260),(1281,14698143901),(1282,1333121019401379878),(1283,6715326495144419672197),(1284,109960827248721),(1286,11363757365882650009629),(1287,864776896871931929),(1289,109961364119639),(1290,11437373174605322436639),(1291,140754468847806),(1292,819741999438700567),(1294,136904768413877),(1296,75566350228087963141791897),(1297,130856782880831),(1298,1927609366165815349),(1299,9297717495241562824736),(1301,136904768413849),(1302,123709488029849),(1303,1134986279256596529),(1304,93696104744499372399837215),(1305,1711436586065633372),(1306,14899929238),(1307,11806353092075787255839),(1308,7084252354570109820981),(1309,136904768397465),(1310,19647332212727234408218646),(1312,1008923977697722393),(1313,11806479192864883712025),(1315,810733703222796349),(1316,16912425077),(1317,136904768495769),(1318,8301940165559205372040),(1319,11474167580812160262173),(1320,136904298733752),(1321,103915728519312),(1323,13208400242012120834086),(1325,292173496529775496914805170198),(1326,118210789040275),(1327,11437373172956055117849),(1329,1153058958661370015),(1330,136352864411673),(1331,60150848751903525773131908),(1332,69521167673649961752739993),(1333,139104932921569),(1334,828754151395762311),(1335,6641516992599805034512),(1337,1153045213423935648),(1338,9445872500153832251552),(1339,85837127803408787548921885),(1341,9445746393866908729503),(1342,968380035038994585),(1343,828750302635278469),(1346,141304223498304),(1347,1153058958460068023),(1349,9445872513899069931680),(1350,1013430327111630998),(1352,8523224525002509566087),(1353,136349106503729),(1355,9298023808193663434908),(1357,810733705035440260),(1358,563006585048588341),(1359,123709488251030),(1360,105562780467249),(1361,16711688376),(1362,1013428127618572448),(1363,13208332683068834390071),(1364,83572547788824),(1365,77380587359119061139497122),(1366,138548129792049),(1367,140754199945369),(1368,1117002666804437017),(1369,136352864329753),(1371,1139516821281816738),(1372,8301940164456271118407),(1373,12080586869),(1375,9297978754048064987190),(1376,1333121018596032520),(1377,9445872513899875238098),(1379,140754468700370),(1380,1396172513494884405),(1382,486442088486084625),(1383,136904298651801),(1384,11400641844085592465444),(1385,2821383208459921340043965777265016786945097760),(1386,11437445230550092865561),(1387,61964864639088881522802824),(1389,846777897163571333),(1390,1747438441694011396),(1391,309517050082244044739341418528),(1392,15385147566807594008612),(1393,963857191877664902),(1394,1035949974515990728),(1395,9445746389468392448153),(1396,869296994543485073),(1397,37782953658532082238308398),(1398,15053020599039849799746),(1399,1333122118241878024),(1400,24696938544),(1401,169331569164341),(1402,1135029716073283614),(1403,9150454357554480742416),(1404,1459210814321369092),(1405,7121262956098378498064),(1406,1153060607257723039),(1407,9445872494655266652190),(1408,15906611372),(1409,139102650900639),(1411,16980582584),(1412,13208400238163696074807),(1413,981897982156275909),(1414,7674777890300112208007),(1415,1153060609606656188),(1416,118211594543305),(1417,9445872513898734305481),(1418,11437841578103627202598),(1419,981897982156210240),(1420,139104932602039),(1422,68009825913684786888851607),(1423,1139547607204798626),(1424,169877768011784),(1425,13134604257418516668484),(1426,127008023060630),(1427,1603350193733673028),(1428,3726512549107098583048),(1429,7121289990349184696480),(1430,9445602263832203878449),(1431,16711688373),(1432,139104060448988),(1433,968387732626989206),(1434,14020088509750529458235),(1436,1004420926617862174),(1437,6789122479188201316487),(1438,1333121018260299781),(1439,886472666990885500001584980017),(1441,31132238211059700178616342),(1442,154484605239304),(1443,93696104699460626340372505),(1444,1441187618913198097),(1445,963880277930328089),(1446,981897982156111924),(1447,981902380337037398),(1448,1612349146651205687),(1449,3800484181233130405896),(1450,7708197100478817945882237258399780),(1452,202317387923521),(1453,1612345298226110519),(1455,139103322169540),(1457,11437445232199360462895),(1458,76473745569029751560396822),(1460,136904298651829),(1461,16980476129),(1462,1932061834005889032),(1463,1400637077976170504),(1464,139104932954300),(1465,31132238179530653422575638),(1466,139104932839614),(1467,1657393389127729200),(1469,11437274089914821238809),(1470,14765711493),(1471,1612345298024710199),(1472,14020088513050138124341),(1473,1076486768202145926),(1474,1076488417469587590),(1475,8560226109437932347527),(1476,139103322169477),(1477,981897982156128310),(1478,77682044239939851223875719),(1480,1884387),(1481,1135026966690889852),(1483,122608969900183),(1484,3088737),(1485,9445746393866908999839),(1487,633901772974145470159763210264),(1488,139102650998985),(1489,139104932864184),(1490,1878069772278341692),(1491,16711950520),(1492,1035950524204638342),(1493,77380476876833894348415110),(1494,1035941177416278153),(1495,9482630857770965188758),(1496,9298172442926567202940),(1497,999917328870596761),(1498,9445746397716005101769),(1499,139104932602040),(1501,1657384043010195473),(1502,8486470657789723353222),(1503,6789122482486937452679),(1504,828749752879423623),(1505,990907380434272388),(1506,14430027926),(1507,30527775301255134706024496),(1509,16980123805),(1510,262474420603564631530274086916),(1513,118210789040263),(1514,13134604257418516668452),(1515,206716307161189),(1517,68726255263797),(1518,9187491980684071280800),(1519,14765670533),(1520,136904298635417),(1521,16711688345),(1522,122060220809351),(1524,77379443584413201310408854),(1525,1333105625097601049),(1526,36574359997420865170718788),(1527,233653603762224),(1528,1035941177416278183),(1529,9335169481973605072968),(1530,136904298733749),(1531,1139537714083274914),(1532,14429708441),(1534,5756032705080064180249),(1536,1153052361591742654),(1537,1878064820314873906),(1538,3726535069854014349337),(1540,1004420928095289396),(1541,1013398437112578076),(1542,1139528365549494324),(1544,14899929286),(1545,77380587633858429484122274),(1546,1008928925768999008),(1547,14899929223),(1548,1013398437112872990),(1549,140751515803838),(1550,9445746397716004708505),(1552,1391668916484759605),(1553,77380587633858430155284642),(1554,98964436000820),(1555,9150598490336890331256),(1556,9445746397715132317841),(1557,2924853),(1558,9445746396615486472337),(1559,118211594543254),(1561,140754200355017),(1563,13171497719174300844068),(1564,864792845495762997),(1565,3023169),(1566,127008023134415),(1568,292173496603584993957834391574),(1569,139104932561068),(1570,1013431426018943123),(1571,1153045214430232735),(1572,1126036810940031135),(1573,136904298733721),(1574,2924865),(1575,14430101705),(1576,202317387915312),(1577,16712007905),(1578,9445746396615486775456),(1580,1117016417612955768),(1581,75566350228091811432489110),(1583,126456051982423),(1584,702645111263600673),(1587,1153060608331341983),(1588,1153060608331727055),(1590,140754468593854),(1591,981897982156275784),(1592,8264843959344669401113),(1593,140754199961753),(1594,495455339417083952),(1595,1153060608264356014),(1596,9445746396615621025951),(1597,62871226944392128122421384),(1598,1153060609606779089),(1599,14020088513051010834524),(1600,1130507972356915350),(1601,1153045213558153376),(1604,77380587516763741204496480),(1606,114912388489348),(1607,1387172460931538997),(1608,810734253583138868),(1609,9445746397715266904224),(1610,9187519003378930417736),(1614,9445872512799289622648),(1615,1008928926440464542),(1616,900803494868082712),(1619,815235105236762648),(1620,123155571064928),(1622,62870046294216368882516103),(1623,1076480171736342663),(1625,1387231836975366197),(1626,270245117921886216),(1627,1387164214594297909),(1628,1121498022309003316),(1629,1153060609606770892),(1630,14765744324),(1632,118211393142934),(1634,7084369465202650300469),(1635,139104932905160),(1636,711652309847171095),(1637,864796144030818462),(1641,9335047910078071111704),(1642,123158725075031),(1643,1153060607593316540),(1644,196266852524068),(1645,1139533865859792992),(1647,109961364316247),(1648,1008889885857865801),(1649,292184982837694851586690695190),(1650,35667112162804547312828438),(1651,3800484190578979282969),(1652,9445872500154838753433),(1653,139104932913239),(1654,1153060607928967368),(1657,1117002668952191063),(1659,77380587521268440075018421),(1660,26296534901074885435695121),(1662,65894242622850078675615876),(1663,1153045213625311392),(1664,9445854488503766229175),(1667,8560226109437798195345),(1669,1139547610359275720),(1673,287221736372633977465751207967),(1674,68726255165469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb4052824b0c25 0x2d3418c84c70942 0x93c420841d076a 0x1b54150884d008e) (w 0x291c0a883748497 0x1426c84ed0f86 0x1bb4351871f0a72 0xdf426c87710ede)) (q (w 0x54642680471072 0x291c18ccc250c65 0x92c3f1815109da 0x93c42083b5169a) (w 0x11c002883906b2 0x1b5420e82a1109a 0x1f0a0a8c45309b2 0x11844d9424b8176))) (q (q (w 0xa86238869e849f 0x1442683011819 0x12ec42143598c4e 0x30343d083590a3a) (w 0xd663138005109a 0x1f0c3bf865f0571 0x5e40b581751086 0x189c002884d181a)) (q (w 0xd0438089e70573 0x3bc41b87e30bfe 0x2134606835901ea 0xd660668627000a) (w 0x7b414282871385 0x99c12f82af0566 0x1c043af83790dba 0x6c1a086090572)))) (q (q (q (w 0x3bc38488370fc6 0x3034424883b01ea 0x211c2fd80cd1576 0x189c002884d06b2) (w 0x7b623f82f68037 0x303425d825f9086 0x1e843138005109a 0x2e840f5401b8036)) (q (w 0x144268c0d08fe 0x303200dc01b0c4e 0x189c002884d08fe 0x7ac1448c0c83d7) (w 0x7ae3138005109a 0x2e840f5861f1975 0x189c002884d181a 0x6e00d88390cc2))) (q (q (w 0x152a0f5c0551959 0x1292133c54f02a2 0x3ec163428987b6 0x11fc4bf42b98526) (w 0xfd40a88490858f 0xcc5f28c090766 0x11fc41f83d1058e 0x8a6114874082a3)) (q (w 0x1474163c66704cd 0x56425b815086b3 0x2a7c42180bf015e 0x5660b9847f0946) (w 0x14e438d88f70631 0xe9c185815108ba 0x5e405f895f015e 0x12942498801127a))))) (q (q (q (q (w 0x1bc40b98a350a0a 0x14166884308fe 0x5640238839109a 0x5ce0628c9082b3) (w 0x305c51a809d074d 0x13c45a643199822 0x46e007811a86fb 0xae248802b09ad)) (q (w 0x1e841dac4bd107d 0xfc631187d687db 0xfb42358271169a 0x199c6088547087e) (w 0x9c602381590a3a 0xfb61f2815102e5 0x210c25c8951107d 0x1e8423f851d1812))) (q (q (w 0x2672239c4d902b2 0x187432b883d04ae 0x11fc5ef831884af 0x200426c847308ef) (w 0x25cc2d68a2288e7 0x211452389190c62 0x1d5447b847307da 0x17bc3048753131e)) (q (w 0x211c2fd801b109e 0x13941be449b8602 0x20e40bd849a86fb 0xdf41f682710f86) (w 0x5643d084bb1086 0x11fc58884a10776 0x6c18a884e84e3 0x213c2398a47108a)))) (q (q (q (w 0x5643d081890036 0x13fc27686508037 0x20e41be88430036 0x2004138804708ee) (w 0x6e23f8b110942 0x210c5d386630665 0x12f425c884d008e 0x5643d0801b107e)) (q (w 0x1c9c47b877c8037 0x8a611485c484e3 0x30bc25283ef1759 0x1c4c2ec829a862b) (w 0x23dc3af89f90bee 0x11b415e43338eaa 0xdf62fa84da857b 0x33e06780d30ce9))) (q (q (w 0x34e1a1833d0cf1 0xcf60d484f5102d 0x114403e80b50e2d 0x15942d683bb0912) (w 0x2dec36c873516a2 0x6740d987fd10fa 0x13945c985430a7a 0x180c0f3855309e2)) (q (w 0x30cc46d823110ce 0xd0e2a28aaf0f76 0x16b4228815b0cb1 0x1abc1dd898f16a2) (w 0x9a40da820b16a6 0x1e5c02681e706da 0x2fd443e415b8f76 0x219c557834302b6)))))) (q (q (q (q (q (w 0x150c29e84f50462 0x236c27884e51726 0x2d1a0adc5451866 0x79c301820504fe) (w 0x6c434787bb10ce 0xd0e29a887d122e 0x74c0268b210875 0x6f445e43ed84d2)) (q (w 0x219c3fe873b07df 0x1eec6398ae70c52 0x4821f6c26907da 0x4f409c80210832) (w 0x1cac34185bf0fbe 0x10ec36786d10d6a 0x6bc0ce87bb0ffa 0xc140e983ed0f2e))) (q (q (w 0x56c46d884f0686 0x59c44e88e11866 0x13d43ee854509b2 0x13c42728b93085e) (w 0x4861e988788043 0x22ec66f84bd1141 0x3f41f541399566 0x56e0b887bc827b)) (q (w 0x2a821a1c0f11521 0xb4c59543eb84d6 0x106647b89b887db 0x120424884ed0235) (w 0x2bc05f8404885f 0x122605a8ca6880b 0x226a24dc2690b45 0x2fc08344c7815e)))) (q (q (q (w 0x257c2d1877e8993 0xce4165827d053a 0x1bb44fc826b06e6 0x7dc0f986090ebe) (w 0x10ec3f941f38bde 0x1ef4304875f13f2 0x17f405d81f30fc6 0x2f6c46841f38bde)) (q (w 0x15dc0f9884d04fb 0x17c08341f3939e 0x7cc05784c8899f 0x7ce076814f099a) (w 0x7cc4208bdb1165 0x7ce07684cd164a 0x129226bc49301a1 0x4a40b144db87be))) (q (q (w 0xc0e33083028a7b 0xe022a0c4f319b5 0x33541c543818cce 0x15162928c148717) (w 0x84a121c0f50485 0x31c0b942138a2e 0x4e6086813882e7 0x23a244c0c10911)) (q (w 0x13c45da408f842a 0x15de0d88aa4842b 0x71a2c6c6231225 0x14843ae41c7890a) (w 0xe0e2958382890b 0xf022d1c60512b1 0x197411b43c18c02 0xa6e2fb829a846f))))) (q (q (q (q (w 0xc9a2dec5cd0c1d 0x2c5f443278a56 0xbbe18582ee8b7f 0xf822e0c97d15e5) (w 0x93404341d783ae 0xd7a126c0990122 0x84454b43e18016 0xea405887208b9b)) (q (w 0xc4414e40b1874e 0x3cc3a745e18bee 0x1cc15e460f81d2 0x94e27a82528c63) (w 0x20fa33cc4e91839 0x14745f2468397c2 0x13942788c6e8d3f 0x147c6498a7a8d47))) (q (q (w 0x128423583de8d5b 0x17941ff854707ae 0x14a40c6812a8d7f 0x1b5655780048257) (w 0x1012192c5190649 0x311c20e8b930246 0x48e41a8199064a 0x10fc5568c1107dd)) (q (w 0x13d45c987dd08d2 0x101629d841d09ca 0x12443ee847f07dd 0x11bc20d8aad0176) (w 0x221428b8b9287df 0x33e445e45198a96 0x14fc3ee8a350f2e 0x14640d28117035e)))) (q (q (q (w 0x219c3fe840507de 0x213c16f887d18e6 0x2e9a1f7c62905ba 0x434156836d05c2) (w 0xfbc2a74405852e 0x28d45fc8611022e 0x14663dd851d0cc6 0x153a29fcb6d0da1)) (q (w 0xe0c1ee46298706 0x19445c28b930cb2 0x183430884f109ca 0x21f423b8c11182e) (w 0x14743318835080a 0x304460b882287bb 0x1016002851d106a 0xffc629856d0fad))) (q (q (w 0x202c331851d0ca6 0x14641ee84048adb 0x1474331821487bb 0xf761ee8866880b) (w 0x314c20283df0c72 0xffc405856d07ae 0x194425044058a3a 0x19642f286230786)) (q (w 0x314c5d382bf0cae 0x28d41ee851d0cc6 0x153a1e1c8350a3a 0xf0a1eec54b083a) (w 0x28bc0de43c3880a 0x48a202c7dd035e 0x2e4a091c99904a6 0x1544290851709e2))))))) (q (q (q (q (q (q (w 0xfbe09183ef0a9e 0x21f41f781a50809 0x48c43382df0ffa 0x22f436a8c730c22) (w 0x22f2091c6630786 0x1eec1f7c3c30966 0x33fc5c944058246 0xaac27284f11762)) (q (w 0x14663318405115e 0x298c10a86231725 0xd043fe852518f2 0xecc5c9456d8672) (w 0x151c1fa85210a2e 0x1341dd879708e2 0x1cd41058565008a 0x15b415786d90d6a))) (q (q (w 0x236c2a9802103ce 0x9ac3318c3311a6 0x181420288af0a32 0x8609187bb01b6) (w 0x8601083c31179 0x147c5cd86ad0475 0x35404987fd122e 0x8ee43e8535019a)) (q (w 0x1b6435a867309cd 0x213c13f823b056a 0xf9425988bd17ea 0x245443e81230f76) (w 0x180c2af85350042 0x27d4002423b83ce 0xf0c13f8ce28787 0x8448a887d11a6)))) (q (q (q (w 0xf0e0f386030a6a 0x1ff40498bb11735 0x33406d80d5117a 0x1eec11d88af0786) (w 0x8448a887d0246 0x2454619423b8a6a 0x8ec46d85350042 0x8ee1f788ae8043)) (q (w 0x8609187bb0042 0xf0e43e89150d1d 0x8ee091823b0f75 0x8ec1f7c6630541) (w 0x16740698adc880b 0x74c3ef8bd50b3e 0x30ac21d40d38bf2 0x1f743d4894901a6))) (q (q (w 0x198c619833d11b6 0x1e5c08884050ffa 0x1ac41c38b3d041a 0xf9409187bb11c2) (w 0x8ec1e1826b03a6 0x34e29a802110ce 0xaac2a380271121 0x2ec429a86630c42)) (q (w 0x3140598cbd0e2e 0x1f742ad84f5075a 0x108c21d85990bba 0x34c4be8727113e) (w 0xf0c2fc81d3052e 0x14d401088670476 0x2da4002402791a6 0x860108867004e))))) (q (q (q (q (w 0x1d4c36e898f11e5 0x180c39740278ebe 0x14a432b40d383ce 0x12c445741118c46) (w 0x8ee06684ca8247 0x214a1e1c4b7115d 0x3a41d0440581e6 0x139e59287cc8743)) (q (w 0x14662f8855317d9 0x29da194c329073d 0x2bb40b987c3148e 0x141429785390fc6) (w 0x11cc372869d0036 0x1c7c257884102a2 0x212441d81890dd6 0x564420401b8972))) (q (q (w 0x12ec25687a102a3 0xb1a28fc047073f 0xb1e4218839130a 0x2132294cc531099) (w 0x303412f8005073e 0x164278005109a 0x1e8428e83010769 0xe7c421425f82b2)) (q (w 0x2b7212fc25f0adb 0x18642de859f8d76 0x2b8463f863303aa 0x16f647b87270b36) (w 0x186412381330ab1 0x102444483730bae 0x10d43af86ed0bea 0x2d6413d826b1186)))) (q (q (q (w 0x23dc2cd875b0e8a 0x1e82099c7550e4e 0xc2c25a867392be 0x21042fe86090266) (w 0x20ec2fa884704be 0x14a212fc0051092 0x1e84259883f0afe 0x19ca294c84d059a)) (q (w 0x11cc339c841095e 0x210a35dc00509c2 0x11cc42086bb0a52 0x210235dc25f108e) (w 0x2e9c17086390a52 0x2134166836d18a6 0x9d613a81728a53 0x4dc13a895f05c1))) (q (q (w 0x60c32242759256 0xf4c5c346398f86 0x1dfc2bf81730c8b 0x114c22e8461107e) (w 0xc044204173909a 0x5e429c85050a1a 0x141418086728db3 0x9d43bf818b0a72)) (q (w 0x4dc1b686d90fc6 0x9ac2e487490e3e 0x1e840ac87c084eb 0x5cc13a883f0972) (w 0x1aec29488430c72 0x97c42680050b36 0x14744214173908e 0x210212fc3010a3e)))))) (q (q (q (q (q (w 0x211c12f8275896a 0xed40b98839008e 0x1e840b98839008e 0x9ec25885bc84bf) (w 0x23b21dac72711ee 0x210c4c283b509b2 0x172421a8453073e 0x1d543ad87451186)) (q (w 0x20ec42485fd104e 0x5cc41c80470b36 0x97c0a8825f000a 0x20dc06e82b482a3) (w 0x186c17c83ed119e 0x237c31981d503fe 0x20ec4248ae11466 0x1dfc0d6825b0b36))) (q (q (w 0x1d7c36e815104da 0x17f4413875511ee 0x11c12f81591082 0x37600281731072) (w 0x37400286f104bd 0x72c28b870a82b3 0x210c1dac1ad11da 0x1dfc06e84d902b2)) (q (w 0x20e412f815104da 0x138412540dd82e6 0x1426c83b51086 0x166c59f88c282a3) (w 0x7fc2c983f682b3 0xebc2e4883f14de 0x186430d88d704f6 0x20ec04481511466)))) (q (q (q (w 0xeb42af86070b02 0x2f540e788f70a32 0x1d140ac85f50b36 0x1c9c3a9898f0eb6) (w 0x11c2fd88270eaa 0x2ea2044c00501ba 0xfec4c28359006e 0x117c41f82c707e6)) (q (w 0x2eec2e4884308a6 0x1d14044877f04da 0x209c28c875b075a 0x11c30385fb0b02) (w 0x157c002859b06da 0x2ec523403781ba 0x21242fd88270266 0xdc41c80dd1076))) (q (q (w 0x138431c4089800a 0x142cd80bb0f86 0xb3442180371072 0x184a01bc089109a) (w 0x104c15140898b06 0x5462d688d70ca6 0x83c1e2850f0e39 0x1a2425786f315da)) (q (w 0x78c37686c10d86 0x230c2b1874b03d2 0x28cc30b85d102a2 0xc2417e826b0aa6) (w 0x166c1be818915be 0x11cc257884082e7 0x24620ffc0370f42 0x5cc30b85d102a2))))) (q (q (q (q (w 0x166c1be81ff1466 0xc2417e826b01ba 0xdc3d0818915be 0x54600288491076) (w 0x5ce36086ef15f1 0x2cf45ac88c3048e 0x1bb435b87450d12 0xc240a887710eda)) (q (w 0x21240c48adf05fa 0xdc3d0859b1076 0x5ca0a8c26b000a 0x1f8a125c37b05fa) (w 0x59c0b882670a4a 0x99e401817284bf 0x92e12586e511ee 0x78e2d881e30ac5))) (q (q (w 0x159213dc1130f41 0x134100877f1572 0x1af4067827b008a 0xdec1bc82fd041e) (w 0x23bc3a586ed0d36 0x20ec424824b0b92 0xdc3d0859b0bea 0x78c1358005107e)) (q (w 0x3742a988410c02 0x156462689ac8403 0x97c10081cf0612 0xab40a888430c8e) (w 0x11c41c826b0df2 0x154c01b87a10c0e 0x142fa859b01ba 0x73c2d8826682a3)))) (q (q (q (w 0x1cfc5ea8b591186 0x1cc44c7872711ee 0x806135859b0bea 0x1be4100815105c1) (w 0x154c01b87a104d6 0x1406e85f50b36 0x181c02388391092 0x1db43a2880e82a3)) (q (w 0x28cc2b8871c8497 0xce412581ff02e6 0x1b0c377801b06f2 0x1be42d685b10d82) (w 0x17d42cd855304d6 0x2b7c18482fd01ba 0x20ec01b87a10312 0x14e2125c0051092))) (q (q (w 0x2bb40188267886e 0x1b0436186f3095e 0x28cc2e881e31232 0x23dc38f81ff06fa) (w 0x92c46187410e92 0x62456f82fd0612 0x8040a886631086 0x9ac37c883b1092)) (q (w 0x1e8430380471072 0x166c06e8553006e 0x2bb2018c0050bea 0x118a0a8c59b06fa) (w 0x9ec30b804d0d0e 0xce41078655019e 0x210c331825f06f2 0x1b0c35e86f702a2)))))))) (q (q (q (q (q (q (q (w 0xab441d88490d82 0x166c06e85530df2 0x1401b87a10bea 0x181c023883904d6) (w 0x1140b38c7a819f 0x9844d680670efe 0x73c184822704ca 0x114c40180cf044a)) (q (w 0x1adc3a0876d16b2 0x16bc2d886ed0d36 0x1cb4393872b0b5a 0x17d40188b230452) (w 0xb843d080dd0b36 0x20e41358005006e 0x235a018c607008e 0xdf422c8adf0612))) (q (q (w 0x17d42cd88030312 0x14841d98b4c819f 0xce432a86590c46 0x210c331825f06f2) (w 0x1d043b68b59019e 0x1c9c39585ad0dda 0xeb459182290e5a 0x11c41c826b0062)) (q (w 0x17d441d88490c0e 0x1e8406e80050b36 0x2d32018c83f006e 0x19642f2852111fa) (w 0xd54333858d0caa 0x5642d6856d041f 0x1d6c393898f0e8a 0x17ec41387550ea6)))) (q (q (q (w 0xc442682e705ca 0xdc06e8005107e 0x89625c87a08063 0x11a113c0370062) (w 0x92e01b87a1097a 0x314c173425f8062 0xf942c1803704be 0x210c06e855f0062)) (q (w 0x122c32c4031844e 0x199c107851d106e 0x20fc1cf884304ea 0x1d140ac85ad0496) (w 0x1d6c36e8727131e 0x209c3af87550ea6 0x1e8406e80470bf6 0x2d62023c005006e))) (q (q (w 0x1d1417e830902e6 0x209c28c875b0266 0x4ce2d8859b0bf6 0x21240998ba71099) (w 0x9ac37c80311076 0x3742a980370f42 0x11c41c85f50b36 0xc45d34133800a)) (q (w 0x21342fd882682b3 0x230c3a1875702b2 0x9ac00280dd0266 0xf12099c0471072) (w 0x54425781ff04ce 0x7a436086c30de6 0xbf448c873303c6 0x23dc0c48adf0612))))) (q (q (q (q (w 0x8043a4871f0e82 0x166c2a986f90452 0x374424883b0bea 0xdc3d0826b1186) (w 0x210c0238839000a 0x11cc42041518266 0x5442e886011466 0x374461874111ee)) (q (w 0x11c41c826b000a 0x28cc26f88d682a3 0x2c8a0acc59b06fa 0x1db43948745101e) (w 0x1bbc2cd85f50ed6 0xa8c32d41738d82 0x33c0ac86170c56 0x6c344833902e6))) (q (q (w 0x5442d685b10d86 0x62456f82fd0612 0x20ec42481331086 0xdc3d0826b0df2) (w 0x17d42cd80dd0aa6 0x1600280471072 0x166c22b86a10b49 0x12f44a1884c8037)) (q (w 0x160c11288430062 0xdc3d0855f07ca 0x1642280dd000a 0xc617e82851881) (w 0xde23786630aa1 0x1632023c60b1755 0x87464040cf8cce 0x199c046824881bb)))) (q (q (q (w 0x14940c98548811b 0x54620383f08267 0x2d3a0acc40f0ca1 0x1544442841f0426) (w 0x1fba0b9c4f316d6 0x64e19c835b15aa 0x2d3a034c0690d71 0x4a0f4c5170a42)) (q (w 0x12420e2c1c7038a 0x195a0e3c4f118aa 0x14c41de41ff8c46 0x1cc0c781631406) (w 0x2cc38380790286 0x1c4410836100d6 0x9cc1a6853c80e7 0x11fc1a5414395d2))) (q (q (w 0x21bc516887082c7 0x17fc2fe84b710a2 0x80625e86090f4a 0x41a107c289020d) (w 0x8965c4821d815e 0x21c42588a2d10dd 0x89e25e87a5096e 0x71420580e90125)) (q (w 0xa22114c809162e 0x2bc200824981e6 0x202428d80bf0452 0x11fc34f422988fe) (w 0x92c1d081068497 0x12dc43884b110de 0x9a125c4bd0f4a 0x304406683bb03ce)))))) (q (q (q (q (q (w 0x17bc100851d0996 0x21d41258b8910fa 0x89c42885ff0452 0x12dc43884b110de) (w 0x19c2100c4bd0f4a 0x1645df4227850e 0x92e05681068453 0x18b212fc52702a1)) (q (w 0x14bc62442658da6 0x5be0b7811284cf 0x1e242f080d50a7d 0x67c0d987cd0fda) (w 0x9d613f81670356 0x9ee13f860319c9 0x28d2142c3110381 0x31408340f981f2))) (q (q (w 0x25a207cc95501f2 0x4b63118527025a 0x152a143c1d30ad5 0xb1e0d582a389ea) (w 0x72a052c5270149 0x121c53442cd89ca 0x29fc08382930f7e 0x41a173c0f5080a)) (q (w 0x22d21a6c10301f6 0xb221acc5fd0bf6 0x19421cfc0350066 0xebe07d8a5d0126) (w 0x22d21dac0c10f75 0x8cc45843ed8466 0x22cc4ed8bd487e3 0x18243aa8727095a)))) (q (q (q (w 0xfee2f983ed07e2 0x300a202c2331165 0x102e4f586e50bb2 0x2322207c5d91701) (w 0x145c0ff44138042 0x2f7c240898a886f 0x13d40598551020e 0xb425c885b0cde)) (q (w 0x1e0457d87c5047a 0x27e41c38561062e 0x74c2ac872d0d6e 0x434430800505c2) (w 0x115e02885f50b36 0x12cc42c851d08ed 0x13d41bf87c488b3 0x21742cd845909b2))) (q (q (w 0xb6c42884b910b6 0x216222bc85d08ae 0x247c52144598966 0x31c55f87c51112) (w 0x217416d885104d6 0xdc5c544638c4e 0xeb40d98cbd110a 0xe1c26c81bb0f02)) (q (w 0x1b3c35886350e56 0xc442f0889f0da6 0x19bc0e985f50b36 0x116628e845888e7) (w 0x121e13689d5070d 0x11cc3e28459058d 0x116642e80050cde 0x1164239c4b910b5))))) (q (q (q (q (w 0x17742eb846305c2 0x434005855f08ae 0x314059810688af 0x199437f82e088b3) (w 0x115c42b8c33021a 0x118c629885a88c7 0x115e22b88570afe 0x118e22b893510cd)) (q (w 0x58c5af82a7051d 0x2164068885b0cd2 0xb842d5847282c7 0x118c42b82fb02c6) (w 0x58e22b8867021a 0x21445ed8ceb10cd 0x276442d445790ba 0x1f1423f8289044a))) (q (q (w 0x2f6c43380bb198a 0xc9a231c85d10a2 0x118a193c5b507aa 0xb7c22b8859022a) (w 0x58e0b187a3138a 0x25d222bc4fb0c85 0x2fc05844638cde 0x11ce00580f301d2)) (q (w 0xa2405f80af0161 0x2c239848b88fe 0x11cc255885888e7 0x58c495885710b6) (w 0x3fe07f828888e7 0x215c23984b90f45 0x2e9c42d81631256 0x11ce5b4816382c6)))) (q (q (q (w 0x220418880bb0f8d 0x184433787a509bf 0xb5c16a87a48a1f 0x145ed850f0a33) (w 0x41a28fc16308e6 0x2f405682431522 0xc2436145298516 0x1ec456781628a7b)) (q (w 0x103c14e451f8a3e 0x11c62388644881f 0x22ca29fc57f18a5 0x44c06680d70512) (w 0x5c44d686e70d2a 0x2f7c08382530fe6 0x229402884f50166 0x22ca2a4c3070a7e))) (q (q (w 0x22942a4847f0966 0x2322a4cbdb0a7e 0x2c43982d50356 0xb54231408d8a92) (w 0x21b42bf847088c7 0x41c016823d00a2 0x1ac41c38783018a 0x157c44082ff113e)) (q (w 0x21dc04681d30b36 0x58c28f85490166 0xe1c44f86b0811b 0x58c2c4808c847b) (w 0x11c65b48004811b 0x2292046c163011a 0x1418888810a7e 0x2f6c23187c68a93))))))) (q (q (q (q (q (q (w 0x142a487d30f9a 0x1f4c5ed87c688c7 0x22cc11d81128a93 0x290c37384b30d2a) (w 0x1445ed826b02f6 0x8ec44088728477 0x118c2c485490622 0x14046851f02c6)) (q (w 0x2624032408d88e6 0x196334823110fe 0x1a2c13586b117d5 0x22cc3d689db1142) (w 0x8c40028065056e 0x19a45d184f305f6 0x234010898910fe 0xd34107406582c6))) (q (q (w 0x2c07a848a811b 0x2f7c046420f82c6 0x15ba11dc5010166 0x2361a6808d0526) (w 0x2294231c4ab1165 0x12bc45e447397b6 0x2d2a239c4730917 0x11ce002847303de)) (q (w 0x11cc28fc4b910d9 0x58c16882d505ae 0x2f6c0f787ba88e7 0x158e3d885190f5a) (w 0xb4400282d708e6 0x166463a447382c6 0x15ec2f185ad0c82 0x11640fb83d30242)))) (q (q (q (w 0xbe418287cf0a02 0x22cc5ed89a9117a 0x141358189095e 0x11cc2bf816305a2) (w 0x48425782b68243 0xb4400282d70ac6 0xbc106412182c6 0x1ac44d68379140a)) (q (w 0xbe13581d30dca 0x7de63089ab0f31 0x7dc106c47f0475 0x1ec428c8bdb0f76) (w 0x58c168800505ae 0x16645b841f78242 0x26a444f823b85f2 0x12e4452402f805e))) (q (q (w 0x1f32017c02f08e7 0x4c401745638972 0x1974619851f0926 0xb542af820d141e) (w 0x4840b182d1000a 0x2f6c457402f83ee 0x147c25c8131914a 0x4840fb802f0582)) (q (w 0x58c16a82d1000a 0x129415d8bae805f 0x58c23f8611146a 0xd541944121805e) (w 0x2f6c55187a483ef 0xaee3d88489000a 0x40c15d8b070f75 0xbc0b1812101ea))))) (q (q (q (q (w 0x48606880048207 0x12e44368b070261 0x24ac08184d7000a 0x40e0178aa3005e) (w 0x172c43682fb0261 0x2f6c45e41319142 0x2c1c25582bb90de 0x58c01781030262)) (q (w 0x58c081813108c6 0x4c42e581628263 0x2292098c02f1256 0x13841bf42c18956) (w 0x3284194c59b0ac6 0x118c28f87a488c7 0x31c06084638582 0xed226bc5cb1256))) (q (q (w 0x2c58f84d7095e 0x34429487ac89af 0x40c098800509ae 0x20ca017c163005e) (w 0x166c2fa872711ee 0xd0c05e824a8207 0x22c464a8ce10516 0x184c064808c8263)) (q (w 0x1262046c13108fe 0x1994438413187ce 0x22c417d841317b6 0x234002820f18e6) (w 0x1940b1892b117e 0x172c438420f805e 0x58c046800517b6 0xf9e032802f117e)))) (q (q (q (w 0x1f4426bc3051809 0x22c4308820d122a 0x1ebc1f388c903de 0x58c0468005041e) (w 0x236032802f117e 0x253a107c9a90009 0x8343e843e78bd2 0x21c43d7817b041b)) (q (w 0xb440f788b105aa 0xc14106452985ae 0x7bc4588529041e 0x144388bdb1192) (w 0x23416b82d105aa 0x58c032802f117e 0x22bc0f788a0805f 0x23627b8bde80cb))) (q (q (w 0x28920b1c26b1185 0x206a106c1130d32 0xb82107c27f03a6 0x21aa27bc0bf0192) (w 0x1596002852984fe 0x74c2118c2b0ab9 0x166c1888b548abb 0x11fc248456b8bf2)) (q (w 0xc619d80308adb 0x3102024c52f0091 0x3cc083456f8682 0x258452587ae8ae3) (w 0x164e09a814c8b1b 0x1e1401b842104ee 0x94c16388850aa2 0xe543cc84f50166)))))) (q (q (q (q (q (w 0x9de33782f90622 0x1eb407085d30261 0x24bc2b685050f36 0x176c31a84d917ba) (w 0x6ec2ac83ad0bae 0x27e4386872b0ee2 0x17d410b86c90d9e 0x4c60e9827f0b36)) (q (w 0x9dc210834f0b25 0x22142a885170f0a 0x13d40598253058e 0x4c417c83110f32) (w 0x184416d8005005e 0xc4459441318cde 0x1e2455487990377 0x1409881b30356))) (q (q (w 0x1ec43d5861105b6 0x15fc017866f1896 0x4c45f187ae8263 0x16ac5d141318b1a) (w 0x104c16c87af10fe 0x33dc17041318262 0x19a443f84f31746 0x1b92129c02f055a)) (q (w 0x59c13bc9ad04e2 0xeb41dc848d038e 0x2f6c00280c90b36 0x6e40ce879a838f) (w 0x18bc5ac85d91026 0x1ba447a88f70e8a 0x59c4d686e30dca 0x1e6a0cec59b0bea)))) (q (q (q (w 0x114c29286850682 0x1eb40ce85510a96 0x1e6418581c70ada 0x166c135802f018e) (w 0x6763d88bdb000a 0x1dd40b385211851 0x1e1418582ef066a 0x139427a84f10f32)) (q (w 0x166c135819d09b2 0x1eec29f86630f62 0xe420cec7a504a6 0x196432b85ad0c2e) (w 0xbbe19f85b2838f 0x676098819d0f5d 0x18c1598227055d 0x6ec3e3433f855a))) (q (q (w 0x104c55780bb000a 0x1e0c487826d009e 0x11ac237841f10da 0xe4643986630a76) (w 0xf741c884f10aa1 0xe46331802f162e 0x6ea235c5b51801 0x18444368cb9009e)) (q (w 0xbc5ba84131866 0x1236136866310e6 0xbec00281bb0825 0x21cc436804f155e) (w 0x14744378c3304da 0x6bc6058783091a 0x11ac21b802f0722 0x30ec4db41bb8cc6))))) (q (q (q (q (w 0x21fc17d448d8936 0x1fcc3f78bdb0826 0x1fca29dc51d0a4a 0xf7412241c7838e) (w 0x104c18381c70332 0x2abc002853b16ea 0x10dc23581bb0682 0x6ee19c802f0cc6)) (q (w 0x2bf461982fb1161 0x22fc0028bdb0826 0x1fc419c81c7955e 0x6ec01788710682) (w 0x22fa122c131033a 0x1fdc438453b9102 0x1f422c6c65d0826 0x228c45f848d0172))) (q (q (w 0x2f45e0824a8173 0xb7449580b90f1a 0x1974209858d000a 0x21c41a087f1048a) (w 0x674098802f0376 0x6ee06080048173 0x104c45f824597b6 0x251c10b424b960e)) (q (w 0x2f1a246c16b060a 0x32222c6c26b04fe 0x6fc62184ef1996 0x1f442c682f90c7e) (w 0x9ac156814f091a 0x197430e802f04fe 0x21c445f8bdb0826 0x22342da89e0829f)))) (q (q (q (w 0x6fc3e8854509de 0x20f45e382f9060a 0x53c3f881c718ce 0x2f6c209861d0cba) (w 0x1413f826b117e 0xbc438824b05ba 0x4c405c819d030e 0x71e2bf82fa829f)) (q (w 0x92e2798ced0aa1 0x2e8c2798c7d0f0d 0x1f82246c61d0cd2 0x135221fc5b5087e) (w 0x300c37244ef8ae2 0xc1c2fb84a90a8b 0x198c557800504fe 0x2e4017848d0826))) (q (q (w 0x32246c19d029e 0x19e42a783dd0706 0x85c18887c71816 0x74c2ac872d13f2) (w 0xe8427788730b36 0x181443786630a3a 0x17dc017827f0ba6 0x302c15187c68743)) (q (w 0x148428b83908547 0xa8e3318c0b0546 0x24042a585250fcd 0x1364265886f0232) (w 0x1dc41598635019a 0x143c36489f911ea 0x198c1518311042e 0x17dc017827f0172))))))))) (q (q (q (q (q (q (q (q (w 0x61c0ce814f0742 0x21cc098848d0b36 0x30da05cc131091a 0xa8c0e985590622) (w 0x2e42eb88730b36 0x53c017827f0bee 0x2e6098848d033a 0x53c05c8cb9174d)) (q (w 0x92a05cc48d033a 0x245443f8ba30232 0x53c24680b910fa 0x2c5a05cc131033a) (w 0x11fc27584fd187a 0x2bc14483a48263 0x4c42b68bdf022a 0x18440e3886f08fe))) (q (q (w 0x24fc43e81870c1a 0x137c00241318c0e 0x4c609888730182 0x53e27780e909a9) (w 0x4c20cec0ef1665 0x12ac05c413197c6 0x4c459787a4838f 0x5342148784842f)) (q (w 0x1c409a85270472 0xd6c18c80b303ba 0xe5404688eb069e 0x11fc3cf8665187a) (w 0x1e940d381c70f5a 0x172412d8aa90262 0xc4444f87990e82 0x85c002888105f2)))) (q (q (q (w 0x4c405c845d0b36 0xf542968c10826b 0x6fc61e8cd2829b 0x1e7c23f822317ee) (w 0x1e943dd81c70f5a 0x4c43d881350262 0x4d461987aa826b 0x4c43d286650262)) (q (w 0x4d606380048263 0x4c43d881a797b6 0x7761858ade838f 0x85e3da879918c2) (w 0x2e409887b1038e 0x71e01782ad00c6 0xb7449582c10171 0xa260e385f7000a))) (q (q (w 0xe920f5c19503d5 0x15fc68383b7015e 0xdb40c380b90582 0x71c0f582a38262) (w 0x1a7408f813a83d7 0xdec1b086e502ba 0x15404b825b045a 0x19c0ca80eb00f2)) (q (w 0x60c18584e10546 0x61c0f580730fa6 0x71c09880b906da 0x1254362894c80ab) (w 0x14e42d0850b0a0e 0x18141568063066a 0xe6a033c30704fe 0x1413f83070a8a))))) (q (q (q (q (w 0xbc098857f1476 0x1543c782c10172 0x15614481c70172 0x762039c0bb0fa5) (w 0x229438f892b00ce 0xdec3d384ab0dd6 0x2e4039830b09c2 0x9ac01788cd08a6)) (q (w 0x60c03940678262 0x15405c813100ce 0xb0202ac1c70512 0x98c00282dd1256) (w 0x1fcc1a0817901c2 0x2e4017860500aa 0x15645981c70262 0x19e0e382450261))) (q (q (w 0x2f6c3f9405580aa 0x25e5ed87b080f3 0x26ea02acbf900a9 0x1e409840eb92fa) (w 0x85a02ac0550376 0xab403187b1018e 0x15405c8131005e 0x1e404b800480f3)) (q (w 0x344a02ac13100aa 0x5e42fb827f060e 0x154017800500f3 0x15606080b90262) (w 0xbc15683e713d9 0x19c02a87b0823f 0x166427e863a80ab 0x18740df82f90d0a)))) (q (q (q (w 0x2654023406784d6 0x2bfa023c8690a4e 0xef403383390682 0x229422e8047064e) (w 0x2c1c499861d1866 0x4c405c88d31402 0x86a033c055005e 0x19c46988b31402)) (q (w 0x2ec3ee406780aa 0x304002827f10d6 0x4c402a80670277 0x95a0c3c0b9005e) (w 0x92408341c78cba 0x11fc05f81d9815e 0x3042b287ce83d7 0x2e409882fb0176))) (q (q (w 0x61c03381eb005e 0x61e28087ce8183 0xab430882a705c1 0x304098836d005e) (w 0x30402a87bb0cba 0xc9c023878483d7 0x24cc30e865d037e 0xbec3d681eb160e)) (q (w 0x24d402a80c10f76 0x11c09d87ba808f 0x15409880b9005e 0x156257804780ce) (w 0x33f2033c0db06c5 0x2c411400d801a 0x11c02a80d08173 0x1f442cd837e80ab)))))) (q (q (q (q (q (w 0x104c43888bf0183 0x2e61e980b88263 0x13ac27680c10825 0x22c2060c4d9008e) (w 0x47e06680db023e 0x1f4209dc0550009 0x28f20f5c17b018e 0x77c06d82178d02)) (q (w 0x15d42bd88b10bc6 0x1104221830104d6 0x11c017841d0026 0x1f24009421b8afe) (w 0xfcc1fc83b3006a 0x86e438857f0436 0x7ac10d80c1117d 0x2d409d88710e9e))) (q (q (w 0xb6c02380c90172 0x14fc002857f0c26 0xc2c2cd82768173 0x31c45f87d1126e) (w 0x157c3038cbd075a 0x184c16d887107ca 0x47c01740c18afe 0x16d4009411f808e)) (q (w 0x15ec2f484910766 0x4ee2bf80c10af2 0x15d413585e3042d 0xfdc0098caf0882) (w 0x77c01a83f912f2 0xb6c438802f0276 0x30408f857f0c26 0xd4064874e806b)))) (q (q (q (w 0x1d3c1e981eb016a 0x13dc05a804710e2 0xab42bf861305b6 0x14fc05c8055005e) (w 0x3240834035800a 0x118c06840b9816a 0x15f2060c48b021a 0x47e60886a70c9e)) (q (w 0x47c060c0c11481 0x31c1dc85ed037e 0x11c24882a5054e 0x184416d80b9000e) (w 0x11fc5208046823f 0x47e02386ff023e 0x3044353864b0af9 0x154520413b88fe))) (q (q (w 0x47c09d8055808e 0xd0431b411f8172 0x1fc431088710f1a 0x24406888a3117e) (w 0xcc01c8665036e 0x15424984a501fe 0x11c086802f0c16 0xee4213841b018e)) (q (w 0x1c08f85e90922 0x18dc3c6413b8172 0x22fc3f888710826 0x24419c80d11146) (w 0xcc01c81b70caa 0x43424984a501fe 0x184416d80c7008e 0x184431d82db0182))))) (q (q (q (q (w 0x106c21284270276 0x15a424880c70772 0x11c08f85e30bd2 0x2e32048c0b9000e) (w 0x183405c805508fe 0xf6c02a40918122 0x2f0a02ac0b90122 0x1541ff848517be)) (q (w 0x21bc28e83188123 0x11c00580c907d2 0x10f43e740c180aa 0x5540a9826102c6) (w 0x1a9435987450352 0x1b8c37386e9006e 0x1b841bc878b03c2 0x1441a081710c6e))) (q (q (w 0x228445b80670fde 0x224428e85250822 0xbc15680630a0a 0x1f3a01bc26b008e) (w 0x1d2c06386ed1486 0xc642a384530b92 0x147401b88b281ff 0xc644f280fe806f)) (q (w 0x2c023826b006e 0x15405a81070cc6 0x3fe25987cc806f 0x1d2c3768a43018e) (w 0x754259859e823f 0x1b9426e82710206 0x3fc1858a4306fe 0x58c5ac8435018e)))) (q (q (q (w 0x104415680630b36 0x9ac448811f15e2 0x47e25988a481ff 0x8e431240ff81fe) (w 0x108420f8279036a 0xaa415385b708de 0x32f447d8013018e 0x151c2a58c8d0922)) (q (w 0xb6c0058047021a 0x2d408380910cc6 0x3fc01b409180aa 0xbc02385350826) (w 0x24402a80b5020e 0x154023810d04a6 0xd406482db0182 0xc2c3e74037800a))) (q (q (w 0xdc5d3409190de 0xde01a800500aa 0x114403e80850369 0x57c1b540558a9e) (w 0x10fc222844f007a 0xbcc17885e30a86 0x2244235865300aa 0x43401782ad07b2)) (q (w 0x139405c85b5008e 0x198c05a84f509e2 0x156009828c807b 0x13c427280b5007a) (w 0x344458403d97ea 0x229419488ae80fb 0x4c205cc8a310da 0x2e602380b90972))))))) (q (q (q (q (q (q (w 0x1f402a847f1879 0x2e417d84eb09fa 0x2cbc01e84d9016a 0x1401a8037008e) (w 0x15201ac005018e 0xde27c8c4509d2 0x30b201ec01700a9 0x4c00640558352)) (q (w 0x18fc262803c801b 0x1f630e865d037e 0x43401782ad0755 0x197401a8297008e) (w 0x13ac27e803c8173 0x2c1938bf70183 0x30cc5a5866b018f 0xd414b81ef0cd6))) (q (q (w 0x34605c8047021a 0x30cc2d580c71161 0xa5c0f78bb70cd6 0x2e4023810d006a) (w 0x67c35640b981a2 0x43415682e081a3 0x11c0178035052e 0x30cc2bf86650c26)) (q (w 0x13942788b0a81ff 0x304451a8477163a 0x11fc28d800b01fe 0x14408941318a3a) (w 0x149403387ef02d2 0x3fc4508047005e 0x178409886d10d32 0x4ee01a802f04fe)))) (q (q (q (w 0x13643c581b30a95 0xb84459856b070e 0x4ec3318ba713b6 0xa5c08682ad0262) (w 0x1dc4367872b0d6a 0xd413f85e113f2 0x15b209dc047005e 0x15742b583ad09b2)) (q (w 0x1dc4367872b03a6 0xd413f85e113f2 0xeb42b64153805e 0x2e40a9841282ab) (w 0x104c09d88b1117e 0x27c4319413b8172 0x13844fc84b90ee2 0xd413f85e10622))) (q (q (w 0x54e07f8047005e 0x22ba0afcaf51469 0x3fc0a981b78972 0x4ee09d80470172) (w 0x234617814d0209 0xbc1568009000e 0x23623f8047021a 0x11c05c80ff036d)) (q (w 0x54e0468562829b 0x2e5c05984b909cd 0x15720eac3db074e 0x149c00984ff02aa) (w 0x2a6c0838473187a 0xc640ea8bc50f3a 0xd413f8297021a 0x11fc07f8047005e))))) (q (q (q (q (w 0x11c0a9814d0016 0xc9a0a6c13b01fe 0x15b427f803d0cca 0x15743a783ad085e) (w 0x1f4445f808d0166 0xd413f8297021a 0x2e42098047005e 0x5c468941538262)) (q (w 0xc1c04680490fe2 0x4c440e87d110e2 0x17dc023802f04fe 0x54c01a80b90826) (w 0x1e2a024c13b029a 0x10bc0098055047a 0xa5c0868719191a 0x31445984f50166))) (q (q (w 0x22144ed88b30b36 0x11c01a84f50aa2 0x6ac05c88bd01fe 0x19bc09d80490f9e) (w 0x2e415d803480ab 0x124459804900aa 0x18bc49c815680ab 0x12e4458408d8bee)) (q (w 0x11c02488a100aa 0x11c259804981fe 0x17245968a5e80ab 0x227c22986d70e82) (w 0x9d427a866f0aa2 0xc443e684af1146 0x2f6c440886d05f2 0xd4086859b00aa)))) (q (q (q (w 0x12407f8047005e 0xbc07f88a4805f 0xbe02380490966 0x104a01ac5170079) (w 0x3fc05c802f036e 0x320c01b402f808e 0x235a01bc6630556 0x11e2e285c9082a)) (q (w 0x2ff2024c4f31625 0x79c4e3405582f6 0x187c275802a8173 0x3fe16d80048057) (w 0x4c601784c11821 0x1c0a09dc3e30049 0x145c0a8414d8806 0x13ac0a64153805e))) (q (q (w 0x23c4224899c829b 0x2b6c00241558a56 0x2062988080836f 0x19fa0cec3c90339) (w 0x149c10141d58bee 0x199c1c141eb880e 0x27454f42038aee 0xb7400242178146)) (q (w 0x8b616880048437 0x12065c2970195 0x2b400240c38186 0x2d605a8004815b) (w 0x1205ec0bd0009 0x3240024245854e 0x94e16780048193 0xb9212bc28b0009)))))) (q (q (q (q (q (w 0xcb40024261852e 0x9d6498800484c7 0x12053c297014d 0xbd400242779476) (w 0xa2e26680048513 0x12146c31d0009 0xa5c19b42a39556 0xa9e4938004854b)) (q (w 0x12154c32f0009 0x208c002410b8216 0xb064c080048557 0x27f2128c2510009) (w 0x165c00242cf852e 0xb6e14b82ea85a3 0x1211bc2370009 0x8c400242dd9826))) (q (q (w 0x7be14b81ee8463 0x12170c2971535 0x122400242198432 0x46e14b811a85cb) (w 0x12175ca1d0009 0x87c00242f1876a 0x19614b8064843f 0x87a002cbe10009)) (q (w 0xa6202cc11d00b2 0x13fc01e421f839a 0x2e442f6429789da 0x9640ae80a70152) (w 0xe241958ab70636 0x285c0888b4f037e 0x64c3f780cd18da 0xb5440c8b47056a)))) (q (q (q (w 0x79c30180ff04fe 0xbc45a836d056e 0x22ca053c61d0cd6 0xadc07f80a7040a) (w 0x29e01788b506da 0x29c45e81db1165 0x22d407f86cf0e56 0x34c45940a9805e)) (q (w 0x233c35e85b101a7 0xa6c44188b701b2 0xc5c39e802f116a 0x2a405388bd0bee) (w 0xdb415b80ff04fe 0x29c13d88b2814f 0xadc07f802f116a 0x29e07f89db06da))) (q (q (w 0x1e8a054c30b0669 0x2e9c34780ff100e 0x198c3d8802f0f66 0x14841b8807c81b3) (w 0x22d41358b6515aa 0xfca088c341005e 0x166c054415d8b02 0x26b40ea86e48327)) (q (w 0x9666158560837f 0x8f214ac4650529 0x102c5a4423d83a6 0x9be183818504de) (w 0x153c14a897702a1 0x265c47241518a3a 0x5ec4d68a4305f2 0xbf429e429b84d6))))) (q (q (q (q (w 0x7760c181dc856f 0x17dc4be88f7081d 0xbcc372829a85e7 0x1dc431984e1118e) (w 0x176418285e113f2 0xbcc3aa85f70c12 0x100214dc3050ba2 0x23f2179c0c50166)) (q (w 0x2f7c08342f588fe 0xeba18bc47f139a 0x5618b801505ea 0x11da18bcb7d020d) (w 0xf44bb8515104a 0xcc0834319989e 0x23f418c431d87ea 0x27245e2431988fe))) (q (q (w 0x24c0ac84a4864f 0x56639281c5020a 0xf444848a8d0025 0x5423f8158838b) (w 0x24c00b401585ea 0x5e17a809d1212 0x5c00a82ed062d 0xe9407981c4802b)) (q (w 0x2fc05781c30922 0xbd418c847f021a 0x7543aa4015802a 0xf145bf40178c12) (w 0x1394627803c8127 0x2c5a00ac01509e2 0x18a20acc4f109ca 0x19840fb41c58a3a)))) (q (q (q (w 0x79406f82b483ab 0x15dc20e81ca81bf 0x17fc30441cb8a3a 0x9fc1828c4083ef) (w 0xc140c388bc856b 0xb7c3d64187860e 0x19a415d40a7814e 0x61e0c389a885bf)) (q (w 0x22f2144c2430511 0xc1418387cf08ae 0x30842cc8cb705f2 0xc143e742ed900e) (w 0x21644c482ba85eb 0xbc45a82df05da 0x1445d836d1166 0x29c52842df9176))) (q (q (w 0xb7e45d82df10de 0x22ea176c3410fdd 0xd044a042d985b2 0x1b5463988b310b2) (w 0xbc45a82d910de 0x22ec45e865d0c3a 0xc5e0538aa285b3 0xaec45943199176)) (q (w 0x189c18cc3190577 0x22ca16cc1bb05b2 0x77445943218642 0x6343e78883116e) (w 0xb643f7819710de 0xc820eec2df1162 0x86c42c827f04d2 0xb7c45888bb05ae)))))))) (q (q (q (q (q (q (w 0x6543c5818d0f9e 0xb643f7819710de 0x77458388bc831b 0x22ea0c6c8bb031a) (w 0x34c45a41dd8746 0x22ec0ee8859005e 0x250445940d384d6 0x34c2d68a170672)) (q (w 0x77442c802f116a 0x34e45d865d0c3a 0x34e069836d0575 0x241c42c817916e5) (w 0x16405e80cd0486 0x63401788b51142 0x22c445d80d30436 0x22202cc26b05be))) (q (q (w 0x1641f280d30436 0x21ba02cc8bb005e 0x16645d8059062e 0xa7a044c9db12f5) (w 0x18243af89f913b6 0x17fc0dd85f304fe 0xbe40e040d380b2 0x7765eb88b2831b)) (q (w 0x90e3e2831110cd 0x1f2a134c41d0a05 0x7340e885dd03c6 0x171a0e6c299053a) (w 0x119c58641e384ba 0xa7e27983f084bb 0xaee50c806710b1 0x3624184810019)))) (q (q (q (w 0x195201fc03f0081 0x15c12e404186be 0x79c5a2811284bb 0x199c2a742d981b6) (w 0x193461142df98b2 0x8b411b43218c3a 0xca614a8546846f 0xad61a080e10569)) (q (w 0xc840a482cf18ed 0x151c35f89448643 0x10a195c5e50942 0x54c1944085810a) (w 0x52e01b86630296 0x147432f82130651 0x265c1c488ec8653 0x2e9c109829509e6))) (q (q (w 0x120c09d83a8865b 0x203437e88fd0236 0x2fdc55b82130702 0x13cc4cb8bcb054e) (w 0xcb430e866d1062 0x634153413b821a 0x4ec0c6c4f3132e 0x261c0b9413b802a)) (q (w 0xdb429a82330f5a 0x166406c41738cda 0x3660b987b916d6 0x3640d88c4b17e5) (w 0xf9429a801502e6 0x2450340d98276 0xd2c2f288968013 0x19b427983ff01b2))))) (q (q (q (q (w 0x13cc1478cd68277 0x29c5d141738cda 0xe24125428f9176 0x2ac4153c66d1746) (w 0x63414780d902e6 0x3640b982a70f72 0x3646794173831a 0xf40a9818d051e)) (q (w 0x7b409d866d02e6 0x5ce2c1860c8277 0x19b409d81b10495 0x2426d40d981b2) (w 0xbc685418d800e 0xf9417d88bb051f 0x6641768378854f 0x197c12542ed82ce))) (q (q (w 0x1d7c376826b05da 0x17fc1f2823303ba 0x77606c82a711aa 0x1eb430383e50271) (w 0xa9c25882a703ba 0x18140b582b483bb 0x31dc167863e8497 0x19ec37a42a78c3a)) (q (w 0x156c2ac801f0b3a 0xad60d688e2803f 0x18fa167c06105f5 0x26b2176c63d1602) (w 0xbee3d287bb060e 0x5ac4b985d113d1 0x1e62196c5ef0616 0x1ec42cd832d034e)))) (q (q (q (w 0xd543d283670f36 0x26941df41a78672 0xa0414181d1039a 0xa7414c85d50bba) (w 0xafc47d84a2839b 0x112c3318ba70a3a 0x2162140c02f174e 0x26a2141c0d90052)) (q (w 0x22cc0c3892505f2 0x1eb40c4831710de 0xc5c437860700b2 0x8c20c3cb07045a) (w 0x8c60c388b10cd2 0x265c0e383211515 0xc5c017881909e6 0x8c40c388b10cd2))) (q (q (w 0x5c408841878c3a 0x149445987ef0576 0x1643d68819038e 0x216418b886f0c0e) (w 0x2812088c4f3030e 0x22cc090810f135e 0x187430380590f5a 0xbc45a81e70cba)) (q (w 0x61c42c831710de 0x10ca088c1111162 0xc0c060418788be 0x8c40a088588463) (w 0x50617c875f13f2 0x504481859907f5 0x206411183590c12 0x50614186610be6)))))) (q (q (q (q (w 0x1d7c4fc808910b1 0x304181882f0c12 0x17cc30381411236 0x216405e82888113) (w 0x2092069c86f01a6 0x12dc42b41418386 0x88e2cc842c8387 0x275a118c1ad1675)) (q (w 0x310437285cf0bb2 0x65c114428986ea 0x26422280868453 0x6b41088273011e) (w 0x2b0c31d405b80b6 0x23e4be8156810f 0x18ca04cc22b117d 0x216a0d6c31109c2))) (q (q (w 0x8844b488650386 0x3cc5f186a7178a 0x6c408681410162 0x50405880f3023a) (w 0x2c20a0c0af021a 0x502058c72114fa 0x2c605780b10492 0x70418884b70f99)) (q (w 0x8aa0a0c1bb0786 0x8ac46842118622 0xc445f188d90376 0x92405d87db0376) (w 0xee2115cbe30162 0x109448142998806 0x124414c80130cc2 0x111c11588e50692)))) (q (q (w 0x128c0798bc517c6 0x3cc251422b81e6 0x109448681408533 0x2c4052852b0026) (w 0x124411580f30176 0xa1449141418532 0x4740d888c90376 0x22e4481428581e6)) (q (w 0x14ac54289e10a82 0x6c41b68285014a 0x14e2142c0f3023a 0x8c450486091732) (w 0x17cc2ff811d02ce 0x136414285050376 0x8ac142814101e6 0x1418162)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,548888),(2,136904298405940),(4,819742003801809029),(5,163),(6,14161658060),(9,119860593524871),(10,15101255881),(11,37783396506511533299695669),(12,702641815212294172),(13,4612140935870990065712),(15,59152998822036289212844369990027124742),(16,138555177050236),(18,114362699792517),(19,113945612394189443387670550),(20,139103321989303),(21,76472749431397802812129414),(23,2040039),(24,37783285587324972227100694),(26,123710025089228),(27,1121520015763570845),(29,126455515504783),(30,14631420108),(31,896320791733747847),(32,9445858996500299088034),(35,7464194160325571712986632149139500),(36,9445872513899069849801),(41,21761550277852453192908804),(42,702640711069343769),(44,117658012811350),(45,477897147035715376582063341701),(49,1491011),(50,69823362190011879207272501),(51,963857185367072791),(52,1032474635974962230622274428945),(57,10268475420),(60,4612122903329062166559),(62,1139547609889358012),(64,7637807818416556523665),(65,6862963503626974257287),(66,62569216823395208158838919),(67,1153060609606779090),(68,9335016377728283361333),(70,4612235516959581986869),(71,1878069768117215285),(72,7896071240446439505981),(73,7261909806146367883979952249823238),(74,15385147572855914594364),(75,684615867199561752),(76,8264605268564083400757),(77,124824616366435576399970323),(82,14698602646),(83,1121513967912951894),(84,4612172457769041133597),(86,10268860468),(88,532377692619515245143385997366),(90,1204276),(92,1333122118913024036),(94,10268745780),(96,16980353230),(97,10537181236),(99,1153060608331669697),(100,1089588),(101,702645114552483893),(103,123709756547255),(104,9445746393866707673247),(105,963854438668697652),(108,139103321989175),(110,9261301457382376915087),(111,11437512780695877181447),(114,9150301217023463555192),(117,169878909059104),(124,999917328266420381),(127,136902151184436),(129,1878069770868719652),(131,9798992004),(132,963870386419859607),(133,1121500773101920308),(135,762648444787428043440544735285),(136,139104932773974),(141,85772108619829),(143,109957874376729),(144,53332085735449),(145,1135017065582633047),(149,8080529675635695755414),(150,544759813907196506535418372228),(151,14430101654),(152,77380439947316950916989088),(153,123709018071197),(154,1286196),(156,136353804779545),(157,1139534413736116279),(158,824256599485046919),(159,69521425950599287018160262),(160,37056591620564584978447176285799112836),(161,4503172830366779974592985813885070),(162,162730271252497),(165,1121520017173192861),(166,17181941979),(167,8523395679379461972100),(168,1153045214095024288),(169,140754200305883),(170,1153060607257886927),(171,1387177408733831221),(172,1013431426019229760),(173,5829873724570430832665),(174,9150621002836932608196),(175,1135025313664696350),(177,1657393389731881025),(183,10330316306611169271816),(185,140754200346824),(192,711654512695975969),(195,1657384041399722001),(198,4665486586532983400172466063212677),(201,4612140932571649540125),(205,477902286077402023408285507729),(206,968387732828315801),(211,7047480478460130828312),(214,14020088505352818434077),(219,846777896961876020),(220,11437373174605322534943),(221,1253428),(222,26296534901074886576562205),(223,4612100385331260858400),(224,66524480462901),(225,900819989153194038),(226,1153045214095073440),(227,1139547609822363810),(228,229256563826741),(229,1013428127417245849),(230,59489200080767039475722031395544408108),(234,1139516820946346157),(235,4665511345333547742351526814957702),(236,1040449725516685444),(237,1603350193733673013),(238,1139534415144755255),(241,202317052379183),(244,1013432526067826774),(245,126458535796936),(246,16980386007),(247,1139537709519003701),(249,69822882498108619330920513),(251,206716307144759),(252,139103321907359),(253,139103322169534),(254,126455515504774),(255,140752388317374),(256,105561237037120),(257,1013428127551463577),(258,1400676115739500597),(259,11400619292548458135574),(262,309512817329044202415060074504),(263,454917442998034485),(264,4612149944718035689501),(265,16980386011),(266,1153045214564819145),(267,15101255827),(268,106115154108468),(269,136901614051380),(270,10268754052),(271,169328817643565),(272,869295344537772182),(273,8117504253867792105581),(274,1139534415212519558),(275,32038969437731422795522052),(276,7416460413525063573639),(278,136901614297140),(281,16979533911),(283,1139547607204642868),(285,139104931913789),(286,486444288650190865),(287,1139516820879048857),(288,8486033757492134617136),(289,9297978754047796494389),(290,12685090868),(292,1040449725516685447),(293,3210026233041367851037),(294,515045321926098099812703469702),(295,12986944728738600034321),(296,824254949345116212),(297,101717107744820),(299,12282388532),(300,1607853790005067805),(302,932355636938809479),(303,140752925188311),(304,1116994424628510773),(305,139100905906228),(306,309521886338974384306493235236),(307,1126036810470269087),(308,9298167940976811319452),(311,37783211994006759766433809),(312,15385147566807593812028),(314,1139534415548227636),(315,136904768167988),(316,12886352016),(317,463926290647785494),(318,1116961435118215221),(320,1121520016703348919),(321,1139534415145738326),(323,1950125165883351093),(324,2535593386949125638319018499899414),(325,100615985504308),(326,1139514621251829812),(327,139104932864200),(328,69822587354720235020370070),(330,123709689569481),(331,14832746653),(333,614056042955797040141665804313),(335,1139532216121892960),(336,1153045213155156113),(337,77380587359119061139341364),(338,1135011021691519029),(339,633901773158698497433935249461),(340,9445872513899069415476),(341,109412279697460),(343,1396149973036613654),(346,62871559080369843699064974),(347,15089999660526313381934),(348,968375087236694163),(350,61964864567030737729060999),(352,140754468184116),(355,1153045214564720797),(358,1013431976647467161),(359,1139494828096168023),(360,824250001542791220),(364,31133049836269896642797576),(365,7084410015748688412725),(366,77380587633858429014261812),(367,74961702787801063762428024),(368,702645114888028213),(369,1116998273120780341),(370,8993013784),(371,7933005276387560652953),(372,139104060186812),(373,136904768413748),(374,1153060609606516908),(375,2251609940124150302693580440264748),(376,138546787024920),(377,112710814769286),(378,7895909072372920459317),(379,16980386002),(381,96723363592958178486386712),(384,127008492937417),(385,139102114029751),(390,6247269392052798159050050571051014),(394,8597218684474540343433),(396,1135024761895305269),(398,62871559102898836817985668),(399,9445872513895646904477),(401,9150553435095270719608),(402,1153045214363123871),(403,7933036810931808010375),(404,1139534415548571849),(405,5192918373956085552022920720212168),(409,1697925783357923373),(414,1153045213155139729),(415,767558491579603399040955498500),(417,8523224525002509590663),(420,1139547059999326328),(422,118209782145156),(424,8264965591174996852832),(425,69521425837985653746557078),(427,7121271962204766388360),(430,1044949476249731207),(432,105014904504479),(436,9335065932173631832223),(439,53803323994527478711566364),(443,309515538592784015738666352672),(446,14020088505353087230043),(447,4612172457769041109017),(449,140751918473423),(451,162730137034769),(453,136354475868247),(460,9335183041156771029112),(463,855785096552194183),(472,37783396506511531487526941),(480,1612345298226176079),(481,1135017065582633057),(483,12027736546106405347334),(485,37783433305389451108974621),(491,138003609215111),(494,1153045214564819104),(495,1035941177416278150),(496,12819292332),(500,900825484429361177),(501,12886081585),(502,1139537163924217958),(503,1121520015763562641),(504,1139533865389334624),(510,15053020595190753755202),(514,139102583201892),(516,14020088509751603200059),(518,828750302635253896),(521,138555176222816),(523,11437512807084491972630),(524,15385579921719079895100),(529,169331569106994),(536,12027736547755672788998),(539,140752589643966),(541,1387164214929825821),(556,1286278),(565,1153048513301045438),(568,136904298651700),(571,122060556394658),(579,486432742637248529),(587,11074043957),(589,1441220604597608465),(590,139104194404535),(596,1441220604597878837),(609,129661795582611912733114394),(611,1116976829221077112),(612,10268852358),(613,15101255830),(615,905307647540011142),(616,1396163716931960851),(617,122060220588185),(619,454899300049330201),(652,1121498024322269208),(653,1040455223410835663),(655,900825485100449817),(660,3726679187791003688989),(669,1008875042450669621),(672,139103053660256),(676,864776898751143964),(678,1441220604597608473),(682,11806208974138932191257),(683,463926291520200754),(691,1612349146650951735),(694,14765711556),(695,292173496529775496914872295446),(697,9445732883066818846870),(699,1013428127618572441),(708,136904298733751),(711,106389051208812818512216095),(712,14905446623357811671084),(714,1950122417104281653),(719,262470492037476336092465086468),(721,1396163716932059143),(725,1139534414206214329),(729,33551602663459632861003820),(732,8523364151435908800665),(735,9445732859425305387158),(736,229254952878133),(737,13909408048608418054221),(741,16711688375),(742,1135012671898640540),(752,1387177408264028189),(775,8265109703064537825376),(778,238051045859381),(784,136901546704992),(792,61964864567030738534408327),(793,1711436585126035516),(804,1135030266232430748),(808,8043748802220925706402),(826,1787965337157812228),(827,8191196629828961018006),(830,3514711),(833,9187491968584946090036),(837,15385737618081358585909),(838,3481873),(839,140754200043703),(842,3449113),(845,3547417),(847,123709488251015),(849,1013431426019295304),(851,118211594215559),(852,711652310518341665),(853,900819986871140377),(857,3449129),(858,3481897),(859,3547433),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(866,14942340130748496445506),(867,3187015),(869,57730487823990608393289760),(870,1157562006854238272),(877,8302034753246343700625),(878,3547447),(879,636377351706632983346751995969),(886,3547457),(888,689119468974743604),(894,140754468610253),(898,1121520015763841181),(902,3383639),(903,202317522141249),(904,1333121018596032550),(911,3514721),(915,3416421),(917,3481957),(921,35667370448773167937093670),(930,3481969),(931,684627416702812184),(934,869283245211238424),(935,1008886589873487968),(945,3726535069854014521382),(947,8302003213204404322463),(948,36574359997397222918848544),(953,36574359767707044047749149),(956,117661166936161),(957,36574285980734597969993757),(962,981897982155882520),(969,175926223028284),(980,1134992872366907445),(987,1441220604597878829),(991,1040449724912705683),(1003,1153058958997176526),(1004,69823768085953089964859545),(1007,1603338098971279413),(1012,9445872507299181199522),(1013,711649014467035166),(1023,900825485100638272),(1025,14020088509751603241019),(1026,131407076245671),(1027,486445391383289909),(1030,1117012568181407864),(1039,139103389237426),(1043,206716575621238),(1044,117659958976631),(1045,1135030257842659381),(1046,24696938561),(1047,136353804632183),(1066,9150409303414520447096),(1073,869295345343078550),(1076,14698602694),(1077,3726679187790869446685),(1088,68726255222837),(1090,1153045214430617760),(1092,1711436586065633340),(1094,139104932970718),(1095,1117016415599321208),(1096,123710025072775),(1098,140754468700333),(1099,1153060609606779084),(1109,169329153187885),(1122,4464643543924417667101),(1130,1139528366354800704),(1131,33551491928950896100589612),(1139,11806208974138932191261),(1141,106115691282594),(1143,35062833729470459655233572),(1144,118211594543302),(1146,3383607),(1147,3416445),(1151,11437512784544503603222),(1153,140754468831452),(1154,118211594150041),(1159,139104932954332),(1162,1157562001754161216),(1165,139102986444988),(1166,9150310206077084893214),(1168,141303955292224),(1170,139104932823228),(1172,8523251546600273862791),(1175,123709823656095),(1177,16980582632),(1180,3121461),(1181,14429905055),(1183,141295566651456),(1192,120960373596361),(1193,4464643554369778188320),(1195,15906414764),(1197,139103322210492),(1198,2629943),(1199,10268082204),(1201,4464643554372194107445),(1202,262470492037476332793191841836),(1204,7933005284632488460420),(1205,9445602261634255151257),(1206,6789226075725002719382),(1207,101166009729078),(1208,855785096552300691),(1214,3416373),(1217,287221736372624968617094840352),(1220,1139547610023387289),(1223,3383655),(1224,9445746397716005118153),(1225,7932928714642126086279),(1227,16980385980),(1228,1153045213624918169),(1231,26296534923593984560586777),(1232,4612235510911798231069),(1235,1116979029519417464),(1236,454899300519288864),(1237,454899300049354781),(1238,175926223011872),(1242,7416419880578728534151),(1254,968389382095954055),(1257,83566440783896),(1262,83571809419288),(1263,139103120662711),(1264,1008926177124515936),(1266,117656133673046),(1271,122407650373614628820762655),(1273,7564070402610823307400),(1275,9445800431014116835488),(1276,3547445),(1277,1013430876397641881),(1280,141303955292260),(1281,14698143901),(1282,1333121019401379878),(1286,11363757365882650009629),(1289,109961364119639),(1290,11437373174605322436639),(1296,75566350228087963141791897),(1299,9297717495241562824736),(1301,136904768413849),(1304,93696104744499372399837215),(1305,1711436586065633372),(1307,11806353092075787255839),(1308,7084252354570109820981),(1316,16912425077),(1318,8301940165559205372040),(1319,11474167580812160262173),(1320,136904298733752),(1321,103915728519312),(1323,13208400242012120834086),(1325,292173496529775496914805170198),(1330,136352864411673),(1331,60150848751903525773131908),(1333,139104932921569),(1334,828754151395762311),(1337,1153045213423935648),(1338,9445872500153832251552),(1343,828750302635278469),(1346,141304223498304),(1347,1153058958460068023),(1349,9445872513899069931680),(1353,136349106503729),(1358,563006585048588341),(1361,16711688376),(1363,13208332683068834390071),(1364,83572547788824),(1369,136352864329753),(1376,1333121018596032520),(1379,140754468700370),(1380,1396172513494884405),(1382,486442088486084625),(1383,136904298651801),(1384,11400641844085592465444),(1385,2821383208459921340043965777265016786945097760),(1386,11437445230550092865561),(1387,61964864639088881522802824),(1392,15385147566807594008612),(1393,963857191877664902),(1394,1035949974515990728),(1397,37782953658532082238308398),(1399,1333122118241878024),(1400,24696938544),(1403,9150454357554480742416),(1409,139102650900639),(1411,16980582584),(1412,13208400238163696074807),(1415,1153060609606656188),(1416,118211594543305),(1417,9445872513898734305481),(1418,11437841578103627202598),(1420,139104932602039),(1426,127008023060630),(1427,1603350193733673028),(1428,3726512549107098583048),(1432,139104060448988),(1434,14020088509750529458235),(1436,1004420926617862174),(1438,1333121018260299781),(1441,31132238211059700178616342),(1443,93696104699460626340372505),(1452,202317387923521),(1453,1612345298226110519),(1457,11437445232199360462895),(1458,76473745569029751560396822),(1461,16980476129),(1463,1400637077976170504),(1467,1657393389127729200),(1469,11437274089914821238809),(1471,1612345298024710199),(1473,1076486768202145926),(1480,1884387),(1487,633901772974145470159763210264),(1488,139102650998985),(1489,139104932864184),(1490,1878069772278341692),(1491,16711950520),(1492,1035950524204638342),(1497,999917328870596761),(1501,1657384043010195473),(1502,8486470657789723353222),(1506,14430027926),(1507,30527775301255134706024496),(1509,16980123805),(1510,262474420603564631530274086916),(1513,118210789040263),(1514,13134604257418516668452),(1515,206716307161189),(1517,68726255263797),(1519,14765670533),(1521,16711688345),(1522,122060220809351),(1527,233653603762224),(1528,1035941177416278183),(1529,9335169481973605072968),(1531,1139537714083274914),(1532,14429708441),(1544,14899929286),(1548,1013398437112872990),(1549,140751515803838),(1555,9150598490336890331256),(1564,864792845495762997),(1566,127008023134415),(1575,14430101705),(1576,202317387915312),(1580,1117016417612955768),(1581,75566350228091811432489110),(1583,126456051982423),(1584,702645111263600673),(1588,1153060608331727055),(1590,140754468593854),(1592,8264843959344669401113),(1593,140754199961753),(1594,495455339417083952),(1598,1153060609606779089),(1600,1130507972356915350),(1607,1387172460931538997),(1614,9445872512799289622648),(1615,1008928926440464542),(1620,123155571064928),(1625,1387231836975366197),(1626,270245117921886216),(1627,1387164214594297909),(1632,118211393142934),(1635,139104932905160),(1636,711652309847171095),(1644,196266852524068),(1649,292184982837694851586690695190),(1651,3800484190578979282969),(1652,9445872500154838753433),(1664,9445854488503766229175),(1669,1139547610359275720),(1674,68726255165469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e27e84eb0025 0x50607981410945 0x3cc0a089691789 0x24a008c0af0022) (w 0x1942049c55316b6 0xf4423f8ba10056 0xd241cc863e8057 0x8ae01788b48283)) (q (w 0x8c61568603105e 0xa160dd813518c1 0x3f407b80c90e8d 0x3f41a982ca81fb) (w 0x59c12b852506ce 0x1e6207ec2850f5e 0x3f43cd816b026a 0xb4453681fc81fb))) (q (q (w 0x1faa128c25304a2 0x3c40738285817a 0xa2c0b3816b04a2 0x3f607e895f01fa) (w 0xd9c0b2807f0075 0x1543de836f0a4a 0x5c40b38257055a 0xee09a80fd02f6)) (q (w 0x62401d81350fa1 0xd4201dc0fd02f6 0x1563e887f10186 0x1f3c23884b50fb5) (w 0x15409a87bd0202 0x6240b8817b0076 0x324083403b81fa 0xec1b382571252)))) (q (q (q (w 0x1e6a03fc0f700ab 0x1e62061c17b02d6 0x257a061c0c302b6 0x1fc09a80c302d6) (w 0x3dc14280c281ef 0x30c129834301ce 0x1fc01d8257026a 0x1fc40b887ae80ff)) (q (w 0x5e43de40f78d52 0x31c43d740fd8306 0x27c02a415b98c2 0x59c03f836702c2) (w 0x4d4061815b0a4a 0x640b587ea80ab 0xd0c05d80bd015a 0xec02a828b04a6))) (q (q (w 0x6243c6401984ae 0x62c3d7403b8eea 0x18745874055830a 0x27e119885880ff) (w 0x2b6293852b0079 0x7a205ec6050461 0x198c0a940c38a3a 0xee02a803a82a7)) (q (w 0x23fa02ac02f15c9 0x63c31841718bfe 0x62e27a86da830b 0x4c20c7c02f0fad) (w 0x2c0a74131802a 0x7a62c585b2829f 0x9a02dc00700b5 0xe742cf40278c06))))) (q (q (q (q (w 0x50e0c881428463 0x7fa0c8c58b05dd 0x74400041ff91d6 0x9462fa82648003) (w 0x94e156896f12d9 0x11fc28e81d71821 0x2f8c43a4265802a 0x108a142c02f0f66)) (q (w 0x9b456086b112fa 0x28da145c04f04fe 0xd041358ac912ba 0xaee22a858e8533) (w 0x41a15fc30702ad 0x3c6206811d01e2 0xb46078839f020d 0x41a177c2330f75))) (q (q (w 0x13c43c240ab8156 0x7243d8431789ca 0x4744c980aa8643 0x21b2055ca7f01ea) (w 0xa43d1411d8402 0x1824143875e8403 0x2f141a6885b0bfe 0x12ec25a88b1018a)) (q (w 0xa1e25d88bf0be6 0xcb606480b50e9d 0x20740598969050d 0x12d44588135018a) (w 0x4b2143c4bd1146 0x4b6062886909da 0x17c430481c90ea9 0x17c41838962865f)))) (q (q (q (w 0xcde19788be866b 0xa1e14380bb0f5d 0xae4162836503f9 0xd0e1a081708573) (w 0x17ec0f380270c11 0x33407a88c110b6 0x21a405283bb079e 0x216c2ff832e8697)) (q (w 0xb243268610869f 0x2ecc16b84a517e2 0x5ca1a8c02f01ea 0x25742544353805e) (w 0x216a1acc3411462 0x2cc4b4435f85ae 0x2c1c5ed88c886c7 0x2c0c2094365917e))) (q (q (w 0x201c5a3859b0fe2 0x22fc30181e7040a 0xb5407f885b04fe 0x27821b5c02f1182) (w 0x29440e86511982 0x83e2a9820e86df 0x21c41b8c0ff1545 0x31d42d6804086eb)) (q (w 0x166461c826b117e 0x225448788710582 0x18745e5865d0a02 0x10640e84130c42) (w 0x201c43885cb10b5 0x166c01788c117b6 0x231c09a82c1917e 0x2ec14388c70082)))))) (q (q (q (q (q (w 0xe060178582850f 0x21c2000c33b0001 0x24cc30686130dbe 0x26a445f433b97c6) (w 0x1a9c110887102d6 0x26442d80f5177a 0x2fe43f8847f0fa2 0xa1c19d838b1162)) (q (w 0x150204cc3e50abe 0x21c4542891b02aa 0xbe418883051192 0x2a14063438988fe) (w 0xe4629d88c8818f 0x1f441c48871018e 0x92465440c79056 0xe2404c88c1072b))) (q (q (w 0xcec1c588b108fe 0x26614387d107ca 0xd2c0638ba113c1 0xbc46385f9189e) (w 0xcbc46440c7917e 0x22c41f885fd0733 0x22fc01788c7018e 0x22c43008336818f)) (q (w 0x26445180c71182 0x231c1f882871192 0xe6219bc2870676 0x313c1a589e11742) (w 0xcec46383370bf6 0x22fc2fc80c71182 0x26614380991146 0x37c364898f0125)))) (q (q (q (w 0x24e13f8cb7040a 0xb4c18a80bf0161 0x1b1c049885b01ea 0x21c41f284bf0e2a) (w 0x181c08683350b0a 0x23042fd847f0926 0x5e2f980168127 0xe2404c8093117d)) (q (w 0x2fe43f882870fa2 0x24e23f83951192 0x161a058c47f0729 0xf442c240c7989e) (w 0x2f7c654860f178a 0x24c05880c70a82 0x24e303809908fe 0xfc446483110a75))) (q (q (w 0x24e14387d10126 0x21c442d82d706c9 0x2e204cc8c717c6 0xac42688b630002) (w 0x1b2436788f50d6a 0x2c60f3827f0c06 0x9fc0f38763117d 0x230443883050132)) (q (w 0x24c463802f17c6 0x24e0dd82870fa2 0x16b42ee8b150cb5 0x23d44c7856716fe) (w 0xfd204cc1e70c06 0x2e841d9849104d2 0x313c23f886913c2 0x31c1e882aa818f))))) (q (q (q (q (w 0x2e841c840c7903a 0xac61c4836f01bf 0x44c349897d1965 0x1fc40b482b1019a) (w 0x1140e0885b1276 0xdac55143158712 0xcdc18a88c6866f 0xcc5e2431590e2)) (q (w 0xcb6196803387a2 0xe2429d4315862a 0xac424f802b1192 0x37c4f042b1903a) (w 0x31c1c482b110d2 0x37e3e88c4f062a 0x23c4297818d05c1 0xbc23f8bc51822))) (q (q (w 0xffc08d83de831b 0x55432484768563 0x63415889e10a56 0x2a8c0f585cb01fe) (w 0x12f4463802f0cca 0x207443880df1146 0x11fc04987af050e 0x11dc446864881bf)) (q (w 0x27840c6c52b0892 0xbc0f5881d0562 0x25f421d88be8563 0x2f1406681130d26) (w 0x1443e8817b0562 0x2b52158c8a30f5e 0x2f4c47a885b0682 0x274089874f0d22)))) (q (q (q (w 0x33429787f10192 0xbc4608bc51822 0x3545b78b7a813b 0x95c533431583ce) (w 0x1fc418a885b045a 0x15400780070a5e 0x274460881d07be 0x63401788a300a2)) (q (w 0x207402882b1013a 0x228c3d787d102f6 0xa1c45184bd118e 0x15606f80930f5e) (w 0x10ea04ec32d018d 0x27418288bf01d6 0x1f4406f817b00aa 0x15604987af050e))) (q (q (w 0x21c42e58ce710b5 0x230445888bf09ae 0x91403e40c7805e 0x2d945a1833918da) (w 0x21c445f817b04d6 0x197442d80ff01b6 0x22c440e8237160e 0x11a06fc02f1182)) (q (w 0xdfc2048619039e 0x17d42cd88890206 0x1d1437288f704d6 0xc2c0bd89ad0dd2) (w 0x232444388bf008f 0xa1c3e880c701be 0x12d4463802f1182 0x24c3d780551162))))))) (q (q (q (q (q (q (w 0x231c063837110e2 0x1f4402a88b1096a 0x15604987af050e 0xb4c00389930021) (w 0x2fc078401188fe 0x299c5e981068127 0xa4c07d82b8818f 0x4a4041810681bf)) (q (w 0x20e0b08165024e 0x218a02dc06d00b5 0xbfc647406d8526 0x3c60f485c281d7) (w 0x32d2036c0e700d9 0x1d7a073c04b03a2 0x4c48141278b2a 0x12944b483c28027))) (q (q (w 0x3c00587bb01e6 0xca2003c47f000e 0x1a7c09f412989e6 0xd6c02d413f8a3a) (w 0xf423a843703fe 0x80c2bb81cb029e 0x4fa02dc51d0016 0x11fc60886590892)) (q (w 0x2fc16841618a3a 0xd5416981b100da 0x304434f82aa80db 0x636005851d08fe) (w 0x11fc2658bdf0699 0x80c0f5803c83a3 0x28343ea41cb8396 0x148c01e41ff91b6)))) (q (q (q (w 0x139414a4203864a 0xd2143c54f0a96 0xd653982870a42 0x14bc1b381010ae5) (w 0xf5c5c184a08203 0xa4e32b86590bca 0x1d9a100c2010f75 0x29401e42b18016)) (q (w 0xf2052c19d01de 0x4ae0ca812b0102 0x217a0cac61d0551 0x882154c5fb0bfe) (w 0x21ba110c49d100a 0xeec04c40898112 0x26625184a70bca 0x7f215cc16b0ee5))) (q (q (w 0xfc32d82cb04aa 0x105c0668098807f 0xfe2f5803e84ab 0x199c0d8815100b5) (w 0x59c19c8c5a80b7 0x1af20a8c9ad0f26 0xb2e19f8345068e 0x7161ee81c50079)) (q (w 0x1e642fd80190761 0x1ecc3d187bb0f4a 0x65632f819485a3 0x29d414a80c30a9d) (w 0x1c3a061c65f0426 0xfc25343158872 0x5a01fc0f51766 0x37451040178bf6))))) (q (q (q (q (w 0x26b206ec0ed02ca 0x1bb419983090032 0x641bc40ed8ebe 0xc541e341658952) (w 0x3c44f743158862 0x1bec18a84990a26 0x79c0f282b70d82 0x28542ec85df03c2)) (q (w 0x1d7c36e80e10372 0x1d6c3a287530e1a 0x6ec3d140f185fa 0x217c5d987b28373) (w 0x219c1aa887c83cb 0xc560dd87b0856f 0x1dd217fc2ff1669 0xafa150c79b0542))) (q (q (w 0xac60842bf93f2 0xae0058ba1015a 0xca643383430ff9 0x1eea196c4bb10b5) (w 0x10645ef43338976 0x196c30486170eaa 0x1ecc0d383070bf6 0x134c2f9847f0f76)) (q (w 0x30f40608bde834f 0x1eaa0a7c47f029e 0x15219dc4b70976 0xca443e433f8976) (w 0x2c06283628653 0x1f743d4877a8687 0x17cc433887d0ffa 0xcb619687a28697)))) (q (q (q (w 0x1322199c3331191 0x11fc5f284a301d2 0x3a419d805481d3 0x27e412a81fe86c7) (w 0xcb43af87530dba 0xac25083430c12 0x11fc15480e906c6 0x12dc45240e98be6)) (q (w 0xf0c0e185ff065e 0x70e0748301029e 0x70c45f834f1191 0xc0419d80e9029e) (w 0xcea074c05501d2 0xcca0a7c0e909a6 0x70e07484d30056 0x70e0e1814f00a9))) (q (q (w 0x17ec30483210ea9 0xc0419f85f30f66 0x70c07484d3029e 0x95446d40e980aa) (w 0xaac250414f90ce 0x3a4005847f17ca 0x219c11287a281d3 0xca20e1c47f0d3e)) (q (w 0x1eec0a78bf900b6 0x17fc0b8833903f6 0x3a426580cd0386 0x53e3af86dd0ea6) (w 0x4120fdc1c910b9 0xf402d80d1042e 0x199c0b0843708d6 0x70c0a781f681a3)))))) (q (q (q (q (q (w 0x4720a7c5f301d2 0xaa442e805b17b6 0x1e8c0fd87550c12 0x53c2f980e9002a) (w 0xcd41a087f282c3 0x3a400a8bf9023a 0xcd43d8411d8bfe 0x3442ff811d0f4a)) (q (w 0x1d7c36e81710672 0x53c0b085ff0c12 0x33423f869f002a 0x12f42f980e90996) (w 0x304423f869f0556 0xb1a068c00b01d2 0x178443687cd0cce 0xaac13f89f9057e))) (q (q (w 0x22bc2f786090ebe 0x5406888570bfe 0x7b4608847f0d3e 0x742068c00b01d2) (w 0xab40f2851b062e 0x1e9208ec47f09a6 0x4fc0eb8449034e 0x304400a811d0abe)) (q (w 0x132c07d810703da 0x134c074847f0d3e 0x1a7c60882ab01a2 0x12f400580e908fe) (w 0x4fe44088a4823b 0xc1c00a81ed115e 0x540f6811d115e 0x1a8c5ef414f81d2)))) (q (q (q (w 0x199c1aa826508d6 0x132c07d8107002a 0xaaa07dc47f0d3e 0x47407d886d029e) (w 0x1a7c60880d109a6 0x2c23f80e9002a 0x13f4330808681a3 0x41a074c47f0c3a)) (q (w 0x21ca07dc34d12e2 0x7243e9411d8392 0x3de07b87a4829f 0x34428e84b700a9) (w 0x1eec5d087aa82c3 0xc1c0e087a282e3 0x1eac3d282f3139a 0x149c01e847f0176))) (q (q (w 0x2c0b080d10a56 0x229c2708016834f 0x3cc25283d10f9a 0x2bc05f81070492) (w 0x229200bc16108fe 0x21b43e683051352 0x236c2fd895281e7 0x21f43d4834b0b72)) (q (w 0x11fc05d80f31742 0x14ac293803d0a5e 0x3ce2f9816101a2 0x13220e1c0bb002e) (w 0x75e23f82490f7e 0x70c0f2c3071471 0x1da2079c0f30176 0x9ac37284e1012a))))) (q (q (q (q (w 0x17cc0d382fb0f32 0x1e9418387ab1742 0xf40b080f302e2 0x256068852b0a4e) (w 0x3ce16980bf01f5 0x18240938867056e 0x75c46d85fb000e 0x22bc469836d0be6)) (q (w 0xf404a80e902c2 0x1e068852b0a4e 0x3ca07dc32f1149 0x229c42b824906aa) (w 0x11fc07d85fb0bfe 0x2ec00b40f382c2 0x1f542fd832e802f 0x75c00b83110fa6))) (q (q (w 0x25400380f30176 0x5c419787b0800f 0x3442958527007a 0x277200bc161000e) (w 0x2c944e9834d0796 0x17ec2ff87b30f46 0x5c400b85d50ba2 0x3442958527007a)) (q (w 0x1e0b080070f56 0x3f43e3816d0fcd 0x5c05d80f6802f 0x58407988ae802f) (w 0x14ac293803d01d2 0x1bc10e409581a2 0x11b41fa83d1049a 0xecc05d818100c2)))) (q (q (q (w 0x149c01e852f012a 0x1be0b380d10a56 0x2cc062831d1789 0x1dd43cc846d0686) (w 0x1eac0bb816d0766 0x1c00b806f0f36 0x149c01e852f0a3a 0x1e0b080d10a56)) (q (w 0xb944b48269064d 0xecc05a8491026a 0x6ec3d580c91742 0xf428e847f000e) (w 0x584068852b0a4e 0x34428e833f0016 0x1e068851d00aa 0x1ac03883610105))) (q (q (w 0x11fc0ec40178016 0xa9c2d482da80d7 0x71c492865d015a 0x1be005802f121e) (w 0x1f7a038c0d50add 0x2294041c1d319b2 0xbc18384b9114e 0x136413e856d075a)) (q (w 0x3461d980ac812b 0x25400584770ada 0x2ec3d9409589b2 0x1cc3d840e98faa) (w 0xeb4074808300e7 0x25401783070ada 0x25626c84e104fa 0x254472802b14c9)))))))) (q (q (q (q (q (q (q (w 0xeb404188d081d3 0x236405d87db060a 0x11fc5ef849100d6 0x3a607487b909b2) (w 0x22ba055c2d70155 0x2ec3dd84b901a2 0x34600584770ada 0x11fc30e865d010d)) (q (w 0x34626c80d101e7 0x1f743d48183144d 0x28ac42e40f781a2 0x3da07dc02f0b06) (w 0xdb426c80d100de 0x2aa04ac0e9012a 0x136407940ab81ea 0x230404188be81a3))) (q (q (w 0xbc28e83ad060e 0x104c005856d08ee 0xe0c195818e8107 0x54c28e8547052a) (w 0x34404140e98cc6 0x37a041c09509b2 0x732007c02f001e 0x11bc01e40d19156)) (q (w 0x79c1ac40df88d2 0xbc07440f38c06 0x3de13e88e481d3 0x25404188c703da) (w 0x256187821e8107 0x14ac01e83b30a3d 0x136423b856d0a4e 0xecc2c140fd8016)))) (q (q (q (w 0x15b433280ad0c1a 0x2c01784d908ee 0x179c4028654815b 0x3f2093c2c50592) (w 0x83c3d840ad815a 0x19941d6868f0f46 0x2b43d987a50ada 0x2b6017808309b2)) (q (w 0x2b443883370f5d 0x24fc56340ad8106 0x189c04184d908fe 0xcc4f9879481fb) (w 0x166c0e98107090e 0x203446880b30766 0x2c440628343025a 0x13843ed8a650a6e))) (q (q (w 0x3f400588e508fe 0xce05688c70f72 0x2b606c802910c9 0x744497800905c1) (w 0x20c43d84d90996 0x220446840098066 0xac4080826081fb 0x6ac2a541018cce)) (q (w 0x136428e86670012 0x26019808310f6 0x220b0c02f1a01 0x2626c803301d2) (w 0x219413f855711a1 0xeb408388d90022 0x2f7c24880af00d6 0x21ec00484d908fe))))) (q (q (q (q (w 0x1bc43e40118106 0x21c426c87c709c2 0x240088be30106 0x4407480090176) (w 0xac472400989b2 0x2994008c8d11a2a 0xce46387b90fb6 0x1ae4638a650f71)) (q (w 0xecc23683270209 0xf429783230166 0x313c5e284a1018a 0x2b343ca8343025a) (w 0x74c01588e50b36 0x11fc019806b11a2 0xce00588c70f72 0x1f6c0b483110419))) (q (q (w 0x132c16387fb019a 0x2428e86670202 0x22b402880ad11ca 0x1ae43d80330f72) (w 0xa8a037c00b0519 0x2c0cd40838016 0x31600587e88167 0x2fda074c00b0fb1)) (q (w 0x2c18f41018016 0x5a60058368820b 0x8da0b6c00b0521 0x2c16e41718016) (w 0x66e00583608303 0x71a0a1c00b0285 0x2c09641a78016 0x2e00580c6825b)))) (q (q (q (w 0x1aa063c04d02dd 0xca035c033002a 0x9f4035403383da 0x302019c03311ca) (w 0x187423f808702aa 0x21e313893f00d7 0x23943ed8d1511a1 0x9fc2114087810e)) (q (w 0x219429488d08183 0x1c7c29c850509a6 0x1174135837b0dd6 0x60c0198009115a) (w 0x231c04387db060a 0x24142f2803e810f 0x1f6a01fc52f06ce 0xca008c0870022))) (q (q (w 0xcc43d805b0396 0x33452d87fa80b7 0xc1401984cb17f2 0x2364301805b04fe) (w 0x2342043c7db0022 0x3a43fd8341178e 0x2194171827f010e 0x9ac182836d0066)) (q (w 0x16e3ed801100b6 0x16c07a84cb0021 0x4600880150066 0xca02dc19907b9) (w 0x2baa008c0110176 0xaec0f185390a12 0x5dc13684611776 0x94456880c08067)))))) (q (q (q (q (q (w 0x331a043c1d30bee 0x14643d140c1805e 0x1ec43098bdb153a 0x1ecc06087bb0b06) (w 0x3a600884b9005e 0x1b320aac0c10021 0x160c452860d17b6 0x3a40aa88af005e)) (q (w 0x36461c40e98022 0x25f406840d9855a 0x34637186e5131e 0x712074c0e900a9) (w 0x18441408c39070a 0x7ac28e86630526 0x3a600880e9005e 0x1e646980790fe5))) (q (q (w 0x11fc07a812f06a1 0x2ae0d080aa825f 0x30443e8a9d10e5 0x5565f1802f10ea) (w 0x2f8c0aa812f10a1 0x236c5ed88ca82ab 0x3cc464416f805e 0x2f6c03c41778fe2)) (q (w 0x5dc5fc82990ffa 0x5540608bf902de 0x219c5ed885c80f3 0x2ac3ee412f825e) (w 0x4ba055c8670f2e 0x1e60aa80790182 0x147426581170261 0x1e433186110cc6)))) (q (q (q (w 0x6b203cc01101d2 0x219a074c5e11272 0x21ca08bc87d05aa 0x4be469885d1632) (w 0x8145a380cd02bd 0x9fc0f3860304f6 0xbc43388db11a6 0x14bc07c87d48263)) (q (w 0x55646587f51a2a 0x3e430b89a10fa5 0x1fcc13f852f04ce 0x90a0afc87310ba) (w 0x22043f28b3901f2 0xbc0aa815f153a 0x13fc3e940f98262 0xecc4be84910bc2))) (q (q (w 0x97c5a3803d0dae 0x199413f81e70c06 0xbc465887310ba 0x217a0aac47f189e) (w 0x254401e4087810e 0x2a74121812d052e 0x5542cd8881010e 0x313c23f813101f2)) (q (w 0x1162043c02b005e 0x220423f81e5139a 0x21c2e5887310fa 0xac3dd40878056) (w 0x1e8c3d88a9d01f3 0xbc3d987a50b96 0x5419b8870825b 0x21e096808702ab))))) (q (q (q (q (w 0x4c4096c307037d 0x6241b68c39160e 0x11643ee4131810e 0x273409688d309ae) (w 0x4c40c4847f0056 0x541604131810e 0x4c6098802b0826 0x4c43d88bdb01f1)) (q (w 0x4403c8009010e 0x2484035887c810f 0x6843c1406b97c6 0xbfc31981e50066) (w 0xc570871b0e82 0x166c2fc81d3021a 0x21c40ed872b0eda 0xfc1738ba70fce))) (q (q (w 0x1ac54e885105ae 0x434017828510e6 0xac46d403397c6 0xfe01788cb17b6) (w 0x54450283071401 0x63c04c86e30d5e 0x674482852f0bca 0xfc0f3802f01de)) (q (w 0x1d8c11d87fc80d7 0x1ac3f98bdb100e 0xfc13f81e70532 0x2f6c015886680d7) (w 0x94a04cc06b10ba 0x27342cc85eb0472 0x125c083827911de 0x2dc0a381a108c2)))) (q (q (q (w 0xbe418287a90156 0x234c0e985f91352 0x3c5838167025a 0x26407a82d705ce) (w 0xcc01f8be300d6 0x3cc094841280d7 0x26601f87f3117e 0x201c3b1823b0825)) (q (w 0x2ae0f3827f17b6 0x1474331805b0149 0xfc05588bf0132 0x217456788be807f) (w 0x2c1c094835e80b7 0xfc02d8bdb0826 0x1e4043803300d6 0x8c2004c0110012))) (q (q (w 0x2409c40118046 0x12bc45d40338f72 0x8f201fc7b90012 0x6cc46887950b36) (w 0x239401987b9006a 0x2445d88d903de 0x21ec01f88c70cce 0x22ec67388d080b7)) (q (w 0x1ae3dc805b0012 0x31645d483b302b9 0x32042dd81fc80f3 0x8545438659101a) (w 0x1e4067866706aa 0x67c0d5811b15c6 0x199c0678035052a 0xcc004803f118e))))))) (q (q (q (q (q (q (w 0x219443d805b0abe 0xa54099403380d6 0x1e540c587da80b7 0x166c046826f0536) (w 0x772035cab311a2 0x12445640798012 0x267c3fd816900f2 0x197c4cb84f305f2)) (q (w 0x12600488bb0c3a 0x267c3fd852500d5 0x12447285f7060e 0xcc3dc88bb10ca) (w 0x12601f88c70012 0xf8415381491515 0x197c4cb84f3112a 0x2445d81ef0c3a))) (q (q (w 0xfc463803306da 0x9f4019403f8092 0x212019c03f11ca 0x2fc072403f879a) (w 0x2a4c594404986ae 0xcc45d8045059e 0x402035c8d10012 0x236419c893f193a)) (q (w 0x1b2447a84170566 0x21ec13f80bd196e 0x1e600488e511a2 0xc0c0a681970a65) (w 0x219449f823f13be 0x21ec29a803300f2 0x1e607e800911ca 0x124114805f098d)))) (q (q (q (w 0xd2408088d88093 0x1e5439c8081154e 0xd6c468828b0c2a 0x3843fd8197019a) (w 0x21ec03c82d310ca 0x2445d88e50066 0xfc009405f915a 0x1c442e481df0b32)) (q (w 0xaf201fc26d08c2 0x20440680130856 0xd6c0a6803f0f2a 0x2bc05f8107127e) (w 0x1fec0cb80cd00d6 0x1ad445d807901c2 0x234465b86cf0e8a 0x219400488e500be))) (q (q (w 0x4e019887b05a6 0xfe139838d0b7d 0x2bda009c0fd0025 0xe4c468831b0516) (w 0x65c49f835b12d6 0xcc45d80e10ff6 0x22b4009807910f6 0x88202fc00911ca)) (q (w 0x21940ea830302da 0x21ec01988e500be 0x3f40098079019a 0xc0c0b6812680bf) (w 0x384432835503aa 0x239449f80490ff6 0x3f4066887b1176 0x4c03c80330012))))) (q (q (q (q (w 0x14d41c5401380be 0x269a024c0091176 0x2cc0a186770072 0xe60d1835b071e) (w 0x24fc174807f13ed 0x1d0202fc87b11ca 0x9b44688b770392 0x2b5a035c79508c2)) (q (w 0x65c0958017007e 0xe408a806106b6 0x17c18887db00d6 0x14343fd819706b6) (w 0xcc00488bb0a0a 0x12400982f910f6 0x113415a8794802f 0x1c8c634824f0882))) (q (q (w 0x2194403861511b2 0x13642cc8303045e 0xba43ed814105da 0x2f2c30e86611236) (w 0x21ec01988e511a2 0x5c024801305f2 0xe605d87da802f 0xcc00980170622)) (q (w 0x5e0c189aa8027 0x4c01988d10072 0xfe33380348027 0x221437e8c2708e9) (w 0x1b2a024c4f30aa2 0x1e5460d85f702fe 0x124613880d11ca 0x9fc19283dd1332)))) (q (q (q (w 0x1fec2928199060a 0x231c00488bb0496 0x94a02fc0330026 0x2fc2f5889510aa) (w 0x18627982f70cbe 0x2342035c46f13f5 0x1aa03cc26d1652 0x13c03c406b89e2)) (q (w 0x2b447283110f2a 0x1e64568013118e 0xb7c62c82cd01bd 0xe2035c1b100d6) (w 0x231c019806b00f2 0x3da03cc8650026 0x21ec432805f0cbe 0xe400988c700f2))) (q (q (w 0x7e407b40398066 0x231c019806d10f6 0xc3202fc0390026 0x16645b588e50bee) (w 0x22c0c3807500ee 0x237444c804f08be 0x1a34372897d04d6 0x5ac4d686e90e8a)) (q (w 0x13e1828013118e 0x3dc32f82130091 0x13c3ca81af0093 0x22b43ed805f0ff6) (w 0x231c019806d10f6 0x122027c0390026 0x1b443d804f034a 0xe400988c70066)))))) (q (q (q (q (q (w 0x12605d80328073 0x223c5f980f710f5 0xcc01c83e50332 0xfa027c013118e) (w 0x21940de887b0362 0x231c01980091176 0x18202fc0390026 0x231c1f28bf30232)) (q (w 0x1fec02f80f700c3 0x4c01c826d009e 0xa9452940758066 0x199c16983970726) (w 0x1d443d81b106aa 0x13c3fd805f00c2 0x231c019879504da 0x13e3ed80390026))) (q (q (w 0x2394035827d10f5 0xcc02781af17e6 0xe41f28013118e 0x12e43d640138092) (w 0x4a019ca131142 0x16401940398182 0x4b2024c4ab0012 0xcc5f1886d0306)) (q (w 0x1f3427080090026 0x1540248039115e 0x9fc4f280e88073 0x2408888bd10b2) (w 0x6fc45e40498026 0x13e00980090222 0x12402785cb10dd 0x22f40be831109c2)))) (q (q (q (w 0x2402c81110f5a 0x2f8c43e40498026 0x2f8c428404f8f76 0x30e4583405f8f46) (w 0x1ec45f1887280c3 0x1ad400f820880d7 0x1b3c26885a30e5a 0x43c0e982050c2a)) (q (w 0x79c03585f90aa6 0xa14490804f0c3a 0x200fc27f07ca 0x2d8c56480b909a2) (w 0xbc41688cb03ce 0x23d4359874504fe 0x26b437186e70dd2 0x7c18280130a52))) (q (q (w 0x5c42840018026 0x43d18be310ba 0x60318013095e 0x5f40c1801f00bd) (w 0xe400980630002 0x45c55140018092 0x2c1c027401f90fa 0x31cc3d840398a32)) (q (w 0xe400b88d30cba 0x1240008013095e 0x5e440806a8003 0xe61888013095e) (w 0x138401c8311037d 0x4a01cc0490002 0xe40be8183002e 0x1d8a000c0010622))))) (q (q (q (q (w 0x1f4c0f388070476 0x1f1c01787d50fba 0x9fc009879917c6 0x4c3cc8be30a92) (w 0xb5c58387dc802f 0x2f8c00b87c50a92 0x1f3c00984af0f32 0x602a80010012)) (q (w 0x19c12d819f072d 0x2b2420b820b0672 0x23d435a805103ce 0x2f40ab86c90d9e) (w 0x22f4188802f116a 0x19bc00480a70222 0x162442c40178026 0x24450886f002e))) (q (q (w 0x16ac61c40178026 0x14d42098ba3021a 0x229a01cc0130002 0x1b2447a84170966) (w 0x317c35580db02ae 0xc44009802f002e 0x5ca01cc0010072 0x12629a802f122a)) (q (w 0x5c1f4866f02c1 0x5e00080390026 0x104c5f1813b0401 0x33a43d240398a6a) (w 0x24542798ba30072 0x14600985350826 0x1aa02cc0590f59 0x19e142805f953a)))) (q (q (q (w 0x4c5f187a30026 0x1ae000801700a2 0x2144009801700cd 0x400b805100d6) (w 0x4c28c8ba680a3 0x5e000801700a2 0x104c2fb80d11359 0x22dc08888b51142)) (q (w 0x4c01780091106 0x1460bd83050a6a 0x14602884d7023d 0x1ae5e688d714ad) (w 0x14600b80510001 0x13cc5d18ce91871 0x4c209866906da 0x23c37240758a6a))) (q (q (w 0x266406f87910936 0x92c3fa866302a6 0xc1401787b310be 0x9fc058829c80ef) (w 0x1dc42e85f7060a 0x317c135824117b6 0x40098075005e 0x240288059002e)) (q (w 0x1dc09f807480ef 0x1d600b83050002 0x14d40178d0b0825 0x3ec04b40778026) (w 0x1dc5ed8013055a 0x14400b800100ea 0x32c05182f6802f 0x46408d8ba9004a))))))))) (q (q (q (q (q (q (q (q (w 0x53414a85510a8e 0x2401784f31746 0x4c29a84130cd2 0x207a028c0170002) (w 0x9406580a10146 0x46c14a85471752 0x262400484f3029a 0x4c01786691722)) (q (w 0x2a7445940258002 0xbc00488b510b2 0x345446540758026 0x36c1034077805e) (w 0x1e613f81e702ae 0x21740e9825903b5 0x317c188807700f2 0x17c3d14077805e))) (q (q (w 0x844428405f850a 0xa1402f8be310e6 0x17e009807500ee 0x4c2c48d1510e5) (w 0x17e028800100be 0xdb40868c39174d 0x198c60c803480eb 0x232c42e87b101e6)) (q (w 0x4c0178bdb00ea 0x17c02880170002 0x2f6c00488b280eb 0x2f6c01788ca80ef) (w 0x3ac04a806a80f3 0x25f426e84e30bc2 0x1b8c372812d131e 0x222c3d889ad01ce)))) (q (q (q (w 0xd46398167119a 0x1dc03c86010cc6 0xc442fb8013002e 0x2f6c13580750002) (w 0x1f1200bc05100be 0x1f4a014c13b0052 0x1f542c487c5153a 0x2f8c01487dd005e)) (q (w 0x19a467440298026 0x9414740519746 0x2e8c27980511872 0xa400985350826) (w 0xa42a480170002 0x22f2000c001002e 0x2f2c46d40178222 0x960098001005e))) (q (q (w 0x45e58a130825 0x4c5f18009002e 0x13e5e5804e8053 0x5c01487ff10e1) (w 0x2014c0090026 0x338c46940519796 0x7c13f81e701b6 0x5c012860100a2)) (q (w 0x402780090026 0x4f464f401f8026 0x2c4c44b81f10bd6 0x18740d38061020a) (w 0x1164004810d1242 0x21f428080290026 0x1e92012c01f0002 0x400f80250176))))) (q (q (q (q (w 0x242578016803f 0x43402040258026 0x9600080250026 0x26a2014c0bb0f55) (w 0x1cc64f81850076 0x69c44b82f90176 0x116430e865d124a 0x428081370052)) (q (w 0x24009801f004a 0x15400980170956 0x2ec3dd40178012 0x5e0008025002e) (w 0x31437485ad17dd 0xbe41988599135a 0x19741358925121e 0xe1c0d58782803f))) (q (q (w 0x1a2c14a86b10aa2 0xcf4097814d03a6 0x427d80d90092 0x845d1810d0cd2) (w 0x7a012c013002e 0x53414a855102ce 0xdb461c8a6b0b06 0x19a401784fb004a)) (q (w 0x5c0108ba3021a 0x7a012c0130002 0x2e7c3ba879b02ea 0x30e45358583067a) (w 0x2e8c01c80bb0f4a 0x84334802f09f6 0x40098017004a 0x189c0048318802f)))) (q (q (q (w 0x5c16084af002e 0x172c3d140098026 0x4c03380bb0f4a 0x2400fc0170002) (w 0x2ec0048017012e 0x162442f40098002 0xd4a012c02f10ea 0x2400980298cc6)) (q (w 0xbc38288748073 0x2a7438288728077 0x2401c80170076 0xda01dc0130002) (w 0x1adc1c387830352 0x21cc0e981db0e5a 0x5c01d80250e0a 0x4c00080090072))) (q (q (w 0xecc111826e804b 0xa5444881470f1e 0x54c0a58035067a 0x17dc0128bdb0cc6) (w 0x4c01c8459002e 0x96000800909ea 0x69401b401f803e 0x7c18388810f62)) (q (w 0x4c00b8039004a 0x152000c0010012 0xfb446d4009895e 0x1f7411987ce8027) (w 0x7e1198088802f 0x9645e828310dd 0x1eb201bc4bd0001 0xdc2588039800e)))))) (q (q (q (q (q (w 0x1c42c40378002 0x10600388bc8077 0x21ba024c0070fdd 0x1c458404f800e) (w 0x17e04f886680a3 0x22c2030c8d510f9 0x1ae0038067804a 0x16a039c0071165)) (q (w 0x1c000405b9406 0xbe44d4807280eb 0x154061899702ce 0x1940f780890976) (w 0xdc00080750026 0x4c25a88bc8027 0x2009c00100ea 0x8cc03340658976))) (q (q (w 0x1dc249806a80ef 0x8cc45040798002 0x52416d82a680ff 0x256c32f80c3046a) (w 0x1fc119829f1662 0xdb4000800707e2 0x157c01b806500f2 0x29cc10140138026)) (q (w 0x12d40204065850e 0x2282009c0010026 0x1c3e74079800e 0x1960cf80648103) (w 0x1e400388b10cce 0x1ca042c04f0092 0x1ca043c00117b6 0xfc0d587cf1a2a)))) (q (q (q (w 0x4c0038087009e 0xcfc000803700f2 0x4e00084b50002 0xbba01bc0010072) (w 0x18243aa80130392 0x42f980370bfa 0x702009c0130f62 0x4c00080bb0f52)) (q (w 0xe62568000806f 0x1ff2039c32f00e5 0x1d400087ef0466 0x1d40308000810f) (w 0x2ec17a8cb680c3 0x22e00980751166 0x40458233006d 0x17c030875f13f2))) (q (q (w 0x1d4303882f0c12 0x22f201bc0010be6 0x1d400f80750072 0x7e01b836d0002) (w 0x4c0d8803f0245 0x15403380770002 0x1d401b836d003e 0xafc3af401f8002)) (q (w 0x47400085f30c12 0x181c41786090eaa 0x1d4000801f0be6 0x214419a885c806f) (w 0x1d4303882f006e 0x201bc01f0002 0xe601c805f80e6 0x4c0d8803f1149))))) (q (q (q (q (w 0x1d540e4805f0962 0xe402a85f30c12 0x4303882f006e 0x4a00fc01f00ea) (w 0x1d400b80378176 0x21ac20240398002 0x22401c88c50baa 0x1d445e800100aa)) (q (w 0x260c0e984048073 0x21c15c816b0baa 0xdc3e7830503f2 0x17cc01c802504d6) (w 0x1d445e801f0002 0x1d405d87ce804b 0x220445940398026 0x9401c831100ea))) (q (q (w 0xe62568054804b 0x202fc001004a 0x133a030c0250962 0xb4c0578093136a) (w 0xdc0a7801680cf 0x17f4304875500ea 0xde00085f3004a 0x18243af89f90875)) (q (w 0x42f980250bfa 0x21f40d8806680e7 0x4c46988af00e6 0x40128233003e) (w 0x2292033c05f006e 0x1fcc29280dd03e6 0x26b419c82b902ce 0x1bb400f84a904d6)))) (q (q (q (w 0x1d7c009805f0b82 0x1d5401b80670622 0x17cc01285fd0c12 0x1b443940738002) (w 0x19c18885c100e6 0x17f43048755003e 0xdc00085f3004a 0x6030801300be)) (q (w 0x1e4a005c00f0015 0x18c1a087b701e2 0x3e3af86ed055a 0x126c01380e300a5) (w 0x16c1fa87990776 0x2bbc3cd8045003a 0x1ed4135800f0172 0x1adc37687ab0bde))) (q (q (w 0x209c3af86dd09a2 0x1c3d681e70bfe 0xacc0f085908027 0xd1c361401d855e) (w 0xff4362801d068a 0x2dea00ec2ad00c6 0x4d4040401f949e 0x409a40258002)) (q (w 0xde0008374804f 0x411682570015 0x406987ac8017 0x15c02e8106808b) (w 0x15e00080fe80a7 0x91202ec0010169 0x4064405f8002 0x19e000825680c3))))))) (q (q (q (q (q (q (w 0x9d2036c00104c5 0x413b40738002 0x1be000806e80eb 0x48203bc0010105) (w 0x408540818002 0x21e00081b68107 0x5c2044c0010375 0x40c0408b8002)) (q (w 0x23e00086f0811b 0x11c2049c0010431 0x434140958002 0x26600082ea812f) (w 0x8b204fc00105e1 0x400240a18002 0x28e000821a800b 0xdc200cc0010031))) (q (q (w 0x40c640a58002 0x276000809c814f 0xb42055c0010629 0x40dc40ad8002) (w 0x60008194815f 0x25e3d580971159 0x22ea058c41311c9 0x14446340b38456)) (q (w 0x13e027887a80a3 0x41a05ac5cd03f9 0x41a043c05d010e 0x1e6205bc05d00c2) (w 0x1ee2047c4e1011e 0x101446940b985de 0x2243cc40bb91a2 0x30e04487b4817f)))) (q (q (q (w 0x21a064c0890f71 0xbc04182c3016a 0x2282033c0a100ce 0x265c19f408383ba) (w 0xec024855505f2 0xa22024c4b50082 0x1262043c5a70612 0x2d623c867d0a0a)) (q (w 0x2c9c1e0801117a9 0x264400640118b36 0xeb420884911122 0x1dba006cb270022) (w 0x4942888a330986 0x4626e847b0c32 0x2d0a04dc47d0135 0xa82065c34101c2))) (q (q (w 0x336185849b11ce 0x89c34a804b0225 0x7c03880870dce 0x7e185834111ce) (w 0x2a025c04d05b1 0x24c05b400b80c2 0x1c6259808080c3 0x21e00380890f59)) (q (w 0x64a067c055095a 0x27c3d88799011e 0xac044809d02b6 0xe04309402b804e) (w 0xac3d588ad0146 0x23e0bc80ca8057 0x56c3cc84e10151 0x2763d8859b004e))))) (q (q (q (q (w 0x14c40cd806d00f9 0x197430e888d0caa 0x1f42d68ad280fb 0x27404f802702b6) (w 0x79c04785530f36 0x1ec43dc802f0f66 0x16413580bd0112 0x33c01580af00aa)) (q (w 0x1f625780808057 0x21a047c0090101 0x91c0f4409d8466 0x32205ecc510147) (w 0xc2c1bb408b8116 0x19c3cc833909c2 0x1ec43d787b9004e 0xdb4045809f0112))) (q (q (w 0xac067801904d6 0x31f44ab835c8057 0x2dac05b861d00e6 0x4a033c65f09e6) (w 0x2c9c5ac83ad08a6 0x2243d887a30b36 0x1d543ad87270e8a 0x17ec033809f104e)) (q (w 0x4e303855f0b02 0x2b2039c0890f55 0x292404482ad004e 0x160403980670026) (w 0xac303836d0abe 0xdcc0e781908027 0x16c3cc830b0206 0x3c4018c510f36)))) (q (q (q (w 0x1ec43d1859b02c6 0x21c3a2882d0112 0x1d543ad86ed11ee 0x9ac41488270ebe) (w 0x3e04e8a49013e 0x1ec42cd80bd02c5 0x1bb43a2808902ca 0x1d7c3ad80ed05fa)) (q (w 0x21c2fe88270ed2 0x27c524800f0032 0xac003826b013a 0x2e2007c0730026) (w 0x265c044805f1746 0x13740064013813e 0x2a44c7872709b2 0x3340b386e30dca))) (q (q (w 0x2543cc80350f46 0x166c01380b70cc6 0x1ec43da87b90bea 0x5402c80130112) (w 0x36015800f012e 0x2243dc802f0f65 0x23c006c00f001a 0x265c020400f80aa)) (q (w 0x1da417c84b50027 0x12402d801702f6 0x17c45eb875f0dda 0x5e00a882f0176) (w 0x1ec1e980530085 0x16040da810903ea 0x17401a8169011a 0x405b861d00ce)))))) (q (q (q (q (q (w 0x2c432f82f709e6 0xdb400b80150a6a 0x265a000c10d04d6 0x40108ba300be) (w 0x7b411980828003 0xa44578857115a 0x16dc06240018002 0x19c036806f0b02)) (q (w 0x12d402080130cbe 0x4e007800d0002 0x197c4cb805f00ed 0x400985350162) (w 0x2e8a009c00d001e 0x1fa00bc0210142 0x4c45788ad03da 0x3c0068001002e))) (q (q (w 0x153425a80248003 0x4e413875f0dda 0x1d140118c510461 0x1b9437482710206) (w 0xdfc2a684dd09c6 0x166c01387db0616 0x4c00bc8dd11a2 0x4006826b105e)) (q (w 0x1f3a009c00f002a 0x2cc4598047004e 0x1dda010c607002a 0x32c02687bd07de) (w 0xbc3ea87c505b2 0x32c00f88ca8047 0x11c42f401f81ae 0x1e3a012c06310ba)))) (q (q (q (w 0x28a015c7f307de 0x58c6288289039e 0xac2cd80470206 0xc400f8113009a) (w 0x1d14578802501b6 0x1b9437386e90d2a 0x59c011830b0a9a 0x317c3318035004e)) (q (w 0x18c009802f0042 0x4007800d04d6 0x1b942e88ba48027 0x1f3c048854d0ed2) (w 0x22ec45985ef004e 0x6400a826b06da 0x5425a8016802b 0x4007800d04d6))) (q (q (w 0x3c00980950026 0x22b425a80788003 0x3400780010052 0x32400387788003) (w 0x3600083e500aa 0x41f2809f0182 0xcfc03888c6801f 0x20449988c88027)) (q (w 0x4c01785830966 0x3e00083e5001e 0x2009c08100a1 0x259200ac0130966) (w 0x16bc2d8880306fa 0x6c39981cf11ee 0x79c30188ef0e82 0x166c2fa8b770aa6))))) (q (q (q (q (w 0x1ec43da87a30f66 0xe22e800304d6 0x1ebc001800b0065 0x34017858300ea) (w 0xe007800107ca 0x9c3e8400b802a 0x1f445f88c1008e 0x160c04c802f00c6)) (q (w 0x3c001800b005e 0x322001c00107ca 0x12c4064400b810e 0x22ea005c0010016) (w 0x2c25984bd014e 0xa2005c0030002 0x2c001800107ca 0x1c01c80448003))) (q (q (w 0x1e92001c0010192 0xc4c034400b8112 0x172422d801d039e 0x44554877518a2) (w 0x1943a681b31992 0x2243d2803f0cce 0x30c0398027017e 0x14d4119809f0b36)) (q (w 0x1d143af86dd0eaa 0x17f400186090eb6 0x3242f88007008a 0x11425880010156) (w 0xe00080c9000e 0x2bc04480610f49 0x4a001c0030002 0x1aa006c0030012)))) (q (q (q (w 0x14d40018001096a 0x31c3c5400f801a 0x21401f80d50366 0x14d4001800700f2) (w 0x12f40068001009e 0x17fc413875f0d36 0x12d400780030076 0x18402740078006)) (q (w 0xc25a80070002 0xb2c04d8674800f 0x51459e81cf044e 0x1a5c47a86b5070e) (w 0x31c432882f0d22 0x35c016809304da 0x6cc48e80b70f2a 0x234446e8535007e))) (q (q (w 0x22ec01387db1132 0x34000887b014e 0x22ec55980070006 0xc0068007014e) (w 0x4052800a8007 0x55401440078006 0x4437808110e2 0xda005c0070006)) (q (w 0x1c00180010102 0xc005805714a2 0x22400487a4800f 0x1e0a004c0070002) (w 0x21d400383eb0096 0x2e0008003005e 0x151c24880b50e6d 0x9741dd81591612)))))))) (q (q (w 0x21d43008873149a 0x36c0a98295005e 0x2c02980b7000e 0x1e94331803502ce) (w 0xa402e809510a2 0x240008003000a 0xf444889908003 0x2dc00083b3091e)) (w 0x2433181530052 0x180a50006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h42 h44 h52 h56 h63 h64 h74 h106 h108 h114 h122 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z992 20),(R u101 Z1890 101),(R u57 Z3013 57)⟩,⟨⟨Z335,Z4080,Z335,Z335⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),Z3333⟩,⟨Z557,Z1510,(R u106 Z2374 106),Z3660⟩,⟨Z792,Z1635,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3902⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4002 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u121 Z3138 121)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4104,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1313 u10 10),(R (R Z2217 u108 108) u123 123),Z3456⟩,⟨Z619,Z1537,(R u127 Z2416 127),Z3763⟩,⟨Z814,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R Z3209 u122 122)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4134,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,Z1375,Z2276,Z3524⟩,⟨Z701,Z1559,Z2475,Z3827⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,(R u56 Z2869 56),Z3942⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,(R u20 Z1193 20),(R u56 Z2031 56),(R u127 Z3294 127)⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R Z1441 u84 84),Z2345,Z3610⟩,⟨Z773,(R u127 Z1595 127),(R Z2615 u52 52),Z3866⟩,⟨(R u20 Z941 20),Z1815,(R u57 Z2929 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1896 101),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,(R u57 Z1254 57),(R u121 Z2109 121),Z3351⟩,⟨Z561,Z1515,Z2386,Z3670⟩,⟨Z796,Z1644,(R u37 (R u21 Z2710 21) 37),Z3906⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4006,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z3167⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u74 Z1328 74),(R Z2222 u123 123),Z3467⟩,⟨Z647,Z1541,(R u127 Z2424 127),Z3778⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),Z2799,Z3927⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4044,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u127 Z3241 127)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4139,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R Z1392 u123 123),(R u101 Z2310 101),Z3563⟩,⟨(R u74 Z709 74),(R Z1579 u63 63),(R Z2483 u108 108),Z3831⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3947⟩⟩,⟨⟨⟨Z261,Z4065,Z261,Z261⟩,(R u20 Z1199 20),Z2046,Z3302⟩,⟨Z542,(R u21 Z1456 21),Z2359,Z3617⟩,⟨Z778,(R u127 Z1599 127),Z2621,Z3875⟩,⟨(R u20 Z946 20),(R u44 Z1836 44),(R u121 Z2942 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z1905,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,(R u121 Z1274 121),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3432⟩,⟨(R u44 Z583 44),Z1519,Z2395,Z3722⟩,⟨Z806,Z1654,(R u101 (R u85 Z2736 85) 101),Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R Z3181 u64 64)⟩,⟨⟨(R u74 Z491 74),Z4124,(R u74 Z491 74),(R u74 Z491 74)⟩,(R Z1363 u28 28),(R u44 Z2231 44),Z3509⟩,⟨(R Z666 u69 69),Z1546,(R u127 Z2428 127),Z3786⟩,⟨Z822,(R Z1734 u42 42),(R u56 Z2813 56),(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4050,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1166 85),Z2009,(R u127 Z3257 127)⟩,⟨⟨Z515,(R Z4145 u114 114),Z515,Z515⟩,Z1424,(R u101 Z2317 101),Z3569⟩,⟨Z740,Z1584,(R Z2487 u108 108),Z3854⟩,⟨(R u20 Z897 20),Z1800,(R u57 Z2919 57),Z3952⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,Z1216,Z2055,Z3317⟩,⟨Z546,(R u85 Z1487 85),(R u106 Z2366 106),Z3632⟩,⟨Z783,(R Z1627 u28 28),Z2636,Z3879⟩,⟨Z979,Z1856,(R u57 Z2948 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u37 Z1912 37),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,(R (R Z1309 u10 10) u28 28),Z2196,Z3437⟩,⟨(R u74 Z603 74),Z1529,Z2412,Z3756⟩,⟨Z810,Z1658,Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,(R u37 Z1970 37),Z3187⟩,⟨⟨(R u74 Z497 74),Z4128,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1368,(R u44 Z2241 44),Z3517⟩,⟨(R Z694 u10 10),Z1553,(R Z2459 u64 64),Z3792⟩,⟨Z830,(R Z1761 u114 114),Z2851,Z3937⟩⟩,⟨⟨⟨Z176,Z4055,Z176,Z176⟩,(R u85 Z1171 85),(R u56 Z2025 56),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,Z1432,Z2329,Z3577⟩,⟨Z756,(R u127 Z1588 127),(R Z2563 u52 52),Z3861⟩,⟨(R Z930 u84 84),Z1810,(R u57 Z2925 57),Z3956⟩⟩,⟨⟨⟨Z331,Z4074,Z331,Z331⟩,(R (R Z1233 u84 84) u120 120),Z2064,Z3325⟩,⟨Z551,Z1500,Z2370,Z3649⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123),Z3897⟩,⟨(R Z983 u84 84),(R Z1869 u108 108),(R u57 Z2955 57),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3985,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u20 Z1001 20),(R u101 Z1891 101),(R u57 Z3014 57)⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),Z3337⟩,⟨Z558,Z1511,Z2379,Z3661⟩,⟨Z793,Z1637,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3903⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4105,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R Z1314 u10 10) u28 28),(R (R Z2219 u108 108) u123 123),Z3458⟩,⟨Z621,Z1538,Z2417,Z3764⟩,⟨Z815,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56),Z3924⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R Z3210 u122 122)⟩,⟨⟨(R u74 Z502 74),Z4135,(R u74 Z502 74),(R u74 Z502 74)⟩,(R Z1389 u123 123),Z2299,Z3525⟩,⟨(R u74 Z702 74),Z1561,Z2476,Z3828⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4060,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u56 (R u20 Z1195 20) 56),Z2033,(R u127 Z3296 127)⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,(R Z1442 u84 84),Z2349,Z3614⟩,⟨Z774,Z1596,(R Z2616 u52 52),Z3868⟩,⟨(R u20 Z943 20),Z1817,(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1898 101),Z3096⟩,⟨⟨Z378,(R Z4087 u114 114),Z378,Z378⟩,(R u121 Z1265 121),(R u106 (R u74 Z2150 74) 106),Z3352⟩,⟨Z563,Z1516,Z2387,Z3694⟩,⟨Z797,Z1647,(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4007,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z3168⟩,⟨⟨(R u74 Z486 74),Z4109,(R u74 Z486 74),(R u74 Z486 74)⟩,(R Z1336 u122 122),(R u44 Z2228 44),Z3500⟩,⟨Z648,Z1542,(R u127 Z2425 127),Z3780⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),(R (R Z2802 u114 114) u120 120),Z3928⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4045,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u127 Z3245 127)⟩,⟨⟨(R u74 Z506 74),(R Z4141 u114 114),(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1393 u123 123),(R u101 Z2311 101),Z3564⟩,⟨(R u74 Z710 74),Z1580,(R Z2484 u108 108),Z3832⟩,⟨Z883,Z1797,(R u57 Z2914 57),Z3948⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,(R u56 (R u20 Z1200 20) 56),Z2048,Z3303⟩,⟨Z543,(R u85 Z1475 85),(R u106 Z2361 106),Z3618⟩,⟨Z780,Z1600,Z2623,Z3876⟩,⟨Z954,(R Z1841 u52 52),(R u121 Z2944 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R u121 Z1277 121),Z2170,Z3433⟩,⟨(R (R Z586 u10 10) u28 28),Z1520,Z2400,Z3724⟩,⟨Z807,Z1655,(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R Z3182 u64 64)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4125 u114 114),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R Z1364 u28 28),(R u44 Z2232 44),Z3510⟩,⟨(R Z669 u69 69),Z1547,Z2430,Z3787⟩,⟨Z823,(R u106 Z1749 106),(R Z2832 u63 63),Z3933⟩⟩,⟨⟨⟨Z163,Z4051,Z163,Z163⟩,(R u85 Z1167 85),Z2011,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z517,(R Z4146 u114 114),Z517,Z517⟩,Z1426,(R u101 Z2320 101),Z3570⟩,⟨Z747,Z1585,(R u57 Z2490 57),Z3858⟩,⟨(R u20 Z898 20),Z1801,(R u57 Z2920 57),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z288,(R Z4071 u114 114),Z288,Z288⟩,Z1222,(R Z2058 u120 120),Z3318⟩,⟨Z547,(R u85 Z1488 85),(R u106 Z2367 106),Z3639⟩,⟨Z784,(R (R Z1628 u28 28) u64 64),Z2639,Z3881⟩,⟨Z980,(R Z1865 u108 108),(R u57 Z2950 57),(R Z3973 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨(R Z429 u10 10),Z4098,(R Z429 u10 10),(R Z429 u10 10)⟩,(R Z1310 u28 28),Z2209,Z3439⟩,⟨(R u74 Z605 74),Z1530,Z2413,Z3759⟩,⟨Z811,Z1659,(R u56 Z2764 56),Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u37 Z1972 37),(R Z3205 u122 122)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4130,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,Z1369,(R u44 Z2242 44),Z3519⟩,⟨Z695,Z1554,Z2463,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u127 Z2852 127),Z3938⟩⟩,⟨⟨⟨Z178,Z4056,Z178,Z178⟩,Z1182,(R u56 Z2027 56),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,Z1433,Z2332,Z3578⟩,⟨Z758,(R u127 Z1589 127),(R Z2565 u52 52),Z3862⟩,⟨(R (R Z932 u84 84) u114 114),Z1811,(R u57 Z2926 57),Z3958⟩⟩,⟨⟨⟨Z332,Z4076,Z332,Z332⟩,(R (R Z1234 u84 84) u120 120),(R u57 Z2076 57),Z3327⟩,⟨Z554,Z1501,Z2371,Z3651⟩,⟨Z789,(R (R Z1632 u28 28) u64 64),(R Z2645 u123 123),Z3898⟩,⟨(R Z984 u84 84),(R Z1870 u108 108),(R u57 Z3001 57),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1894 101),(R u57 Z3015 57)⟩,⟨⟨Z344,Z4084,Z344,Z344⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3339⟩,⟨Z559,Z1512,Z2382,Z3663⟩,⟨Z794,Z1638,(R (R Z2697 u84 84) u114 114),Z3904⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4004,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1076,(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4106 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u74 Z1317 74),(R (R Z2220 u108 108) u123 123),Z3460⟩,⟨Z622,Z1539,(R u127 Z2418 127),Z3775⟩,⟨Z816,(R u101 (R u65 Z1692 65) 101),Z2770,Z3925⟩⟩,⟨⟨⟨Z141,(R Z4042 u114 114),Z141,Z141⟩,(R u21 Z1141 21),(R u101 Z1988 101),(R u127 Z3239 127)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4136,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R Z1390 u123 123),(R u101 Z2304 101),Z3528⟩,⟨(R u74 Z703 74),Z1565,Z2477,Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),Z1787,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4062,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1196,Z2042,(R u127 Z3297 127)⟩,⟨⟨Z539,Z4165,Z539,Z539⟩,(R Z1444 u84 84),(R u106 Z2356 106),Z3615⟩,⟨Z775,(R u127 Z1597 127),(R Z2618 u52 52),Z3873⟩,⟨(R u20 Z944 20),Z1818,(R u121 Z2940 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1901 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z379,(R Z4088 u114 114),Z379,Z379⟩,(R u121 Z1268 121),(R u106 (R u74 Z2152 74) 106),Z3395⟩,⟨Z565,Z1517,Z2389,Z3716⟩,⟨Z804,Z1650,(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u85 Z1105 85),Z1957,(R Z3179 u64 64)⟩,⟨⟨(R u74 Z488 74),Z4111,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1341,(R u44 Z2229 44),Z3501⟩,⟨Z651,Z1544,Z2426,Z3783⟩,⟨Z820,Z1712,Z2806,Z3930⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4047,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R u127 Z3247 127)⟩,⟨⟨Z512,(R Z4142 u114 114),Z512,Z512⟩,Z1421,(R u101 Z2313 101),Z3566⟩,⟨Z721,Z1582,Z2485,Z3833⟩,⟨(R u20 Z894 20),Z1798,(R u57 Z2915 57),Z3949⟩⟩,⟨⟨⟨Z285,Z4067,Z285,Z285⟩,(R u56 (R u20 Z1201 20) 56),Z2050,Z3306⟩,⟨Z544,(R u85 Z1481 85),(R u106 Z2362 106),Z3619⟩,⟨Z781,Z1606,Z2626,Z3877⟩,⟨Z956,Z1850,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,Z1282,(R u44 Z2177 44),Z3434⟩,⟨(R u74 Z594 74),Z1521,Z2409,Z3725⟩,⟨Z808,Z1656,(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z3183⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4126,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R Z1365 u28 28),(R u44 Z2233 44),Z3512⟩,⟨(R Z670 u69 69),Z1550,Z2435,Z3789⟩,⟨Z824,Z1751,(R u127 Z2849 127),Z3934⟩⟩,⟨⟨⟨Z172,Z4052,Z172,Z172⟩,(R u85 Z1168 85),(R u56 Z2019 56),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,Z1427,(R u101 Z2322 101),Z3572⟩,⟨Z749,(R u127 Z1586 127),(R Z2537 u114 114),Z3859⟩,⟨(R u20 Z899 20),Z1808,(R u57 Z2922 57),Z3954⟩⟩,⟨⟨⟨Z305,Z4072,Z305,Z305⟩,(R (R Z1230 u84 84) u120 120),(R Z2060 u120 120),Z3321⟩,⟨Z548,(R u85 Z1490 85),(R u106 Z2368 106),Z3641⟩,⟨Z785,(R (R Z1629 u28 28) u64 64),(R Z2641 u123 123),Z3895⟩,⟨Z981,(R Z1866 u108 108),(R u57 Z2951 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4099,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R Z1311 u10 10) u28 28),Z2211,Z3452⟩,⟨(R Z616 u108 108),Z1533,(R u127 Z2414 127),Z3761⟩,⟨Z812,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R Z3206 u122 122)⟩,⟨⟨(R u74 Z499 74),Z4131,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1370,(R u44 Z2243 44),Z3521⟩,⟨(R Z697 u10 10),Z1556,Z2465,Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,(R Z2855 u120 120),Z3940⟩⟩,⟨⟨⟨Z180,(R Z4057 u114 114),Z180,Z180⟩,(R u56 (R u20 Z1189 20) 56),(R u56 Z2028 56),(R u127 Z3291 127)⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,Z1436,Z2339,Z3579⟩,⟨Z771,Z1591,(R Z2567 u52 52),Z3863⟩,⟨(R (R Z933 u84 84) u114 114),Z1813,(R u57 Z2927 57),Z3959⟩⟩,⟨⟨⟨Z333,Z4077,Z333,Z333⟩,Z1235,(R u57 Z2080 57),Z3328⟩,⟨Z555,Z1504,(R u106 Z2372 106),Z3652⟩,⟨Z790,Z1633,(R Z2646 u123 123),Z3899⟩,⟨(R Z985 u84 84),(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u20 Z1012 20) u52 52),(R u101 Z1895 101),Z3052⟩,⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3341⟩,⟨Z560,Z1513,Z2383,Z3668⟩,⟨Z795,Z1641,(R (R Z2698 u84 84) u120 120),Z3905⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4005,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1102,(R u101 Z1938 101),Z3158⟩,⟨⟨(R u65 Z449 65),Z4107,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u74 Z1326 74),(R (R Z2221 u108 108) u123 123),Z3465⟩,⟨Z645,Z1540,(R u127 Z2420 127),Z3776⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2771,Z3926⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4043,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u127 Z3240 127)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4138,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R Z1391 u123 123),(R u101 Z2307 101),Z3534⟩,⟨(R u74 Z708 74),Z1570,(R Z2482 u108 108),Z3830⟩,⟨(R u85 (R u65 Z873 65) 85),Z1788,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3946⟩⟩,⟨⟨⟨Z247,Z4063,Z247,Z247⟩,(R u56 Z1197 56),Z2044,(R u127 Z3300 127)⟩,⟨Z541,(R Z1446 u84 84),Z2358,Z3616⟩,⟨Z777,(R u127 Z1598 127),(R Z2619 u52 52),Z3874⟩,⟨(R u20 Z945 20),(R u44 Z1820 44),(R u121 Z2941 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,(R u121 Z1271 121),(R u106 (R u74 Z2161 74) 106),Z3401⟩,⟨(R u44 Z574 44),Z1518,Z2391,Z3721⟩,⟨Z805,Z1653,(R u37 (R u21 Z2720 21) 37),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),Z1958,(R Z3180 u64 64)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4112,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R Z1362 u28 28),(R u44 Z2230 44),Z3508⟩,⟨(R Z665 u69 69),Z1545,(R u127 Z2427 127),Z3784⟩,⟨Z821,Z1724,(R u56 Z2812 56),Z3931⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4048,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u127 Z3251 127)⟩,⟨⟨Z513,(R Z4143 u114 114),Z513,Z513⟩,Z1423,(R u101 Z2316 101),Z3568⟩,⟨Z724,(R u127 Z1583 127),(R Z2486 u108 108),Z3835⟩,⟨(R u20 Z896 20),Z1799,(R u57 Z2918 57),Z3951⟩⟩,⟨⟨⟨Z286,Z4069,Z286,Z286⟩,(R u56 Z1202 56),Z2052,Z3309⟩,⟨Z545,(R u85 Z1482 85),Z2365,Z3620⟩,⟨Z782,Z1609,Z2630,Z3878⟩,⟨Z962,Z1854,(R u57 Z2947 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z3105⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,Z1288,Z2185,Z3436⟩,⟨Z597,Z1527,(R u127 Z2411 127),Z3739⟩,⟨Z809,Z1657,(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R Z3184 u64 64)⟩,⟨⟨(R u74 Z496 74),Z4127,(R u74 Z496 74),(R u74 Z496 74)⟩,(R Z1366 u28 28),(R u44 Z2240 44),Z3515⟩,⟨Z671,Z1551,(R u44 Z2446 44),Z3791⟩,⟨Z826,(R u106 Z1753 106),(R u127 Z2850 127),Z3935⟩⟩,⟨⟨⟨Z174,Z4053,Z174,Z174⟩,(R u85 Z1170 85),(R u56 Z2023 56),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z519,Z4149,Z519,Z519⟩,Z1430,Z2325,Z3574⟩,⟨Z753,Z1587,(R Z2562 u52 52),Z3860⟩,⟨Z901,Z1809,(R u57 Z2923 57),Z3955⟩⟩,⟨⟨⟨Z308,Z4073,Z308,Z308⟩,(R (R Z1231 u84 84) u120 120),(R Z2061 u120 120),Z3322⟩,⟨Z550,(R u85 Z1493 85),Z2369,Z3642⟩,⟨Z786,(R Z1630 u64 64),(R Z2642 u123 123),Z3896⟩,⟨Z982,(R Z1868 u108 108),(R u57 Z2953 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4001 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4100,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R Z1312 u10 10) u28 28),Z2214,Z3454⟩,⟨Z618,Z1536,Z2415,Z3762⟩,⟨Z813,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R Z3207 u122 122)⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z4133 u114 114),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1373,(R u44 (R Z2245 u42 42) 44),Z3522⟩,⟨Z700,Z1558,Z2470,Z3826⟩,⟨(R u21 (R u1 Z847 1) 21),Z1775,(R u56 Z2863 56),Z3941⟩⟩,⟨⟨⟨Z182,Z4058,Z182,Z182⟩,(R u56 Z1191 56),(R u56 Z2030 56),(R u127 Z3293 127)⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,Z1439,Z2343,Z3598⟩,⟨Z772,(R u127 Z1592 127),Z2594,Z3864⟩,⟨Z936,Z1814,(R u57 Z2928 57),Z3961⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),Z3331⟩,⟨Z556,Z1507,(R u106 Z2373 106),Z3653⟩,⟨Z791,Z1634,Z2681,Z3901⟩,⟨(R u20 Z990 20),(R u101 Z1889 101),(R u57 Z3003 57),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
