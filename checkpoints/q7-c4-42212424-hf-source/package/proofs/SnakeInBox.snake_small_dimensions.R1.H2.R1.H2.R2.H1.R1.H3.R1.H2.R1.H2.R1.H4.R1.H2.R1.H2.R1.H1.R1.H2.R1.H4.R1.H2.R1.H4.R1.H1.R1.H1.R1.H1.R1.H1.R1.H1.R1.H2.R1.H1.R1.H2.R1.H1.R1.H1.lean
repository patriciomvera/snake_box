import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 7449468967) (lf 15101321423) (lf 86871082516496)) (node (lf 927837191354310790) (lf 1116994424628740248) (lf 958515) (lf 927837191354310790)) (node (lf 18143619768341) (lf 1153025970560958624) (lf 17248805055) (lf 18143619768341)) (node (lf 10805813401) (lf 6510223439) (lf 3473719) (lf 10805813401))) (node (node (lf 13221666949) (lf 3288719377) (lf 12986944728738600452128) (lf 1638472)) (node (lf 29139004497941) (lf 68723570810909) (lf 991349) (lf 29139004497941)) (node (lf 87421711769747) (lf 127007486189767) (lf 17249018081) (lf 87421711769747)) (node (lf 1368103) (lf 6107619411) (lf 3195211) (lf 1368103))) (node (node (lf 1122313) (lf 12282388627) (lf 1612349146651181094) (lf 1122313)) (node (lf 47830433718291) (lf 139100905971885) (lf 25233924212) (lf 47830433718291)) (node (lf 52231030448159) (lf 745551) (lf 3227925) (lf 52231030448159)) (node (lf 162730942447652) (lf 14967087323) (lf 3514795) (lf 162730942447652))) (node (node (lf 110511187370117) (lf 1396149973036613654) (lf 139104127393965) (lf 110511187370117)) (node (lf 118207768879251) (lf 12819325111) (lf 2056411) (lf 118207768879251)) (node (lf 53328528793617) (lf 15906480269) (lf 3424553) (lf 53328528793617)) (node (lf 11879686309) (lf 139103053652125) (lf 3252619) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 14967070879) (lf 136349106503696)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 811091) (lf 7674638256168252850316)) (node (lf 1261025489527685128) (lf 4899512325) (lf 1153058959534047422) (lf 1261025489527685128)) (node (lf 15100813465) (lf 6510223433) (lf 3277117) (lf 15100813465))) (node (node (lf 4764803079) (lf 11879686289) (lf 1153045214564941984) (lf 1884262)) (node (lf 10182836931262867980292) (lf 12685107381) (lf 958517) (lf 10182836931262867980292)) (node (lf 981886983952629915) (lf 127008023109831) (lf 3227907) (lf 981886983952629915)) (node (lf 6912663591) (lf 1761367) (lf 3342667) (lf 6912663591))) (node (node (lf 1677795333) (lf 11363716799950764785684) (lf 128108608413863) (lf 1677795333)) (node (lf 30238247673863) (lf 34638576148511) (lf 3080313) (lf 30238247673863)) (node (lf 87421577519247) (lf 1794255) (lf 3375385) (lf 87421577519247)) (node (lf 385069) (lf 68725987057755) (lf 3424613) (lf 385069))) (node (node (lf 95117487743109) (lf 9076653869361651925158) (lf 16040911055) (lf 95117487743109)) (node (lf 100615582834823) (lf 12819292319) (lf 68726792364093) (lf 100615582834823)) (node (lf 53328528744465) (lf 7449862223) (lf 3244331) (lf 53328528744465)) (node (lf 11611185293) (lf 53332690034719) (lf 3449251) (lf 11611185293)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 8265145767599913156766) (lf 1277980)) (node (lf 1543675923) (lf 12819325083) (lf 2023635) (lf 1543675923)) (node (lf 88520954912905) (lf 1630279) (lf 17249050849) (lf 88520954912905)) (node (lf 368677) (lf 123709085573321) (lf 3178821) (lf 368677))) (node (node (lf 10134560903) (lf 3959857203) (lf 1859683) (lf 138555109113976)) (node (lf 86321931657349) (lf 139100906021021) (lf 16712130743) (lf 86321931657349)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 3326211) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 1540282755446259734) (lf 3244381) (lf 127005875364007))) (node (node (lf 4899086345) (lf 846777897163571348) (lf 9076870067985174806694) (lf 4899086345)) (node (lf 47832446984211) (lf 12819325087) (lf 140754200477880) (lf 47832446984211)) (node (lf 8191210140627843104918) (lf 7315529805) (lf 3522841) (lf 8191210140627843104918)) (node (lf 1532077) (lf 68725987057693) (lf 3457383) (lf 1532077))) (node (node (lf 918828891648401540) (lf 9076653868811560468630) (lf 202317522370640) (lf 918828891648401540)) (node (lf 118208171532435) (lf 17248542897) (lf 14020088513050138345532) (lf 118208171532435)) (node (lf 10805829789) (lf 14027448463) (lf 3457327) (lf 10805829789)) (node (lf 15906218125) (lf 52232909938719) (lf 3187075) (lf 15906218125)))) (node (node (node (lf 10000343173) (lf 16040452239) (lf 53332555735073) (lf 136350046027806)) (node (lf 15944596496403) (lf 68723570860085) (lf 2056371) (lf 15944596496403)) (node (lf 828746454143238280) (lf 56630687948871) (lf 2105569) (lf 828746454143238280)) (node (lf 3557138469) (lf 114912724066449) (lf 3342663) (lf 3557138469))) (node (node (lf 11208351879) (lf 12282405043) (lf 1603345246266867748) (lf 11208351879)) (node (lf 702645114753925252) (lf 12684992669) (lf 16577781975) (lf 702645114753925252)) (node (lf 8117414157133615939724) (lf 1477224663142154248) (lf 3547567) (lf 8117414157133615939724)) (node (lf 3288653861) (lf 1108003719927611542) (lf 3408225) (lf 3288653861))) (node (node (lf 110510650499207) (lf 34638307680279) (lf 1941613) (lf 110510650499207)) (node (lf 84022336846697872777953286) (lf 1564855) (lf 8389615675) (lf 84022336846697872777953286)) (node (lf 18144022470681) (lf 14027432077) (lf 3227943) (lf 18144022470681)) (node (lf 4094042157) (lf 139103053766813) (lf 3342703) (lf 4094042157))) (node (node (lf 113810124972175) (lf 12416622745) (lf 202317387923504) (lf 113810124972175)) (node (lf 118209782210711) (lf 855787295642878112) (lf 1153060609606910140) (lf 118209782210711)) (node (lf 10805829777) (lf 16040714383) (lf 3473717) (lf 10805829777)) (node (lf 4228259887) (lf 123710025195679) (lf 3441021) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 4228243471) (lf 123710025097375) (lf 98965710602256)) (node (lf 6493974569610265067656) (lf 1531963) (lf 1007715) (lf 6493974569610265067656)) (node (lf 10330320810210796666888) (lf 1153024871049330848) (lf 1153058960071049438) (lf 10330320810210796666888)) (node (lf 10805813393) (lf 53331750395977) (lf 3506487) (lf 10805813393))) (node (node (lf 1105927) (lf 401453) (lf 1585320401457250336) (lf 123158724870216)) (node (lf 29138736029701) (lf 68723570745373) (lf 8121131061) (lf 29138736029701)) (node (lf 102815008792731) (lf 127008023060679) (lf 3162371) (lf 102815008792731)) (node (lf 3691372583) (lf 5839151123) (lf 3244363) (lf 3691372583))) (node (node (lf 1140924423) (lf 1482805) (lf 1612345298024710182) (lf 1140924423)) (node (lf 17044108140551) (lf 139100905906333) (lf 25233924212) (lf 17044108140551)) (node (lf 52231030431767) (lf 181425459019852) (lf 3277077) (lf 52231030431767)) (node (lf 162730271342600) (lf 14832853147) (lf 3539297) (lf 162730271342600))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 15906472108) (lf 110511187435657)) (node (lf 87421443301511) (lf 12819325087) (lf 2056379) (lf 87421443301511)) (node (lf 18143888220177) (lf 5436465223) (lf 3457321) (lf 18143888220177)) (node (lf 12685025453) (lf 1008927827197264028) (lf 3375481) (lf 12685025453)))) (node (node (node (lf 872488965) (lf 12819243183) (lf 14967038159) (lf 1245208)) (node (lf 7674638256168252850312) (lf 8254873627) (lf 811059) (lf 7674638256168252850312)) (node (lf 1261025489527668744) (lf 1459208065542299652) (lf 1153056760510791870) (lf 1261025489527668744)) (node (lf 15100813457) (lf 53331750363153) (lf 3326269) (lf 15100813457))) (node (node (lf 2617434119) (lf 97318457409680) (lf 9445746397716005126304) (lf 2031736)) (node (lf 86321931657363) (lf 12685107357) (lf 2040055) (lf 86321931657363)) (node (lf 981886983818403986) (lf 127008023044231) (lf 3252619) (lf 981886983818403986)) (node (lf 6912532487) (lf 1540282755446358086) (lf 3359063) (lf 6912532487))) (node (node (lf 40133852209157) (lf 11363716796102272647188) (lf 131407143297191) (lf 40133852209157)) (node (lf 47830433718279) (lf 34638307647519) (lf 25233924212) (lf 47830433718279)) (node (lf 122606218076311) (lf 14631420108) (lf 3408153) (lf 122606218076311)) (node (lf 483375) (lf 53332555816989) (lf 3457381) (lf 483375))) (node (node (lf 112709673787525) (lf 9076653869361651925142) (lf 16040911023) (lf 112709673787525)) (node (lf 118207768879239) (lf 12819226783) (lf 14020088513050675347548) (lf 118207768879239)) (node (lf 10625756950164884652048) (lf 14027448519) (lf 3260715) (lf 10625756950164884652048)) (node (lf 15906218149) (lf 53332690001999) (lf 3473785) (lf 15906218149)))) (node (node (node (lf 4630683653) (lf 11745419407) (lf 1843297) (lf 136349911810076)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 2023603) (lf 10134659219)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 2105597) (lf 6789122479188201341064)) (node (lf 3557072901) (lf 114912858284177) (lf 3227973) (lf 3557072901))) (node (node (lf 11208302727) (lf 3557187603) (lf 843875) (lf 11208302727)) (node (lf 99516339658901) (lf 12685058221) (lf 2023655) (lf 99516339658901)) (node (lf 85837127663781805736230924) (lf 44535120453701) (lf 3350935) (lf 85837127663781805736230924)) (node (lf 127005875298439) (lf 1108007568553951430) (lf 3277149) (lf 127005875298439))) (node (node (lf 4899151881) (lf 828761849185206420) (lf 136904835915977) (lf 4899151881)) (node (lf 30238650327047) (lf 1564859) (lf 136905708339384) (lf 30238650327047)) (node (lf 8191210140627843104910) (lf 6241755205) (lf 3277083) (lf 8191210140627843104910)) (node (lf 1532079) (lf 12839492372788972978204) (lf 3539303) (lf 1532079))) (node (node (lf 918828892453707908) (lf 12416639157) (lf 202317522370608) (lf 918828892453707908)) (node (lf 118209782145171) (lf 17248526521) (lf 114852565098911132447113276) (lf 118209782145171)) (node (lf 88521357598865) (lf 16040714439) (lf 3375413) (lf 88521357598865)) (node (lf 8707709976289488437388) (lf 52232641437727) (lf 3219847) (lf 8707709976289488437388)))) (node (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 1585320401457348688) (lf 100067638165556)) (node (lf 29138736029715) (lf 68723570860061) (lf 1859795) (lf 29138736029715)) (node (lf 828750302635278472) (lf 56630687883271) (lf 141304224751841) (lf 828750302635278472)) (node (lf 3557072901) (lf 123709085556881) (lf 3457353) (lf 3557072901))) (node (node (lf 11208417415) (lf 12550840499) (lf 1603345245595533348) (lf 11208417415)) (node (lf 1237015) (lf 16980091053) (lf 16577781943) (lf 1237015)) (node (lf 8117414157133615890572) (lf 1477224663142137864) (lf 3383707) (lf 8117414157133615890572)) (node (lf 2617548809) (lf 1108007568553853078) (lf 3440993) (lf 2617548809))) (node (node (lf 110511187370119) (lf 1396149973036711974) (lf 1024109) (lf 110511187370119)) (node (lf 84023517438318590189256710) (lf 12819226783) (lf 2072827) (lf 84023517438318590189256710)) (node (lf 53328528793629) (lf 14832738501) (lf 3326247) (lf 53328528793629)) (node (lf 4094009381) (lf 139103322218701) (lf 3441009) (lf 4094009381))) (node (node (lf 113810124955783) (lf 16711622837) (lf 1007733) (lf 113810124955783)) (node (lf 118209782145159) (lf 1153025970829459632) (lf 1153060609606779068) (lf 118209782145159)) (node (lf 123705863954577) (lf 8781650092566125265038) (lf 3506485) (lf 123705863954577)) (node (lf 7449485359) (lf 123710025162959) (lf 3539325) (lf 7449485359))))) (node (node (node (node (lf 1204359) (lf 7449600047) (lf 15101321375) (lf 100065222246416)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 1007699) (lf 7674566190327676371080)) (node (lf 1261025489527685140) (lf 1613893) (lf 1153058960071049406) (lf 1261025489527685140)) (node (lf 15100813469) (lf 5436448841) (lf 3522871) (lf 15100813469))) (node (node (lf 1543577607) (lf 401425) (lf 1585320401323032608) (lf 1753174)) (node (lf 29139004465157) (lf 11658617006051033448476) (lf 1024117) (lf 29139004465157)) (node (lf 120407194837147) (lf 118210990497927) (lf 3187075) (lf 120407194837147)) (node (lf 6912598055) (lf 14698602707) (lf 3260747) (lf 6912598055))) (node (node (lf 1677795335) (lf 11363464594523139899412) (lf 1612349146650951718) (lf 1677795335)) (node (lf 30238650343447) (lf 9298010295745849426076) (lf 25233924212) (lf 30238650343447)) (node (lf 88521357582479) (lf 1695949) (lf 3211543) (lf 88521357582479)) (node (lf 162730942447624) (lf 14967070875) (lf 3375461) (lf 162730942447624))) (node (node (lf 900799099506311300) (lf 105015642742935) (lf 1957999) (lf 900799099506311300)) (node (lf 100615985504407) (lf 105015642808479) (lf 16846119099) (lf 100615985504407)) (node (lf 53328528777241) (lf 6375989319) (lf 3522857) (lf 53328528777241)) (node (lf 15906250925) (lf 1826911) (lf 3408249) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 11879702671) (lf 14967038111) (lf 86871887822876)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 679987) (lf 7674638256168252833928)) (node (lf 101715094462613) (lf 112713432342661) (lf 1126035162746568894) (lf 101715094462613)) (node (lf 1351717) (lf 5436416017) (lf 3277119) (lf 1351717))) (node (node (lf 4764917767) (lf 1466419) (lf 1153045214564843680) (lf 2064508)) (node (lf 99516071190675) (lf 16980091067) (lf 16712130791) (lf 99516071190675)) (node (lf 981886983952621714) (lf 1035941177416278150) (lf 3260675) (lf 981886983952621714)) (node (lf 56628540137479) (lf 1540282755446358038) (lf 3473751) (lf 56628540137479))) (node (node (lf 4899020805) (lf 11363716799950764670996) (lf 9076870068535266394310) (lf 4899020805)) (node (lf 47832447000599) (lf 1432179320012783646) (lf 141303956185273) (lf 47832447000599)) (node (lf 7010483411371519295630) (lf 1679437) (lf 3473689) (lf 7010483411371519295630)) (node (lf 163831125229612) (lf 68725987057741) (lf 3539301) (lf 163831125229612))) (node (node (lf 95118293082253) (lf 9076626847213796245654) (lf 131407076245678) (lf 95118293082253)) (node (lf 118209782161559) (lf 12819341489) (lf 14020088513050675347516) (lf 118209782161559)) (node (lf 88521357631641) (lf 14966989007) (lf 3309867) (lf 88521357631641)) (node (lf 12684992653) (lf 53332690001951) (lf 3506553) (lf 12684992653)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 53332690051105) (lf 100066161770526)) (node (lf 7748434236364146507923) (lf 1548349) (lf 2056419) (lf 7748434236364146507923)) (node (lf 720660063086346376) (lf 56630687899719) (lf 17249018081) (lf 720660063086346376)) (node (lf 434213) (lf 123709085573265) (lf 3342661) (lf 434213))) (node (node (lf 13355786375) (lf 3959873587) (lf 7315431461) (lf 13355786375)) (node (lf 99516071190661) (lf 12685058205) (lf 2023639) (lf 99516071190661)) (node (lf 6936696433977169445004) (lf 44535120453641) (lf 3416479) (lf 6936696433977169445004)) (node (lf 100067236438150) (lf 999917328870719638) (lf 3318163) (lf 100067236438150))) (node (node (lf 79791760533807327459983364) (lf 846777897163456660) (lf 15638249672) (lf 79791760533807327459983364)) (node (lf 47832447049751) (lf 12819292335) (lf 2056315) (lf 47832447049751)) (node (lf 8191210140627843072142) (lf 14832771277) (lf 3490077) (lf 8191210140627843072142)) (node (lf 12483674284) (lf 139103322218715) (lf 3211631) (lf 12483674284))) (node (node (lf 87420906365063) (lf 12416639129) (lf 1657385143260282928) (lf 87420906365063)) (node (lf 100615985488007) (lf 17248526513) (lf 14020088509751603462204) (lf 100615985488007)) (node (lf 10805829785) (lf 13893165199) (lf 3391797) (lf 10805829785)) (node (lf 1433647) (lf 123710025195735) (lf 3391869) (lf 1433647)))) (node (node (node (lf 11074117765) (lf 1450033) (lf 12986944728738600452128) (lf 1474612)) (node (lf 29139004465171) (lf 33538661785629) (lf 1728691) (lf 29139004465171)) (node (lf 828750302635262088) (lf 12027736546106405347334) (lf 17249050873) (lf 828750302635262088)) (node (lf 99517413499013) (lf 1008921229322191048) (lf 3490121) (lf 99517413499013))) (node (node (lf 13356032135) (lf 12148170899) (lf 1603345246266621988) (lf 13356032135)) (node (lf 17044108140563) (lf 16980091037) (lf 16577650871) (lf 17044108140563)) (node (lf 34636831121431) (lf 936859236700815496) (lf 3178761) (lf 34636831121431)) (node (lf 3288653833) (lf 9076798001593970114710) (lf 3473761) (lf 3288653833))) (node (node (lf 84122371432581) (lf 1396149973036711958) (lf 8389501005) (lf 84122371432581)) (node (lf 87421443301523) (lf 1564847) (lf 16980599003) (lf 87421443301523)) (node (lf 18144022437905) (lf 15906611405) (lf 3375401) (lf 18144022437905)) (node (lf 7315234853) (lf 123709890863261) (lf 3457393) (lf 7315234853))) (node (node (lf 927828394321764486) (lf 136901614280857) (lf 958563) (lf 927828394321764486)) (node (lf 6715326495144419672198) (lf 1153025970829459616) (lf 1153060608667254972) (lf 6715326495144419672198)) (node (lf 15100813471) (lf 1712209) (lf 3522869) (lf 15100813471)) (node (lf 4228243495) (lf 15101321431) (lf 3383707) (lf 4228243495))))) (node (node (node (node (lf 9798992004) (lf 91277957943850287122137102) (lf 14967070935) (lf 1179664)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 1007667) (lf 7674638247921714299016)) (node (lf 1261021641035644936) (lf 5167980613) (lf 1153058960070918334) (lf 1261021641035644936)) (node (lf 10805780625) (lf 6510223437) (lf 3178813) (lf 10805780625))) (node (node (lf 2617319431) (lf 11879702673) (lf 1153045214564942032) (lf 1835104)) (node (lf 10182728842672787832836) (lf 11658900734477227884572) (lf 8389566517) (lf 10182728842672787832836)) (node (lf 120409073885339) (lf 127007083520135) (lf 3195139) (lf 120409073885339)) (node (lf 3691307015) (lf 14430134419) (lf 3293515) (lf 3691307015))) (node (node (lf 1140924421) (lf 11363716799950764785700) (lf 131407277777095) (lf 1140924421)) (node (lf 47830836387863) (lf 1564735) (lf 25233924212) (lf 47830836387863)) (node (lf 105014166282391) (lf 1794253) (lf 3277079) (lf 105014166282391)) (node (lf 162730942431240) (lf 1810525) (lf 3391845) (lf 162730942431240))) (node (node (lf 86321394720901) (lf 7010591510958326464662) (lf 1648378493358686254) (lf 86321394720901)) (node (lf 118208171548823) (lf 12819292335) (lf 2072701) (lf 118208171548823)) (node (lf 53328528777233) (lf 7449731143) (lf 3162411) (lf 53328528777233)) (node (lf 12684992677) (lf 53332690034775) (lf 3424633) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 16040468655) (lf 14966972575) (lf 100066027552796)) (node (lf 1204243) (lf 12685107355) (lf 2056439) (lf 1204243)) (node (lf 88520954929289) (lf 13691822212) (lf 17249050873) (lf 88520954929289)) (node (lf 3557138469) (lf 6510223377) (lf 3350935) (lf 3557138469))) (node (node (lf 4765048839) (lf 3691421747) (lf 1153045214430625952) (lf 136354475212896)) (node (lf 99516339626131) (lf 103916399665309) (lf 16712130775) (lf 99516339626131)) (node (lf 1286173) (lf 1035945575865442438) (lf 3293443) (lf 1286173)) (node (lf 10847144912193109417990) (lf 1540278906820018198) (lf 3490135) (lf 10847144912193109417990))) (node (node (lf 1677860873) (lf 846777897163571364) (lf 9076870068535266394278) (lf 1677860873)) (node (lf 30238650327059) (lf 12819325111) (lf 140754200477928) (lf 30238650327059)) (node (lf 8191075032088930599054) (lf 6241787981) (lf 3490073) (lf 8191075032088930599054)) (node (lf 1433773) (lf 53332555702301) (lf 3359079) (lf 1433773))) (node (node (lf 112710479126669) (lf 9076653869361651826838) (lf 7449976881) (lf 112710479126669)) (node (lf 100615985488019) (lf 12819308705) (lf 14020088513050675216444) (lf 100615985488019)) (node (lf 88521357631633) (lf 16040730831) (lf 3326251) (lf 88521357631633)) (node (lf 15906349229) (lf 53332689936415) (lf 3539321) (lf 15906349229)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 53332689952801) (lf 1294366)) (node (lf 1220629) (lf 33539064504349) (lf 2056403) (lf 1220629)) (node (lf 828750302635278484) (lf 47833655336967) (lf 2105593) (lf 828750302635278484)) (node (lf 303109) (lf 123709085556937) (lf 3227975) (lf 303109))) (node (node (lf 10134610055) (lf 3691405331) (lf 1603345246266867780) (lf 10134610055)) (node (lf 99516339626117) (lf 16980091061) (lf 2023607) (lf 99516339626117)) (node (lf 8117414157133615939732) (lf 1477220814650114056) (lf 3514795) (lf 8117414157133615939732)) (node (lf 126455515504774) (lf 1108007568553951382) (lf 3375457) (lf 126455515504774))) (node (node (lf 84122371432583) (lf 1499191) (lf 16644907208) (lf 84122371432583)) (node (lf 47832446984199) (lf 12819292319) (lf 8389615707) (lf 47832446984199)) (node (lf 1318945) (lf 15906513101) (lf 3293473) (lf 1318945)) (node (lf 1417261) (lf 123709890977949) (lf 3285391) (lf 1417261))) (node (node (lf 96217938927759) (lf 16711622839) (lf 202317522141232) (lf 96217938927759)) (node (lf 118208171532423) (lf 17248493745) (lf 1153060609606910172) (lf 118208171532423)) (node (lf 123705863954585) (lf 16040845519) (lf 3424565) (lf 123705863954585)) (node (lf 3288719399) (lf 15101321435) (lf 3416479) (lf 3288719399)))) (node (node (node (lf 11074183301) (lf 401455) (lf 1585320401457348640) (lf 1490998)) (node (lf 15944596496389) (lf 68723570810925) (lf 8389599349) (lf 15944596496389)) (node (lf 10404369013426501148690) (lf 12027736550504854511622) (lf 17249050849) (lf 10404369013426501148690)) (node (lf 11544076420) (lf 941365585509941392) (lf 3162443) (lf 11544076420))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 1892455) (lf 7305658333200028598407)) (node (lf 30238247673875) (lf 103915996946589) (lf 2039929) (lf 30238247673875)) (node (lf 52229017165847) (lf 1044949476249731208) (lf 3178773) (lf 52229017165847)) (node (lf 3288637449) (lf 8255135771) (lf 3490145) (lf 3288637449))) (node (node (lf 110510650499205) (lf 1396146124410372118) (lf 8389500973) (lf 110510650499205)) (node (lf 100615582834835) (lf 1564831) (lf 16980598971) (lf 100615582834835)) (node (lf 53328528793625) (lf 14832738445) (lf 3408169) (lf 53328528793625)) (node (lf 7315365933) (lf 139103322218653) (lf 3482023) (lf 7315365933))) (node (node (lf 927837190414786694) (lf 16711622809) (lf 958547) (lf 927837190414786694)) (node (lf 1253401) (lf 1153025970829394080) (lf 17248936127) (lf 1253401)) (node (lf 88521223381137) (lf 53331750412361) (lf 3359031) (lf 88521223381137)) (node (lf 3154436111) (lf 123710025162911) (lf 85771570872336) (lf 3154436111))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ba1d5c3150755 0x9aa133c2670926 0x7a409a426f8472 0xb740ea463383ce) (w 0x17dc2e342d385a6 0x18d61f683b08b8f 0x18de25a840b0765 0x97a31cc5fd0b55)) (q (w 0x15fa31dc4430916 0x17dc2fa463d8bfa 0x140a320c5b90c7f 0xeb2321c491092e) (w 0x8bc12e4645891a 0x13da324c0d50c8f 0x2bc09a464b89b6 0x38c003464d8242))) (q (q (w 0x12441dd40dd81ba 0x28412443b5876a 0x18d606386348777 0xb4616882db03a9) (w 0xb6e26d851309f5 0x13ea327c2df0299 0xadc16d465189b6 0x16de2fe85b68ca7)) (q (w 0x133a32ac5190851 0x195e25684530a1e 0x18c22bbc5e90aed 0x16b2318c5170a26) (w 0x9aa2d6c5d10bbe 0x16aa32cc4b705d2 0x17042df45ab8b6e 0xefc145811e8b6f)))) (q (q (q (w 0xa2e19183b8823f 0x193a1dcc3ff076d 0x136c27c43bf82ea 0x193e28886508b7f) (w 0x94206cc54501b1 0x7fc12d45458926 0x15fc12d41ff8406 0x15fe117824a8407)) (q (w 0x91612684810489 0x1552126c4ab09a1 0x16d42d345378a6e 0x15560e683430ada) (w 0x1a328c4af09a1 0x12842624325864a 0x197615b84fa8cb7 0x197e0ba82df0601))) (q (q (w 0x15be0e685330add 0x19862ba85f70bc9 0x9aa331c57f098a 0x128c3314665896e) (w 0x199e059861c8cc7 0x7840ea46698c22 0x19b62fb85748cd7 0x752337c4a30989)) (q (w 0x62431342e185c2 0x19ce22c84fc8ce3 0x173a33ac5e90bcd 0x17f62e285cf8bfa) (w 0x10b22b6c56d0399 0x4720bbc177080a 0x4ca33bc1810166 0x37430b413387a2))))) (q (q (q (q (w 0x60415e830281bb 0x19ee28b84ce8cf3 0x13bc12485770bf1 0x129c05083d10542) (w 0x19f62f485f88aef 0x19fe1e8845b09e9 0x108208ac0630229 0x18c08d468182ce)) (q (w 0x84410482f88d07 0x15d42fb855e8d0b 0x1a2622d84ec8d0f 0x140a269c27b09a5) (w 0x1784294468b89b6 0x1582346c0010ad2 0x13ba2b0c5db0bd2 0x8bc123468f8c82))) (q (q (w 0x1a4e2f085a28d23 0x96a34ac4830871 0xb0c0ea4697845e 0x7c0f942b18562) (w 0x1a660ca843a8587 0x16ba298c5330a61 0x16be2c185338b82 0x75234dc1950381)) (q (w 0x138c0ea469d847e 0x16be2d7825e8d3f 0x133a2cec5c10b39 0x14e42a846a1895a) (w 0xc0415c82d08aa3 0x108a351c1710606 0x14a400046a5871e 0x14ec10145298a56)))) (q (q (q (w 0x14ae02781088407 0x159229dc239049d 0x14e42c245658a72 0x1a9e1c483388b0b) (w 0x14e42be46a980a6 0x15f634681cc8a73 0x13aa2b4c5690399 0x168c1a1468d890a)) (q (w 0x1aae15481d48b47 0xabe15f82af03a9 0x16f415fc5df0bb9 0x15d42fb854a8b7b) (w 0x9422fbc10b0bbb 0x177c2cd41e783ce 0x4ea356c54d0b37 0x148c00046af80ce))) (q (q (w 0x177c2b145238a4a 0xeba2b1c54d0a4b 0x102428645af8b5e 0x422359c4e10d63) (w 0x8fc14946b58192 0x1ae626d85048d6f 0x97a35dc2c704c1 0x123412f46bd845e)) (q (w 0x28c08546bf875e 0x1b0e0ca81c28d83 0x17d4124848709dd 0x42229ac5350aea) (w 0x14c36145758d5a 0x1ab602e80848beb 0x13b2362c45b09d5 0x1fa363c45f053e)))))) (q (q (q (q (q (w 0xacc355407f8426 0x1aae24584388427 0x89c10946c98496 0xb4a365c30105fa) (w 0x1b3617e83030452 0x13e424c81e1049d 0x78c11546cf83ca 0x1b4618082fd041e)) (q (w 0xeca369c5210ca1 0x95236ac3a507ea 0x141a36bc30303c2 0x1b6625e82d907fa) (w 0x1b6e15582b903a9 0x93a36ec4050a0d 0x1b7e0e8823b033e 0x110a370c18d04a9))) (q (q (w 0x17a42ed46e38912 0xf6c1cb842e8bb7 0x17262f485c88dcb 0x17422f4c45909f1) (w 0x177c2e545d18bbe 0x82610483008b97 0x1b9e159821305a2 0xbf4181822905a1)) (q (w 0x89c03b821a8dd3 0xacc10986e705a2 0x19f42f346e78dd2 0xeba33ec4c109de) (w 0x18e42f146eb8dc6 0x48c14946ed8762 0x12dc16c82688ddf 0x6400d82548de3)))) (q (q (q (w 0x1b6628c86d88033 0x6d2379c49f0c59 0x6d610882650076 0x8ec108c20b0cd5) (w 0x996181825104aa 0x12cc22884950a09 0x19ae1c6833a892b 0xc0437ac20f0a09)) (q (w 0xd5c21746f785a6 0x14c629880008df3 0x9a237dc3fd0769 0x9b2104c2d50412) (w 0xb9c170426d8366 0xb86219844085ab 0x179a0f3c1e704a5 0xa5437045db8bb6))) (q (q (w 0x1b86232850c8bcf 0x1bf618a84330885 0x9be16c84b704dd 0x181a1bdc07906f5) (w 0xe404146ff844a 0x83c34f40338066 0xaec15681d48e03 0x73c0e982c4855b)) (q (w 0xab410786b883a7 0x9741638506858b 0x164a381c48709aa 0xbf22c9c3430d26) (w 0x142a132c2b704ca 0x67a284c509091e 0x1fa285c01d03d2 0x9cc137407f8072))))) (q (q (q (q (w 0x15fe251857e84df 0x1a6233bc2790ced 0xb0436746938952 0x1a660bc86e88583) (w 0x1b9a162c2f50589 0x14bc00042f582f2 0x149e29380008a5f 0x732000c52d0001)) (q (w 0x15ac0e6452d8ace 0x81e2b88206839b 0xd0a2b3c59f0685 0x16941a1456b8b42) (w 0x167e2d383428ae3 0x81a1a1c5a90685 0x17042a742078bbe 0x14b62f8852c8a9f))) (q (q (w 0x149a2b3c5f10acd 0x17cc2b545278be6 0x15062f085408ad7 0x165a2acc5e10ab1) (w 0x175c00045978bc2 0x7362eb81cc8003 0x155a2b8c5d70ae1 0x16d429745578b6a)) (q (w 0x167e2da859e8a5f 0x162a2adc58f0ab5 0xbb4162458b8b1e 0xbb60ca86c8858b) (w 0x15f22c7c1950879 0x9240c982330462 0x6c0cf45a1848a 0x91a0f3c25303ce)))) (q (q (q (w 0x17e429c85c90d56 0x65422d84ed0bf6 0x129434445a5894e 0x118c0f784fa8b4f) (w 0x130c33082488b53 0x14a22e0c22f0b6b 0xeb41d883a3062e 0xfcc1f8859e8b93)) (q (w 0x16a62d484f687e7 0xe3426085db08f1 0x71c2b084788baf 0x1c022b0c04f071e) (w 0xbf4283850903c6 0x12d420682df0602 0x158611285608bb7 0x120c2bc85cb0871))) (q (q (w 0x65425485a5048e 0xb7418045df88b6 0xb1617e82ad058a 0x16962d284870bbd) (w 0x93a2efc22d04b9 0x75436f823b003e 0xc0c17e82c10416 0x142c09d420b84ca)) (q (w 0x120c275426584aa 0x12942e3863f0872 0x17c61c4833a8bc3 0x118a2f9c2850aa9) (w 0x93c2fcc35d03d6 0x123c24984f909f6 0x1aae1f283bc8d13 0x6960d281ab0af9))))))) (q (q (q (q (q (q (w 0x11ca0d5c4db0a0d 0x16fc35c845908ca 0x82e15b820a8d93 0x187c12780c50bbd) (w 0xb4c16c82c703d6 0x5e430b85bf0356 0x107c1c783e50c0e 0x177e0ab82b7084a)) (q (w 0x94400f81eb033d 0x13f427d8499049e 0x1a2410585df078e 0x16dc2f78585056e) (w 0x7ae25084cb0bda 0x93e114822703a9 0x14a22efc0410119 0x144c0f546cf817e))) (q (q (w 0xc8c22b41eb8c56 0xe1c1a146df88a2 0x2bc00346e78702 0x1ba604f810a815f) (w 0x107a380c1a905c1 0xf2e1e583e987d2 0x137c382c23b0ddd 0xb7c383c2ff049e)) (q (w 0x5a430886170c0e 0x140a384c16502be 0x11cc20f846507ca 0x16fc27d8459078e) (w 0x16dc38484b509b6 0x132c2f582bf0bda 0x1b22384c62b0942 0xafc38482ef096a)))) (q (q (q (w 0x7ac25084cb0bd6 0x1b7c22742ef8c56 0x6840dc84390862 0x65c11a857c8d93) (w 0x1b2236fc1c304b6 0x18a425c846508de 0x1b2631584a10352 0x122c36f81bf0871)) (q (w 0x98412d80c9017e 0x18ac250846f0d92 0x422364c223043e 0x57c062837d0bbe) (w 0x11640f8861708e2 0x1b2416985bf05be 0x15442c282ff058e 0x17942e385ef0aca))) (q (q (w 0x128426585eb057e 0x1b7e37f821d0c56 0x14bc13082c90ad9 0x12402281bd0132) (w 0x18440628109020a 0x55c0bc81830c2e 0x87c11186ff0dbe 0x1614139861f05de)) (q (w 0x128426585ef0aa2 0x189428981eb0c56 0x8dc12e41eb856e 0x17aa265c0bf05df) (w 0x12d40d546df8a4a 0x1c2e203834a8e13 0x1c22386c48d04b9 0x1c3e289840d05be))))) (q (q (q (q (w 0x67a2a1c0010a85 0x65c185471183c2 0x10de25084370872 0x13ea389c1a90885) (w 0x10d423c471586ba 0xe2419d81c7086b 0x69c12f471780a6 0x19c02f808c8e33)) (q (w 0x1c7628981aa8e37 0x9aa38fc2df05fd 0xe1c212472184e6 0x97c06486ce8e47) (w 0x8dc05481068d9f 0x70c0cb86cf04b2 0x14c08442598a82 0x1c96062825c8a83))) (q (q (w 0x14b629685870549 0x135c144856f0dcd 0x161e27a84eb084a 0x1782393c2d905f1) (w 0x42430881bf07a2 0x1c9c05d81570306 0x187c22d827304de 0x15442f2862d0dfe)) (q (w 0x7ac10e84c90bde 0x18b433f86108e53 0x18fc3948295056a 0x7ac25084c90bca) (w 0x14b6142852c8cff 0x6e42b4825904b5 0x121c14481bf837e 0x18fc27a84eb0bc2)))) (q (q (q (w 0x135429685a684b3 0x11c423286c90a1a 0x103416f82590832 0x171c0b2815f0c2e) (w 0x116c111821f0c7e 0x6fc21c4259896a 0x6fe243848309b2 0x11c436483690be5)) (q (w 0xa26111821f0846 0x10f408580130a51 0x96c0dc81bd034e 0x15bc11a82850996) (w 0xa241c086e70b46 0xf241e881bf0b4e 0x116c12c8587079a 0x1614121867f0c5a))) (q (q (w 0x18fc2f785650aa2 0x17ac15f85ed0b6e 0x128426485e50b8e 0x6fe0f58223043e) (w 0x96616681cd0b19 0x164c21b4289850a 0x119a166c48309ae 0x7040c882a50396)) (q (w 0x12e419184510342 0x10dc21884330c52 0x15ac2c585910baa 0xf241e886e70ace) (w 0x119416685a709d6 0x11cc3108381070e 0x18b422d871708f2 0x18fc2f785650486)))))) (q (q (q (q (q (w 0x17942e385ed0b3a 0xafc0df81eb0942 0x13ba0c8c4c90bd6 0x14320dfc29b09b2) (w 0x64431241cb896a 0x144c2df41918c56 0xa6e0b8871e83d7 0x4c18585310b29)) (q (w 0x8e41398250854b 0xc2e17481aa859b 0x2a21b4c1f904b5 0xb422140a98a86) (w 0x7ec0fb82e0805b 0x10e42e585ea83f7 0xb862508433098e 0xb2166c2b70599))) (q (q (w 0x15442f7402b8056 0x10662638109005b 0x14ea21bc2c704b5 0xf4a21ec273056e) (w 0x15c429485b30132 0xb4264452d8b46 0x150e11c87208a77 0x1ad22b3c37f0671)) (q (w 0x440e1456b808a 0x65c02481c68ae3 0x162e0dd825e8b0f 0x71a2a1c4bd0a85) (w 0x16742f6458d8dbe 0x166c19d45918676 0x120c279454d8a9a 0xb7c28444838872)))) (q (q (q (w 0x2340a2808689e7 0x51618883b4810f 0x15722c9c5850ba5 0x103430b42038406) (w 0x166e28785be8b2b 0x11ca2b1c5630211 0x116c23c45b388ce 0x1b2c10b82128ba7)) (q (w 0xbd60bc869905ea 0x94a2f9c38b0c0d 0xbd4303467f8932 0x16f421042f58c2e) (w 0xc3419f442188f2 0xc8c1da433f8732 0xcfe02f833e8b7b 0x1a2c35ac21708d9))) (q (q (w 0x1c542cd46c98e12 0xc341cc833c8b37 0xa542f4471580be 0x1c5e1d380068bd3) (w 0x64238fc30f0679 0x64413d824d0a2e 0xadc34484d08323 0x22c00b80888e43)) (q (w 0xfbe1f784228e53 0x1302395c4070765 0x107c2ddc5bb0cea 0x111c1b9832c8ceb) (w 0x111e2db85ec865b 0x224045801700e5 0x1ce1c8842c802f 0x932396c51b09a1))))) (q (q (q (q (w 0x2d408e472f8a2a 0xacc36b473180c2 0xb1236bc51905a6 0x9b2162c2d9096e) (w 0xcb4281426d8976 0x1cce28b824c865b 0x16ae20f85ab0759 0x108a39ac0ed076d)) (q (w 0x1ce62608737888e 0x6da162c5130589 0x1cee01e82150896 0x134239ec5130d71) (w 0xe3c23c473f8a3a 0xae437b86da8e83 0x1d0e071811a8def 0x4723a2c05702e6))) (q (q (w 0xeaa3a3c1170062 0x17408943ab8dc6 0xec0db46e38162 0xaac12786a28e93) (w 0x30406585308557 0x168c1a185c90e97 0x16b62d684428b93 0x1b6a155c2ab0d31)) (q (w 0xb7c17e8509041e 0xbe23a6c6a302e2 0x141a3a7c179049e 0x6342f047518a2e) (w 0x1d5621984388ea7 0xf241f383a10b55 0x1d6606683ae8eaf 0x10a23adc63d0bc5)))) (q (q (q (w 0x284082475d8a42 0x142410c81548ebf 0x1d8e0b086a48ec3 0x14223b2c49f0981) (w 0xdc40aa47678802 0xad40954769885a 0xaf427e428f851e 0xa2e25c828a8ed7)) (q (w 0x10b23b6c4050a11 0x5cc08a476f872a 0x1dc613e8250822b 0x1a82392c22f0e49) (w 0x9fc39946a188a6 0x148413f824c8ee7 0x9fe1638300849b 0x133a3bac1850855))) (q (q (w 0x141a267c5150956 0x922281c5030d6a 0x92228ac22f094e 0x5a435246b5812e) (w 0x9743ad84c48d4b 0x13f23bbc48708f6 0x8bc12446f98df2 0x153c2f684c48ef3)) (q (w 0x8f41d380948ef7 0x197204ac0e1015a 0x18419e465d8a3e 0x1dfe0c4842e8efb) (w 0x107a145c3a70515 0xe941db478187da 0x1e1626d86d88f07 0x99a3c3c05b0235)))))))) (q (q (q (q (q (q (q (w 0x15640d7478985b2 0x1e2e17482708ab3 0x191412f478d896e 0xb8e17187048f1f) (w 0x1c1605680b5000d 0xed41db832b0e2d 0x84187432b8972 0xc3e1c9837a8043)) (q (w 0xdee28c817d0bb5 0xd2a148c2910255 0x9721cbc391072e 0x18e431e80cd0c8a) (w 0x7bc14681d48bb7 0x1d7a0f7c4fb09ee 0x39403e428d82b2 0x1fc13a8267006e))) (q (q (w 0x12d41d2872a806f 0x53e148814e80fb 0x14bc148c0d70e31 0xde423643a58ada) (w 0x126410447178432 0x146417e86db0dee 0x1bde25b827505b2 0x42a38cc77b0209)) (q (w 0x1744220472b809e 0x1d6c12f475f8b02 0x131423f83ac8ef7 0x1e461e3841a88ff) (w 0xef2328c27d0ca1 0x1e562868793892e 0x1e0213ec27d09a1 0xa5433944d182be)))) (q (q (q (w 0xd840f884628ce7 0xd861ef84fa83e3 0x10ba39fc2770e7d 0xb6439e478186da) (w 0x7942314797896e 0x1e6613b873288c7 0x1be2145c0e10515 0xff41d946f987b6)) (q (w 0x861ad80208f37 0xee21adc4ab09a5 0x12ac3a843b9895e 0x134e254858e895f) (w 0x1b222c7c4db0b35 0x60437b459b896a 0xbb625482ec8d93 0x1c1a33ac49f0ce9))) (q (q (w 0x143c2c746f782e2 0x170625185c08b1f 0x198a37bc2bd0ded 0x7c409d4707832a) (w 0x128c2da41f189fa 0x244015857c8b6b 0x92c12381f9050a 0x14e434b825f0382)) (q (w 0x6a411785850aca 0x7040ec824683f3 0x8bc2b2853903f2 0x80c0e041f98352) (w 0x1c040d481fb040a 0xac048852e83f7 0x92c21d825f0026 0x157433685c70c7a))))) (q (q (q (q (w 0x10cc11784a90abe 0x92a015c1a9032a 0x8bc29c81f9001a 0x1734237843883f3) (w 0x70c0e081f983f2 0x6a4254856d0056 0x65411781fb0866 0x12a40fc402b8e02)) (q (w 0x6a40e181c10e02 0x66c12541f98866 0x7ee288868a8337 0x80e31e86390f1d) (w 0x11be1d180c1075d 0x41a185c4b70615 0x3041d6457d819a 0x130422384248e03))) (q (q (w 0x34411b825e8ea3 0x38405681168f1f 0xe2e1c587508f3b 0x14322c8c5910981) (w 0x1a542d3479f88d6 0x18040b3860c8b4f 0x56c0b085fe8c03 0x1e0421445ff8c02)) (q (w 0x1836287868a8c03 0x7de0fb820108ed 0xbb234ac2df0db9 0xd41da46dd8b8e) (w 0xc8c36a40318062 0xfc41d646d58972 0x166418e43f1818e 0xe6c1ca834a8f03)))) (q (q (q (w 0xc2e288830a8f43 0x1e8e211834f083d 0x1a3d2c37f0aa9 0x14f2055c0ab0162) (w 0x12ac306453d8a46 0x18361c484768957 0x11023d3c5310685 0x16142e7825f0916)) (q (w 0x92a220c5ef0bc6 0x28430847a9832a 0x3b413a826a8f57 0x20a248c49d0922) (w 0x1eb602e824f00d2 0x3623d7c2790e61 0xb5428640d98a4e 0x8bc066825c8f63))) (q (q (w 0xf941c4841a8f67 0x1ede0ca81c68f6b 0xf6227803d0899 0x11362d185970639) (w 0x113e26386df0389 0x42236fc1a90d2d 0x117c2aa415d82ba 0x1eee0d481c48f73)) (q (w 0x1d26134874904d5 0x8bc0e38687048d 0x80a3dec4a9032a 0x14c43c047bf819a) (w 0x1f0606883ac8f03 0x1d6239ec4b30e79 0x17bc2c280cd0e1a 0x692386c5e30c72)))))) (q (q (q (q (q (w 0xeaa0d2c2310466 0x14f402a43ab862a 0xc6c06b86ea80ab 0x10861e8842081af) (w 0xed229ec0ed04cd 0x14c0e346eb81ce 0x18e42e783aa8f87 0x17662b785d88757)) (q (w 0x6543aa85fd0055 0x116c2d2829f0532 0x12a4123402b894e 0x8c412345fd832a) (w 0x15a40d385288463 0x108c1e486e68eab 0xa6427647c5883e 0xd3c23847c789b2))) (q (q (w 0x179431f845d09d6 0x1daa1a7c5eb057e 0x35a3b5c51f07be 0x77c23c40d7835a) (w 0x77e13a8788835b 0x1e2602280cb020d 0x6aa185c4050615 0x7c05c47c98a22)) (q (w 0x71a00fc2cd087a 0xf7c0f840b9809e 0xbfa21ec1850a3e 0x7342c447cb843a) (w 0xaf421e41cd854e 0x2cc15a8264854f 0x147c181443d84f2 0x15642b44589856e)))) (q (q (q (w 0x10f60c0843c8ab3 0x1f3613a82d904d5 0x15c2135c2d504d5 0x440e34571801a) (w 0xd9c23847cf801a 0x6242c4436786c6 0x1d401f458984f2 0x7141008474807f)) (q (w 0x12dc3e64475843e 0x183e15e860e8f9b 0x1f46111821f0ad1 0x6ba118c2990461) (w 0xc4c18a83430ab6 0x156e24384ea835f 0x6da3e9c27904a9 0xde428640398072))) (q (q (w 0xb6438e47d582aa 0xa7412247d7896e 0xb6428347d9831e 0x6a422247db896e) (w 0x34606882ee888b 0x9e40c486d705f9 0x36604880d885df 0x12dc16c82090e91)) (q (w 0x179c27a42098472 0x13042f2863f0bc2 0xacc16945e788b6 0x17bc2c286488e93) (w 0x196424c85068fbb 0x196625b80e505d2 0x38c03d814f02a9 0x53e243824680f7))))) (q (q (q (q (w 0xbac3b047df89de 0x12cc175879e8ec3 0x1f8623285088f3f 0x752146c0c70519) (w 0x4ec09b806d0246 0x56438c41378562 0xddc20847e3818e 0x2123f2c1ab0d72)) (q (w 0xf9437047e780ee 0x1fa638b81528dc3 0xb8a1b0c51b06c1 0x1d62171c1d50d3e) (w 0x57c2d545ad8b5a 0x1d6622e87b88b57 0xf5e1eb83dd0695 0x16aa1eec2df095d))) (q (q (w 0x153408444af87da 0x11a425981fa8a9b 0x1ee61e083e28b57 0x14323f5c37d08f1) (w 0x41238bc1550e2e 0x7f414447ed8bba 0x196620286588fdf 0xd2a172c2e504e1)) (q (w 0x1b6c18147f187ee 0xc643d347f38302 0xf6c1a543198636 0xbac35c47f587aa) (w 0x7323fbc4b308d6 0x173c0fc41cd83b6 0xd8615e836083b7 0x76a335c0510cd5)))) (q (q (q (w 0x10e42e685c50aca 0xb6a0edc433032a 0xddc0d54433857a 0x14aa2e2c4db0a0a) (w 0x93c17f452b82d2 0x1cae0b4872a8b9b 0x99a3fcc18503e1 0x1f642d04215842a)) (q (w 0x91433982ec8b43 0x14b61c0852c85db 0x16fc17e81e505a5 0x79615e81810cf2) (w 0x1cf22dfc5dd020d 0x137c35b467388d6 0xb4c33941238246 0x97a26fc2ad0576))) (q (q (w 0x11f6240847d0ebe 0x1da2339c1f50b41 0xf6427d46798806 0xe4e1c980848e7b) (w 0x16a23afc0450211 0xb921abc4f706ae 0x1e8439441b18362 0x13de3f8842885cb)) (q (w 0x1aba2d4c18f048d 0x12ec0d840b18162 0x1abe1e2812c8363 0x1de234ac5190d29) (w 0xe841f847298946 0x1da6254819a87e3 0x1b1a3bcc4b70f61 0x128436246c7894e))))))) (q (q (q (q (q (q (w 0xb8e15782e28d8b 0x1ea177c51905dd 0x9cc1044005800a 0x79628981e480f7) (w 0x1f8a104c49f0cf9 0x6540fc467d8142 0x6be18b81ae83f3 0xb122f3c4a10bcd)) (q (w 0x61c3d642c584ea 0x161a480048f5b 0x12ba0edc4a903b5 0x146c35044af818e) (w 0x1fc6029857c8f63 0x7e23fdc3630f01 0x1cb23fec5cf0a4a 0xc0a13bc4b104ee))) (q (q (w 0x9c2231c4f908c6 0x110a138c48f0932 0x11a418744438b26 0x3c02a430f881e) (w 0x176423340558382 0x546092815088cf 0x8608e80210679 0x1ca258c60109ed)) (q (w 0x12c625887f50802 0x3342d6848b0b5d 0xe4e03c839289ef 0x13e60c482790415) (w 0xbb2016c02d0209 0xbb60ca866d0b8e 0x8cc06087ed0495 0x164e33686dc8183)))) (q (q (q (w 0xfa2d6c0530c41 0x6cc19380f500b2 0x12b4229867a807f 0x114e39f861e8367) (w 0x1f5a2ecc2d90b89 0x12b4229467b87ca 0xb6e26f82da88a7 0x107a36ec4530c55)) (q (w 0x13242f685b70cf6 0x18e42f6847e8cf7 0x31c08285490a9e 0xf1c16d447f87da) (w 0xab22a4c6dd0cf6 0x1a6414a860f0ce6 0x14e439587890c0a 0x128c26285ef0aa2))) (q (q (w 0x152430a861b0502 0x11fe36e84bf08fe 0xaf417f8123049d 0x48e16b86070c22) (w 0x5a40af81570c2e 0x183c34c44c582ca 0x131414086150c0a 0x11fc0af816902ca)) (q (w 0x182c28986dd097e 0xc2e185861688ff 0x1e02262c4590b25 0x8cc32283af06ca) (w 0x1e40aa4233891a 0xc2a2a4c40300f3 0x1eda185c105018e 0x10ba302c2ff043a))))) (q (q (q (q (w 0x10a41fc834b0736 0xb5c28f85490fea 0x1844262876a87f3 0x185c1fc860702c6) (w 0x55c30e80bb018e 0x12411987a882c7 0xc2c0b1810700a6 0x187431384a30f12)) (q (w 0x17bc29c85510bca 0x10fc26485e30c72 0x182c30f86dd08fe 0x8ce1ef861082c7) (w 0xa7614b829d0ad9 0x334117858b0cc5 0x144c26f86cc8617 0x55c185804f0c06))) (q (q (w 0x16142a8857d020a 0x12fc14084c90bde 0xc2e0b180cd04ae 0x18821efc4a90f51) (w 0xc2c31543f98cae 0x152c33683de8617 0x13160b1822f08ff 0x58c26287f10c41)) (q (w 0x1fc2262c30b0f62 0x15260b1822f08fe 0xd2a2c5c6a10c45 0xb7c1f083d90b8a) (w 0x57c30b861105b6 0x1474256810502ca 0x3342a4858b08fe 0xc2c28e8163045e)))) (q (q (q (w 0x58e305861d098a 0x1cda185c2a70c21 0x1d7a23fc4c90712 0x69c05444c58196) (w 0xe960c783a48153 0xe922a4c73d0695 0xc2c31343a5845e 0xc2e0b180a1012e)) (q (w 0x5c4091804f0c09 0x184417484df0a26 0x19bc2f785650142 0x1e8c014852c8247) (w 0xfc426881090846 0x31c0af83ed0c6a 0x181c28982aa8a5b 0x187c066852b0502))) (q (q (w 0x16dc29686170246 0x178c2f685510c72 0x18ac308866f0bde 0x58c05180a109ce) (w 0x103c25541238616 0xd1c208430b88d2 0x163c2a44347868a 0x136c3fb830b0562)) (q (w 0x95c22942b18a1e 0x136c1b0430b8246 0x1f941ec82da86c3 0xb6e1d487b3058e) (w 0x108c01483350ff5 0x14cc2db81090c6a 0xfb416d85830a9e 0x187c1b0862702be)))))) (q (q (q (q (q (w 0xac430b80c70616 0x28421f86110a1e 0x12b40b1809b0146 0x58e30e81238246) (w 0x29a158c3a10759 0x91a053c5230a7e 0x1f02123c0a70022 0x5bc09b42db8746)) (q (w 0x3641d183ac826f 0x58c30540d9814e 0xc2e03a808482c7 0xa7404e80a50a5d) (w 0xa7611785fc814b 0x80a19ac4b70bb1 0x17440fc43618352 0x19ba0fcc5810a4a))) (q (q (w 0x104611781a90ef6 0xd82229c7dd0cdd 0x6a41d5436181aa 0x354376866e8757) (w 0x104606684108957 0x110623e8441098d 0x17f223ec0cd0a55 0x76e11781db0bd2)) (q (w 0x110a291c5750671 0x110e2d7825f0912 0x1c82246c4f7091a 0x6a437e44f784f6) (w 0x65c184843a8a4b 0x10ee05087288613 0x6a4246c0cd0919 0x6a418a848c8a5b)))) (q (q (q (w 0x6a40fc825e891b 0x1ad229fc22f0a67 0x10042d54549852a 0xf3e1e784248aeb) (w 0x5a2c0c6bb0a11 0xbfa00bc08903da 0x29a0f6c2df02ea 0x9d4180458385b6)) (q (w 0xe1c1e7458b830e 0x163e024874a879f 0x1b022d5c0490dd1 0xe8c1d745af8092) (w 0x17021d7c74b0a62 0x144c2794247848e 0x174604e85c089e7 0x1766051809b0a61))) (q (q (w 0x91e11784a3048d 0x1c622f4c09707bd 0xc6c1d846038142 0xe8c38040cb8196) (w 0x18161a6844c8637 0x1ada05cc2250171 0x2942fe42cf859e 0xdcc23645fd87be)) (q (w 0x9c439d83bc8c1f 0x12dc2838509092e 0x186e0c2875c8c2b 0x11ca311c1a30ea9) (w 0x188c367464588b6 0x195e117809b0146 0x123e24784930ddd 0x166a339c4050e99))))) (q (q (q (q (w 0x13741ab459b8a22 0xd5e1ea842707aa 0x14c21eac0c50e31 0x2f61a180bd0186) (w 0x181a061c4b50d29 0x5ec214467b80a2 0x1a661fa835682f7 0x19f215dc2bb09f9)) (q (w 0x182c30b86110946 0xfdc3ed467d8c3a 0x161c0d2869a8d6b 0xb5c14a82ff043a) (w 0x91412587d90c52 0x65405081630cfa 0x17bc29c85650486 0x82a0d2c60b0cb6))) (q (q (w 0x9dc315420b84e6 0x1dac0d28610848b 0x12a40ca82e108b2 0x18740b18629048a) (w 0x9ba0d2c51f0416 0x614166801f0126 0x19f4122401f834a 0x6940c2801f02fa)) (q (w 0x7c3c28624803f 0x164c2f2866e803f 0x1ce1fd80728127 0xb120aec04f02b9) (w 0x114200fc01f0312 0x69625c83b30936 0x7ea105c75b0d2d 0xdbc23641fb896a)))) (q (q (q (w 0x147c38481fb05ba 0x9160c4851f085a 0x91612283fb0fe9 0x91612285750fe9) (w 0x14414a86ff0f79 0x181c30e861f0df2 0x180400f86210696 0x147c0c4842907ea)) (q (w 0xfec3b782450497 0x9160c4851f0fea 0xfd4125839b0695 0x9143bf84290c02) (w 0x1dba122c1890a3e 0x13e4122424b87f6 0x12d43cd42458a3e 0x1b94039834a84ef))) (q (q (w 0x147c0c48699048a 0x916018871e80e7 0x13d2166c4810ab5 0x10ea16bc4f108f6) (w 0x3408242e18542 0xff43e4439b8212 0xa7c2d443f5896a 0x3662c180d887f7)) (q (w 0x6fc27784d70eb1 0x102c385443b87a2 0x7ee1fe81fa88a3 0x12d41ba83790f29) (w 0x5043a8437582aa 0xff421641418836 0xb4264447b8a32 0x15cc3fe8578805b))))))))) (q (q (q (q (q (q (q (q (w 0x12f407c878a8903 0x13c622e84ea8937 0xc0a27ac3c70411 0x24a181c2fd0422) (w 0x6640a7409388b6 0x53e25486c7053e 0x19520ccc4870411 0x14441ab42098312)) (q (w 0xa8e15184ec89f3 0x1bc2276c0c50a55 0x8e4139826f0076 0x37c07480068077) (w 0x16602c830a8ab7 0xc2e336863f0fbd 0x30604d81950181 0x10922b9c3130b3d))) (q (q (w 0xe0e1c18583879a 0x20a2c3c1a90d79 0x164e0c1808d06e2 0x110e0d483150885) (w 0xed2135c69d04d5 0x1b0a2cfc37306ee 0x4b22b1c0530ac6 0xa64311412d8786)) (q (w 0xfec04d80a30b53 0x14e412f857f0d22 0x1956117849f0b0a 0xe2e24f83d10715) (w 0xe2a2c6c58d0985 0xd541a5438b82ce 0x86610c80808cfb 0x10b234ec6d10a09)))) (q (q (q (w 0x3c40034147828e 0x106a078c32b01ee 0x8d431140f78d1e 0x11e611184788d1f) (w 0x1ade07c84bd0779 0x1cd210cc3790431 0x1fa42864379897a 0x18de3218636897b)) (q (w 0x54a1b5c36f06d6 0xe3c340436f82de 0x5e403b80168c87 0x98c1de4017844e) (w 0x16c19e4263893a 0x166e1fe859a867b 0x140a340c2410f99 0x85c34546bb89c2))) (q (q (w 0x7be26d850703de 0x3f210bc37f07dd 0xff41d986fb074e 0xe6402c40fd896a) (w 0x9b6074826c80b3 0x1afa1bfc2750e4d 0x17bc2c28029004e 0x92a013c5e30c72)) (q (w 0x118415d424b8316 0x5d413c82f88577 0x16ac262852888c3 0x108c1e487a48b57) (w 0xcd2345c7a3083e 0x9ec36943358a26 0x13e61fb84f88d7f 0x2c2367c1d10f59))))) (q (q (q (q (w 0x62423d40b182fe 0x1ad627086b488f7 0xdaa368c4a70f8d 0x103c1ba436b8816) (w 0xfee25383fa86eb 0xc2a31bc40b0c6d 0x128c301430b894e 0x1b6c09382ce8c07)) (q (w 0x14643ba412789ca 0x1b4e092834a89cb 0x7be1fe851103dd 0xeea1b4c3690381) (w 0x9721ddc4a70542 0x1f4a142c287050a 0x1bc02c4287816a 0xd4e1a984f080b3))) (q (q (w 0xe3c0b083ed0e71 0x10240b6815089e3 0x1b76235869e82db 0x178c2c285cf0c75) (w 0x131e0d484c70bde 0x12f2301c1650c05 0x22225ec4e1024a 0x94013408986be)) (q (w 0x1a44052857e804b 0x3ac3c340278946 0x4142c7810a814b 0x160e373858286bf) (w 0x1f141f583e70686 0x106c37084768687 0x17ac15f85ed0b6e 0x18ee0c386828b1f)))) (q (q (q (w 0xcb2189c3130acd 0x11ac10d432d899a 0x133628c86b48437 0xef61de844b0a19) (w 0x13aa2b3c39b0631 0xd461e6841b06a2 0x18d4063831b0acd 0xde22b3c3ed02be)) (q (w 0x117c23c43798922 0x1a0e1a486ba88f3 0xd641ce836d0009 0x1d402b808b0106) (w 0x16142b28368800b 0x1b9425840838346 0x84e109861c8117 0xd5a105c20b0cdd))) (q (q (w 0xadc30e435787ee 0xacc11482fe86b3 0xdb6270850686d3 0x6340f9439d8966) (w 0x12c622d84d283e7 0x1d0a11bc2370d1d 0x101c341468f80b6 0x7e60fc86de8d6b)) (q (w 0x18a21eec40d07b9 0x8bc09180cd0a66 0x14ce121861f0c4a 0x73232ac1950ca9) (w 0x97c12e828503fa 0xc8c19e8006839b 0x101c3c141fd8516 0x2940034285896a)))))) (q (q (q (q (q (w 0x1a052c7310f3a 0x5d4052428b8e8e 0x9e4052433d84f2 0xb4c34f8292814b) (w 0x17e412a429383aa 0xade15b81eb0ca6 0xeec15083d10331 0xa42b387808333)) (q (w 0x18d421187a306c6 0x178c31c83ed0eae 0xe6c08485ed0b6e 0xa60af85ef0aa2) (w 0x66633786610331 0x1a139c2730c39 0x1872079c0fb01e6 0x1b442aa43638f56))) (q (q (w 0x6760ce8286880f 0x542143c3d10c21 0x146c34c41518812 0xfde1fb839c8847) (w 0xca623483290c6d 0xd0a2fcc5310685 0x17dc1ef463586be 0x6460c8861c8bef)) (q (w 0x187a31bc1870d59 0x18fc2d346618f32 0x129622d84a50b8e 0x2ba2d3c12d0269) (w 0xac2057c611016e 0xa8424140b787ce 0x3da158c4a908b6 0x101a07bc3c909ae)))) (q (q (q (w 0x3ac00344078d8e 0x97411b82608907 0x12a62348766846f 0x17f2241c4830655) (w 0x161429c80830522 0x16a22fec195045e 0x384195429f853e 0x64145432b8906)) (q (w 0x19dc05982b50f3a 0x1d2436540b38302 0x9ec399428b8d9a 0x120e3b9860a84f7) (w 0x1872187c321061d 0xbac0a943218ee2 0x1b4171415380ee 0x1872171c153026a))) (q (q (w 0x122c184427b84f6 0x1252175c25d046e 0x116c3a043098622 0x8dc22f82cc892b) (w 0xf041a542cd84ba 0xf641f0834a8783 0x1b042ee876887b3 0x14c2fb404b8096)) (q (w 0x12e051804a87c3 0x16a606481a70ac5 0x90c091870f0c49 0x185c24180ff04f6) (w 0x17762418661018a 0xd041b283d30839 0x154418f83070b86 0x14c2a085230a9a))))) (q (q (q (q (w 0x14c42d885990bba 0xf8404d85a90a52 0x1984117843f0096 0x9ec121812309ce) (w 0xe24097848301fe 0xf7c080825e825f 0x157c2ae866d0c7a 0xc1e029822f0d86)) (q (w 0x185a18fc5bf07bd 0x4bc0af83418e1e 0x9ec12181230c4a 0x4be1fc848301fe) (w 0x147435083e10c41 0x90c1b18661045e 0x4bc308816504f6 0x1fd4217412f8906))) (q (q (w 0x92e0c5824b0f42 0x2841b182330ff1 0xa5433683df012e 0x1bfc05c87bd0abe) (w 0x14c0ca824b0c0e 0x108c3d8851b0c42 0x198411786250c4e 0x3fc13d82430246)) (q (w 0xc7a091c12f0906 0x15da097c0a30092 0x2c0008553023e 0x4c406280bf0192) (w 0x14dc08581050266 0xa841e8857b0a9e 0x284330822f0776 0x18b4241816504f6)))) (q (q (q (w 0x6cc2d6400b8246 0xcb439740c98906 0x125c0d984ad099e 0x3c41dc83b50006) (w 0x2ec062861707fe 0xac2078c6610906 0xffc2148195078e 0x55c0ac86170a42)) (q (w 0x189c31280f10206 0x172c2a785fb0192 0xeec2bc857b0a72 0x1984117800b0c5a) (w 0x9ec24180a10246 0x286091862c8017 0xa7a064c053063d 0x57c06485630136))) (q (q (w 0xa72078c22f018a 0x3c62a580f10cda 0x13b2081c1b30c41 0x12c303861701e2) (w 0x8bc0ab818302e2 0x4bc0788540820b 0x3c611780c502be 0x158417f824f0c0d)) (q (w 0x138c235845b0db6 0x16541ee82df0a12 0x184408280f10c2e 0x9ec28b81950206) (w 0x2c24180a10cc2 0xf5c1fe861a8143 0x189c30885210652 0x2e312800b0142))))))) (q (q (q (q (q (q (w 0x16942b180c1053d 0x8bc02584a7019a 0x9ec33084830016 0x1f0a025c1b30c42) (w 0x88c0c783fb0d0e 0xa6404d86228143 0xc1c050812f0192 0x2c066822f0b4a)) (q (w 0x12c13d86610906 0x2e091862d0206 0x7ec1b581470b3d 0x18a2025c3fd0b36) (w 0x12d434140a18016 0x32615a861c8183 0x3c61c083eb0835 0xf440ad83ed0ce9))) (q (q (w 0x50409f86468207 0x1d940638028820b 0x1d942f186390636 0x42e20787d48053) (w 0xa203cc40f00f1 0x129c29a402987da 0x48e11e861c823f 0x11fc30681570f95)) (q (w 0x1ae40d5846507ca 0x4be25984df0a26 0x75c30b80d505d5 0x161416382d305be) (w 0x4c62f285c70bde 0x11c424483330d25 0x116430e83ad0762 0x185c27e865d01aa)))) (q (q (q (w 0xf9431386950fea 0x17140d5812f08ca 0x136c25981310d72 0x17942e3851309be) (w 0x17ac15f85e30c72 0x1d82097c4a10cb6 0x9e430e4131880a 0xd4c1c2833a8267)) (q (w 0x11ec28c836a827f 0x63e0ff8206828f 0x18720d5c2530c39 0xaa430e41b384a2) (w 0x7fe159861c83af 0x1872103c2550c39 0x2b430e423d8c9a 0x2d605a861c815b))) (q (q (w 0x187211cc2390c39 0x90c140423b8476 0x94633b861c8497 0x1872129c2af0c39) (w 0x6430e425584de 0x9be160861c8033 0x18720e9c24303a5 0x1bdc30e42798d12)) (q (w 0x79e0f3861c8503 0x1872154c5430c39 0xbd430e42af8ca6 0xace36b861c8563) (w 0x1872132c2650c39 0x25430e428f851e 0xad6328861c812b 0x1872160c7050c39))))) (q (q (q (q (w 0xd6c30e42eb8f3a 0xc1e3d7861c85eb 0x187218dc5890c39 0x10f430e42ef85de) (w 0xca62f3861c863f 0x187203dc07b0c39 0x13dc30e432d8a8a 0x58e12181628667)) (q (w 0x1872121c7d30c39 0xec30e433b8d7e 0xd4e230861c8077 0x18721adc67f0c39) (w 0xcf430e40a5814a 0xd8e1b4861c867b 0x18720cec19d0c39 0xadc30e40af815e))) (q (q (w 0x9f613e861c856f 0x1872059c0b30c39 0xb8c30e428b8516 0xda6050862a85c7) (w 0x36c16482cb0ad9 0x6000852f0a8e 0xd2a051c0a30335 0x36e28f86f90c02)) (q (w 0xff407e80030489 0xdcc1c883450096 0xfd40fd85110b36 0x81c1e387528097) (w 0xa5425240fd84ca 0x30207ec45b01fa 0xff421683970daa 0x5e00b82128183)))) (q (q (q (w 0x66e191877d03f9 0x14320fec40d0dd5 0xed423481a5036a 0xc8c25c83b3092e) (w 0xb8c0a98252834b 0x96c245871282a7 0x17bc2f185850b9e 0x15d43fa864e836b)) (q (w 0x916314816306b2 0x188412286710115 0x18a42098625025e 0x7ba129c51f06d2) (w 0x18a425c85750fea 0x128427841ef84a6 0x130c18585e484b7 0x6aa132c49f0542))) (q (q (w 0x6a40da41ab8926 0xb1c3f08444836b 0x6d62f181b50b9e 0x4ea171c1330515) (w 0x7460e882b90b4e 0xae60d380d304bd 0xff423d83550411 0x7600e80708413)) (q (w 0x472038c0450b19 0x79e13e849303ce 0x81610082050415 0x1a72105c21f08ee) (w 0xb5a13ec35b0356 0xf4408f430b88b6 0x127c275411f8542 0xb5616a850486ab)))))) (q (q (q (q (q (w 0x5c11380770111 0x176200bc1790426 0x159a044c35f098a 0xe6c2fc435f87e2) (w 0x12ba1b5c54f0b6e 0x19041e6845d0d1a 0x109a1b9c3ed0f46 0xff428884f9072e)) (q (w 0xf6c234834a870b 0x12e1c281fb0096 0x17bc0ac85850399 0x19bc33183d50b6a) (w 0x12a0e6c22f018a 0x3fc28f82570d32 0x147c29983328097 0x17020fdc62b01fe))) (q (q (w 0xabc21982950f56 0x16142c043338c9e 0x132422085ef08ca 0x147c3fa84010352) (w 0x7ec3128245019a 0xccc07f804b04ae 0x12e12b804b03f6 0x147c30581890115)) (q (w 0x12ac30b404b8096 0xce2045c3e50806 0x10b41be83950cf6 0xc542f6859d0116) (w 0x189431082530cde 0x147c30580730312 0x934315408b8096 0xda2045c08b0c16)))) (q (q (q (w 0x7ee04580c50a7e 0x7e405d82c70cf1 0xda430b817d0a7e 0x1eaa0fcc51f03f6) (w 0x1edc1ef821d0d46 0x95c30b824b00a6 0x12fc07f822f0a3e 0x19bc2f785390aca)) (q (w 0x1eaa0fdc08b03f2 0x7ec0e68097054e 0x7e404584a309ce 0x1c22045c04b0c42) (w 0x73628f83fd05a6 0x7320fcc3570695 0x147c3fa81f90576 0x123412941cd8116))) (q (q (w 0x182c312862103f3 0x36a0e6c04b039a 0x62428f84fb09ba 0x22e04581cd0fea) (w 0x2ec06a81310c2d 0x624117851f0886 0x94c0258621055a 0x73403986250116)) (q (w 0xbf413782d280e7 0x147c0c481330636 0x1892045c07306b2 0x1884045860b03f2) (w 0x56411940db8096 0x424387864f0c2e 0xd64305862100a6 0xcec315808b0a76))))) (q (q (q (q (w 0x12e025807301b6 0x19ac1c684350171 0xd02039c6070dfe 0x182c06d804b018a) (w 0xb24324404b8116 0x36e143862c8173 0x4c61c781670849 0xf8a0b3c32304ed)) (q (w 0xad20e6c3450692 0xacc28341f98a2e 0xd6c0d583fd0a32 0x189c0c4811d0036) (w 0x6e3128133016a 0x4cc0c482eb000d 0x8ce1ac81b283f7 0x189a122c4b506d9))) (q (q (w 0x6e00d862503f6 0xd64157835d03d5 0x46c1fe803083d7 0x6c07586270312) (w 0x1aaa00dc6250266 0x106c18880e1074e 0x16741c486a7000e 0x10402b805d0b6e)) (q (w 0x188437f84b50bda 0x139c06d849f0986 0x2ca0fdc1330166 0x18c37f40b38266) (w 0x7ee00d862503f6 0x75c00381290129 0x43c08882850486 0x16c19e80b3014a)))) (q (q (q (w 0x65c311406180c2 0x13bc16b84d903ba 0x90c14a80c9050e 0x179431f808f015a) (w 0x2560c6849f0986 0xa5406482870615 0x179431f81330032 0x1a052c49f0986)) (q (w 0x7140528095812a 0x163426185ef0aca 0xc2052c041093e 0x90a018c41f07ca) (w 0xc2059c6670192 0x29402b82870bfe 0x2cc26185ed0b6e 0x10424f858d031a))) (q (q (w 0x10343cf87168063 0xd6c0ff821305a2 0x4cc05a80190356 0x7f2052c0e702ea) (w 0xd60528065006a 0x29401a80570129 0x7140c680610062 0x17bc2b281fb0b1a)) (q (w 0x127c00d86250986 0xb6415440318082 0xc401ac61f01da 0x7fc0ce40318c4a) (w 0x181c37f849480af 0x1962f582bf00c3 0xc1c0c3849f0986 0x3ac07080070036)))))))) (q (q (q (q (q (q (q (w 0x111c32140958c4a 0xf9433486070eca 0x2b41438325076a 0x25431d8119016a) (w 0x6c312813304a2 0x127c2dd40958062 0x18842dd87b4814b 0x6c3338287093e)) (q (w 0xbc40aa40b3812a 0x185c1588075000a 0x4cc1c4875102b6 0x181c0c386210826) (w 0x199c143849f0716 0x3ac31082c10cd2 0x6c31280b30582 0x17cc3a84005812a))) (q (q (w 0x2ce24f8157030e 0x241c481410599 0x3840758617000e 0x2cc08980bb01ce) (w 0x17bc2c2849f0266 0x17b42db85e50c7e 0xc7c06d40098eca 0xd43108009078e)) (q (w 0xc404a800509ce 0x1e42002c01b0c4a 0x15c195400987ca 0x1ee435a870905a6) (w 0x7ac0f281cd0696 0x18b425a8513055e 0x104c3128133000a 0x7e431540058036)))) (q (q (q (w 0xbe2002c0050c4a 0x5d409982df0e22 0x6408e401b8486 0x5d4099801b0063) (w 0xd624c81b28037 0x15e31380db0651 0x4cc32d80fd0bc9 0x18b41218181031a)) (q (w 0xbbc02b81330466 0x25609982330c5a 0xb4c0ea86f505f5 0x38609987328167) (w 0x894316845b0841 0x184c30482b7071e 0xc0c0ab8181030e 0x6c30c83ed0476))) (q (q (w 0x4cc070862f000a 0x107a073c24305de 0x56c1e885e10b72 0x116c317800507da) (w 0x4d4096831e81d7 0x142c07586130302 0x6c30c8243031a 0x48c07080e70c62)) (q (w 0x18aa00dc2ef0476 0x15a00dc01b0642 0x6c17780e789ce 0x93c00e40eb8266) (w 0x1abc17c81350c66 0x761818501068e 0x143416981e903a1 0x141d48181003a))))) (q (q (q (q (w 0xbbc0998035065a 0x254091823b0486 0xb7c073801d8036 0x6c15b862d05de) (w 0x7407540fd8266 0x7609982b70c5a 0xefc0718031000d 0x1ac40ba81230256)) (q (w 0x8ac1068035065a 0x4cc121874f03c2 0xd4c00d80950476 0x44a018c0fd003a) (w 0x142c00c81350296 0xd4c0f08031033e 0x3f4286801d02ea 0x90c0998035065a))) (q (q (w 0x189c1f686168033 0x18b40c080ea803b 0x2cc107851305f2 0x4cc01a832d03aa) (w 0x6400d80950476 0x18b40c080e68063 0xc40f082b705f2 0x6c12182ef0266)) (q (w 0xadc073862c8063 0xb7410884ff0fe6 0x25411d80190062 0x90c09982ef0036) (w 0xb4c28c827c8033 0x127c37f858d031a 0x18b40ff862b0037 0x474031804106b2)))) (q (q (q (w 0xc609981890032 0xc401ac52103cd 0xd2018c1890266 0xb8a01ac1890266) (w 0x14400d40958312 0x4cc30386210c56 0x641ac862d03fe 0x25401a80310312)) (q (w 0x18fc185401b8a32 0x181c14386430b72 0x189c308801d0063 0x18b40648295000a) (w 0x6a4220403586b2 0xc040c3803480a3 0xb4c00d81330cbe 0x10ea01ac01903fe))) (q (q (w 0x2561e882d701e2 0xf9431380310c21 0xd4127820f0a12 0x32414a821305a6) (w 0xd6431681d703fe 0x1842018c01b0032 0x16dc04a4035812a 0x1d942f285ed0c7e)) (q (w 0x1844109849f03ea 0x32414a80050c56 0x145c00c83590c5a 0x6600d86270062) (w 0x62421f851900f5 0x116c15185688037 0x97c16482cb090e 0x46c05d80dd04c2)))))) (q (q (q (q (q (w 0x1eec02080470a52 0x16142b2863f0f1e 0x1bfc0d485ef0bca 0x146417187650c0e) (w 0x187c045862d093e 0x184416080230036 0x6433380b50266 0x18aa00dc189000a)) (q (w 0x6e099801b0e5e 0x189a018c1750d1d 0x1ee31586690206 0xbe410e8055089d) (w 0xefc0aa83c5051e 0x16142b280750f1e 0x130409885ef0c0e 0x2940d4817505be))) (q (q (w 0x185c06e849f07a2 0x18ac33486270c3e 0x1409980ff00f6 0x38401183310036) (w 0x2d405680070076 0x9e428140238032 0x136c0f581cd0f72 0x18b41ac8513055e)) (q (w 0x10fc33381330046 0x149200dc0190036 0x1432d85e30b9e 0x187c00d86210c56) (w 0x8e00c82c10076 0x10fc011845505e9 0x8e4136401b8036 0x86010842e8047)))) (q (q (q (w 0x8437f845b0fd5 0x17ac15f851905c6 0xda40f7862d0eca 0x16c09980230c3e) (w 0x6431482c1064e 0x1ec30b40218036 0x6416080050062 0x7ac23140318266)) (q (w 0x18b41ac851309b6 0x8609980210062 0x19c430b825b0c0d 0x140108175030e) (w 0x72010c01b06d2 0x36c20d86070e8a 0x16dc31383890716 0xb8a018c7650bda))) (q (q (w 0x18b401881890a32 0x18a4011861f025e 0x6c1b480210c42 0x6433386690582) (w 0x175a018c0050266 0x181c24f86ff08b6 0x1884097862d0062 0x187c00283690042)) (q (w 0xb0400d86290046 0x6c05080190266 0x2341b88080800b 0x61c0e782290d9e) (w 0xf4416b401980ba 0x15cc19b401b8542 0x15b40268013027e 0x6542bf8083014e))))) (q (q (q (q (w 0xe8c1d082470532 0x179431f84a3090a 0x161414885ed0b3a 0x19bc2f7853907f6) (w 0x3541014021845e 0xc613a853c8047 0x164c04683c30cf9 0xbcc17b813b026a)) (q (w 0x1dc01c404d80ce 0xfc41cd85c88073 0x1560af80c707da 0x1b8a02dc49304c5) (w 0x5bc02c405d82fe 0x1d6253823080b3 0x19ca03dc40b0349 0x12dc16a40818a32))) (q (q (w 0xe00180188117 0x91200bc0c9002d 0x102425e401985a6 0x28625983bc812b) (w 0xdca052c16f02a5 0x64c1d240ad82be 0x50c165868a8167 0x1af41fd813d0592)) (q (w 0x2d60d4822f0dbe 0x1a4206dc3c907d1 0x195206ec5ef0a72 0x85a070c7070202) (w 0x1544014805502be 0x16dc2f186390bde 0x71202ac7650bda 0x18a2054c7cf0152)))) (q (q (q (w 0x126405040e3825e 0x28624881df0f9a 0xed2073c4bb076d 0x39c24b850d0896) (w 0xdba073c2e90976 0x1b7428340eb80ee 0x58c31440fd8a12 0x17141ec81f08203)) (q (w 0x10dc0e5410f857a 0x111438984650916 0x4460d4863d0b9e 0x87c32282010d35) (w 0xe03480028227 0x5600a80130afd 0x116c0a786d104b1 0x145414c80b280d3))) (q (q (w 0x17bc29c85850cc6 0x119c23841198cde 0x37c340411b88f2 0x64c2b8866281bf) (w 0x6a436f83fb0002 0x14e42b28585045e 0x33c069866f0bde 0x6d41f283aa8003)) (q (w 0x19ba069c5e3062a 0x187a06ec4a301ba 0xa2a00fc04b003e 0xb7c001404b8316) (w 0xd2c1cf83f70032 0x51c23d82090656 0x62c1b1400387fa 0x12a41fb834a823b))))))) (q (q (q (q (q (q (w 0x4a620286168247 0x12dc20682e90e2d 0xba407c86148257 0x7640d6412d881a) (w 0x17bc2c28104825f 0x1d4433785ed0b6e 0x72a082c41b0946 0x34331413188ca)) (q (w 0x3600a85f1001e 0xd2a007c38107dd 0x560b9816d00f2 0x168c14b85d10a51) (w 0x3c1e783cb0aaa 0x1d8c303413382b6 0x18ec1f2813d8b2a 0xd7a09fc0ed06f2))) (q (q (w 0x185c00e815f0f46 0x8842aa401d8c4e 0x116c2e9814f0da2 0x41400783830792) (w 0x16dc2f2863f02c2 0x17b41c485eb057e 0x50633785ef0a72 0x1de20a1c3ed0ec5)) (q (w 0x51e0e782e7042a 0x19940e5860f00b5 0x141a02dc14704ce 0xb1c05d83110f26) (w 0x161436f8587036a 0x6da0a3c4b50bde 0xe403f414b80ee 0x4ac1ba815504e2)))) (q (q (q (w 0xa541bf403981f2 0x125c188811080ff 0x44625a83b7076a 0xb9201cc2e90071) (w 0x442095c18b049e 0x4da0a7c5870176 0xb12055c3d90156 0xb640504137830e)) (q (w 0x4bc14440a181da 0x87c165818e825f 0x16142f581a3040a 0x54e11784c90bde) (w 0x14640c480c10005 0x14416381308007 0x13242f7858504c2 0x17c02640518352))) (q (q (w 0xb241658568809b 0x125c13b4131846e 0xff426380510622 0x178c1fe81110176) (w 0xb4c07e40518986 0x1f4186834a81fb 0xc8c03d819b0656 0x1eac0c1810e8223)) (q (w 0xbb20adc513012e 0x56c0af841f078e 0x1d8c30381370c16 0x13242f285ed0b6e) (w 0x1f5c1f2851305b2 0x1f5c2ca845103d6 0x28402d4161896a 0x1f3424c827505b2))))) (q (q (q (q (w 0xcc003405b81da 0x4f4037805d049e 0x11fc20d8157050e 0xe2402d83e508a2) (w 0x17b42db813f0c42 0x9d43e684c9047e 0xb6406f803101da 0x1aa2018c1610c5a)) (q (w 0x182c3138621028a 0x14c42c185a28067 0xb4022809b0a52 0x17bc2a885af0212) (w 0x17b42db80db001e 0xf3439140458992 0x36c05e804480bb 0x17bc2a885af001e))) (q (q (w 0x13242f685b700ba 0x1adc24e849a801f 0xcc01c832301ce 0x185c2ca80f902e2) (w 0x3e0af800e8073 0x18b40cc86110072 0x13242f6859d02c2 0x64431380310c16)) (q (w 0x189c1d480310c16 0xff402d40318c3e 0x57409586068073 0x2ec07d80f30432) (w 0x185428484e30c2e 0x1b6426682d9025a 0x154401c860b0a32 0xff430f84c90bde)))) (q (q (q (w 0xe242e940318062 0x29c00686208073 0x2ec06780270b7a 0x191c0ca83df0346) (w 0x51c16386290d2e 0x144c31384b50e3a 0x17b42ce853901fe 0x130c2f785850572)) (q (w 0x8bc38786170946 0x7c2022c031000a 0xaf40c083d90bd2 0x20c013405b800a) (w 0x130c2f78539045e 0x16c30881950946 0x14e415c80450816 0x8bc26185ef0b0a))) (q (q (w 0x144c01880050946 0x56a022c70f0c2e 0x181c0c88725058e 0x17bc2c2855109da) (w 0x3140af84c9005a 0x1c3c30b80450c16 0x189c01884b50752 0x23c01e8006805b)) (q (w 0x29c05884650862 0xf7c14a84710872 0x115c14e845b032a 0x4cc30383c7050e) (w 0x340a081050c52 0x12fc3108389016a 0x16dc2ce85e50b8e 0x3fc2f582bf0bda)))))) (q (q (q (q (q (w 0x8bc15c853907f6 0x54c26185ef0b0a 0xd2c1cc8060807b 0x444191807b00fa) (w 0x116316814f0c52 0x12c2000c0010b0d 0x4314819b060a 0x11443b186070732)) (q (w 0xea401e804507ca 0x178c3168627096a 0x17942e385ef0b0a 0x17ac15f85ed0b6e) (w 0xc401686f30986 0xa7a000c00501fe 0xf7c34b86470122 0x34105829d00d2))) (q (q (w 0x165402286210712 0x189c002822f0002 0x14e42c285e30c5a 0x16742f2863f0bde) (w 0x130c2f582bf0bda 0x6018802d0de6 0xcc01ec0bb0ca9 0x130c2f785ed0b3a)) (q (w 0x3c2ca86f30062 0xb431680010c16 0xa9426940338c4e 0x24c02e856b017e) (w 0xcc4070865508b6 0x17bc2a8862d0066 0x17b42db85e50b8e 0xc401686f30986)))) (q (q (q (w 0x64431380010c16 0xea431380010c16 0x53c00186288003 0x16142f1800107fa) (w 0xc425184c30bde 0xb600f80008007 0x4c408382c90cad 0x185a019c0c50e4a)) (q (w 0xfec029803306f6 0xf437d4033845e 0x188402886290646 0x15442c280010066) (w 0x28c25f82570496 0x17bc29c80030c16 0x128c018822f0986 0x18b2001c02d0c5a))) (q (q (w 0xb6000801f803e 0x62019c0030009 0x139409d87a100da 0x184406486c5078e) (w 0x41c20c809702b2 0x304381862100a6 0x57430385190316 0x41fe84b5018a)) (q (w 0x15442c2849f0006 0x1d942f2863f0bde 0xcc3058031005a 0x10ac00b82fe8033) (w 0x138c03987a1049e 0x5f406182df09c2 0xc00083fd0a32 0x17b42ce85ef0aca))))) (q (q (q (q (w 0xb43b285eb057e 0x30a001c0330c16 0x1443148167092e 0x6430b80030c42) (w 0xc4016849f0002 0x187c09b862c8003 0x17b42db81430c0e 0x189c00086250cde)) (q (w 0x116c1b384068007 0x12141a880178226 0x2ec05b83ad0762 0x1fc124401987da) (w 0x8b411f8097049e 0x61c00c87cd022e 0x50c303800304ea 0x14e42b284a30c4e))) (q (q (w 0x18e42f2863f0bde 0xafc2f685b70bc6 0x4312866f0bd6 0x1f9c05540038c3e) (w 0x5402c806f0732 0x560b9807900c6 0x187c31681750589 0x92200cc0030c2e)) (q (w 0x11c1f283d101b2 0x5542c784e90086 0xdc1c78741089e 0x128c31386070dfe) (w 0x178c31c85ef0a72 0x189433785eb057e 0x68411680ff0002 0x1f3424c810b03be)))) (q (q (q (w 0xba425b817501ca 0x15243a7402d8c2e 0x8b411f802d022e 0x6413a81750f9a) (w 0xc30b82e901ca 0x19bc2f785390946 0x168430840038c3e 0x56c17f8295057a)) (q (w 0x7d4107860702f2 0xf9423686a50196 0x1e5c19a8513003a 0x128c0b181010fae) (w 0x18e42f785390aa2 0x19bc2f685b70bc6 0xc16c860b096e 0x187c00086250c4e))) (q (q (w 0x7604483428033 0x6bc14c83e701ed 0xc541c481f70ab2 0xe2423c85f5062e) (w 0x1b4423a811a805b 0xc4c18a802d08ba 0x18fc1c480530d52 0x1e340a5814c805b)) (q (w 0x1c5400382410242 0x1e41a58059065e 0x1c52018c4b7012a 0x19c1c9834b065e) (w 0x3d4077800700be 0xc625b80950062 0xa4c22782290bbd 0x1e340d881a10db6)))))))))) (q (q (w 0x5c425182410242 0x93c11f878c8067 0xcfc38a871b0892 0x70a01bc39902e2) (w 0xa4c020835d03e6 0x68436d808d0272 0xcc3c681b1043a 0xdc00382410242)) (w 0x5441a5806f0732 0xfc33785ef0aca 0xb640b88031061e 0x338002)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761401),(1,1008890437291130933),(2,1253428),(4,1585389679212765264),(5,2040039),(6,812181757523868741917710131205),(7,4612231007312170704921),(10,626458415411316960887299031185),(11,7708226862721671687971905223581749),(12,1139533859147661365),(13,14020088505352818434077),(14,871594417076403652994768568345),(15,1843324),(16,2535600808243164929947365259051032),(17,15237433991081509568543),(18,1697904891965546503),(19,762607636235218156049880293382),(20,37783396411919996863897625),(21,68726389399605),(22,4650206324042094276372719279944997368559476761),(24,4665484107932231362895353690169489),(25,497707210015742002848429187125),(26,7708187206328010842273338601472046),(28,1657393388859236400),(29,12282028084),(31,8523301086194899755143),(37,1153045212014190644),(38,636361935541137065948688294021),(42,37783396411919997132333081),(43,623989486434834539822177001524),(44,7564070381167729320071),(50,207267606536289),(56,4464634509785181659143),(58,1387177408666705956),(64,123707407458461),(67,62870636590030026458628232),(69,1153058959533727916),(82,67101249760377172659413044),(83,1033125766064871882756),(84,732877127905642395733913124872),(86,37783211944479260103925785),(87,81922609283100),(89,767549120633582428291965689874),(91,1540284404982276118),(92,11437373171306787676191),(100,12684861492),(104,1396163717401862163),(105,13909998009712296665143),(107,13209409044479287418887),(110,544968543952085028),(113,9334597492932877033527),(117,67102393539577285327405201),(120,1585320401323089999),(126,1153056760041029804),(128,1139494275454263349),(129,4612231007314452406301),(130,871546361242033781511045947423),(135,77380587615827536890798228),(138,7416307274094698725521),(140,309521583037369607202428583954),(142,9445746380120664449076),(143,15385147560757058314260),(145,1153048513301020862),(147,986391135013683357),(148,15101321246),(151,13577163960859129921566),(169,544965795038748703),(174,1261024939771871249),(187,1153045213624918169),(189,9445746397716004724881),(204,4612231007312170688537),(223,14020088509750529450013),(230,123160135065756),(233,1135011021691519029),(237,93096733982840337333674037),(245,16980222004),(246,1153024870512320665),(259,846777896022474804),(261,13577348617789298352175),(265,12685000756),(268,131402243891334),(269,8523251542751781896334),(283,11437260579116341706756),(284,12282388532),(286,56825417196149820548546612),(293,1116994424628510773),(295,12483698833),(298,12282150964),(300,283758665448914974),(306,4612231004563391676445),(309,9076626847213527859350),(313,12416639028),(317,2039860),(319,1153022671489073215),(320,77380587363608915126394932),(324,283760314716356638),(326,10330568523584068886553),(328,1396163716932059143),(333,1153024870512320669),(341,1153022670348198033),(343,16980344884),(351,3481969),(353,71333560125763488272449669),(359,1126003273486491802),(365,1540282755446136851),(368,93091900341310668878880793),(388,9445804949456949657671),(391,1040445326866243729),(396,31133160660864922755940356),(410,16980238519),(423,13909408048608418054221),(426,14020088513051010891868),(428,16980090932),(432,15237474527328594223135),(435,202317387915335),(437,8701463234296048960194611979108358),(461,1261025489527685125),(462,1153048513099817150),(471,123625283020393902612987908),(480,122610379243724),(504,1540281106178498585),(505,1824010081726464031),(509,1387177408264028205),(520,4464575984431777882137),(524,4464634500988350414856),(550,30830929165428868883472390),(551,544999329807777800),(553,4464503913093844607007),(563,4095636594410358423596),(567,1540278906014343187),(574,10330613578273650843665),(576,169881459154997),(583,9113547359708362563741),(594,229256563490852),(597,36573474423080044110192671),(610,1261055726567235591),(613,1396149973036507155),(614,15101288631),(616,12986944727638752878617),(632,4464634536726639140881),(633,139104194642079),(634,995364245313888316),(644,140753462083774),(659,216055242866692),(661,1261061223655587857),(662,463918595073040409),(663,222652312633348),(668,3547445),(680,3547417),(683,3318049),(685,100615582834820),(690,3547433),(692,217707194990636),(694,222105241501740),(695,224854020571180),(702,10330568524683177787400),(706,3547447),(707,1396172513025105942),(709,9445588750285617176721),(712,4464634527379851083784),(715,3252551),(718,3514697),(722,8389099573),(725,119996218165263984652132370),(729,111234678907652679548665902),(731,3514721),(742,9445588753035067392145),(743,3383655),(745,202318528774192),(749,15237433991081979469849),(766,1950106471098654749),(769,4464548944140570927126),(770,61961211796407634201468934),(785,2140070034721686568964),(794,871594417076403652993359224852),(795,7674534665130284777605),(796,3383639),(799,3416445),(802,202318529019952),(803,1396149973036736534),(805,140754468831452),(812,9445746376822800769177),(817,544965795038658580),(823,25233924149),(824,10805780576),(834,846777896760828064),(840,11363716799950899028004),(847,16845750444),(857,1108016364915245215),(862,1396146124611698710),(868,123707340333209),(873,927853684095951003),(877,12685000861),(883,224306882363473),(888,101167352135846),(895,1179697),(902,13909236883231651323929),(909,62871559003799854209179781),(915,846777897297772704),(928,1657384043010195473),(935,7010609527006505984145),(946,25233956985),(950,1153052361591603359),(955,554009278781251606),(967,1396163716931960851),(972,2039991),(976,123709689569425),(979,3320765255821304053764),(985,11437373172956055117849),(988,1008928926910218396),(989,1333122118241878024),(991,15237433991081509568537),(993,1333105625097601049),(999,162730942308357),(1000,26575585329),(1003,16980361399),(1005,140754267390135),(1009,36574286079797845108662292),(1015,283760314582097950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x11dc127837d0e35 0x1acc0758465024e 0x12dc1a586d30812 0xb3a01bc17105b2) (w 0x93c0a486db09c6 0x5c40438085044e 0x75422c82c2807b 0x1b6c0938471026a)) (q (w 0x1acc075821d08ca 0xd2c36980370812 0x19c01e837d0732 0xcc077800700be) (w 0x1884018803f061e 0x740b48607005a 0x66430b861102e2 0xb6400c862d001e))) (q (q (w 0x187c25b80030c16 0x15442f284a30c4e 0x16dc2ce85ef0aca 0x19bc2f582bf0bda) (w 0x13ca001c0010c4a 0x1164232864b0012 0x13c43a084770c2e 0x189c30386ff071e)) (q (w 0xafc2f685b70946 0x4312866f0bd6 0x43c30840098a26 0x12cc3318027012e) (w 0xb1c16d86290166 0xfb40a980b90b0e 0x14e431380d508a6 0x8bc14885e30c72)))) (q (q (q (w 0x19bc2f785850006 0x6628980010c4a 0x43a00ec0d301c5 0x54086824f091e) (w 0x144c15e82ab0536 0x184200ac2df030e 0x7431080150bfa 0x240c380190c2e)) (q (w 0x17bc001862d0a26 0x2600086250cde 0x189c00480650cdd 0x4142748366802b) (w 0x165c37380dd063a 0x15a42b780b30042 0x161c25582db075a 0x54c05c8103016e))) (q (q (w 0x178c31c80d507da 0x17ac15f85ed0b6e 0x14e41fd85850522 0x66117866f0bde) (w 0x19bc2f582bf0071 0xa440538118803b 0x19bc2f78585045e 0x4bc0dc86908043)) (q (w 0x7401080d10f1e 0x128c1c4800d0416 0x16742f785390b0a 0x19bc2f582bf0bda) (w 0xc07f80090032 0x3600086250c4e 0x1f3c3f780d10c45 0x198c06e80750382))))) (q (q (q (q (w 0x14e41fd85650b0a 0x654117866f0bde 0x45200ec0010c4a 0x25c14486470176) (w 0x87c0ca866301ba 0x16140068621003a 0x19bc2f7853907f6 0x6430b8015045e)) (q (w 0x189c00180ff0012 0x1e9a006c0010c4a 0x4404e845d09ae 0x6c13280f109de) (w 0x3415083d1023e 0x18fc25186270012 0xa442f685b70bca 0x17bc2c28003045e))) (q (q (w 0x2600086250cde 0x1d3c36d80770435 0x185c12c8283049e 0x68c316800f07f6) (w 0x40430386110342 0xb1c30186bd0c52 0x1ecc066841108fa 0x8bc004860b0496)) (q (w 0x154429c800304ae 0x12fc33785ef0b0a 0xe00086270c4a 0x2620481250149) (w 0xaba006c0030009 0x1f5c19a81eb0782 0x11b2007c62d0006 0xf8c11384f3073a)))) (q (q (q (w 0xa0417f87b9039a 0x134430b82df02f2 0x7ac1578359078e 0x187c23e86070a26) (w 0x189c312862d001e 0x16dc2f785510006 0x3430584c90bda 0x32401a400f8002)) (q (w 0x460fa8685052a 0x25c05781650c69 0x81c0648056802b 0x1c9a00cc27309ce) (w 0x185c0bc80110426 0x70c10e80530052 0x5400c818d0382 0x2ec0d0852b0c0e))) (q (q (w 0x954139803b04d2 0x154425b823905b2 0x179431f85ef0aca 0x127c26485ed0b6e) (w 0xc006860b001e 0x4600086250c4e 0x5624f80ad00a9 0x121c20a845d06a9)) (q (w 0x97c024836b0632 0x1eec29687bf0f1e 0x16142f681a901ae 0x179431f85ef0aca) (w 0x18e406680b70b9e 0x1e3a00cc4c90bc6 0x131420c836b0376 0x17bc2a885850bda)))))) (q (q (q (q (q (w 0x6e066849f0992 0x241f586050695 0x2a404b82db08de 0x2dc0d381bb0afa) (w 0xc3c3088639019a 0x17ac15f80390c42 0x185c00185e30aca 0x3c00c8629002a)) (q (w 0x4430f847d0c0e 0x182c26485ef0aa2 0x189c0008625001a 0x1efc20b85d2803b) (w 0x17ac15f85e3003a 0x4430f801b0992 0x189c006860b001e 0x6c0b280010c4a))) (q (q (w 0x182c00086270c4a 0x4430f800f001a 0x1b9c22683ae8037 0x1242e98381070e) (w 0x6c0e387c300e2 0x17ac15f85650032 0x18e406680b7093e 0x4430f800f0bc6)) (q (w 0x3430584c90bde 0x6631380010c4a 0x98412f823504b1 0x8dc09784a48037) (w 0x17941c485910026 0x161424f85eb057e 0x1a009c4c90bde 0xd2c0378059047a)))) (q (q (q (w 0x4c310830f009a 0x32400482ff05f2 0x106404b81650c22 0x6e40de86290afa) (w 0x87c111801b0352 0xb7c0bc8019043a 0x11f430380150c2e 0x127c008861f019a)) (q (w 0x17bc2c28551001e 0xc006860b0992 0xe00086250c4e 0x1ac31b4007803e) (w 0x156c1bb82190696 0x22c28387a101d2 0x78c34f822b04d6 0xbf4180865903a6))) (q (q (w 0x133413a86c905b2 0x187c25b86710a32 0x1c27380030826 0x1f3c08c40098c16) (w 0xd341f982db0a5e 0x15b42c386290246 0x54c05c80d5058e 0x1614148856508a6)) (q (w 0x14e411783fb0a32 0x1d942f785e30c72 0xc0008625000e 0x11dc1be8176801b) (w 0x185c16f876d08ca 0x182c0048519001a 0x1c3b285eb057e 0x135427a40098006))))) (q (q (q (q (w 0x146400387db0852 0xa542e6400f8006 0x14643ed800f09c6 0x5a007c2d90006) (w 0xec41a58485069a 0x3c1f28401075a 0x5743088607030a 0x154406383f1051a)) (q (w 0x179431f85ef0aca 0x17ac15f85e30c72 0x431280070eca 0x1912008c003099a) (w 0x185c009c76d08ca 0x187c28c82d90022 0x1c3b285eb057e 0x185a00ac0090006))) (q (q (w 0x3412586110102 0x3fc00a825705c2 0x17bc29c84bf0012 0x2600180070eca) (w 0x372006c2d90b15 0x1af417f81b9052a 0x87422980d5058e 0x7b414a85a4802b)) (q (w 0x3430f80150c2e 0x1c3b285ef0b0a 0x62c10e80010c4a 0xc00485190dfe) (w 0x44094800e801b 0xc00486ff0316 0x1eca007c00d0c16 0x3c30f824b04fe)))) (q (q (q (w 0x62c28c800d0c16 0x12fc004821d0dfe 0x1c3b285ef0b0a 0x2600086250006) (w 0x1600480050c15 0x181c37f804f089d 0x9cc378804b0342 0xc30f82390a32)) (q (w 0x140048007093e 0x1243e7857c801b 0x113c012852e801f 0xf9407e40118f1e) (w 0x188c31482db0966 0x1d942f186390352 0x1894003800d0a32 0x47400880030002))) (q (q (w 0x574164856d0c0e 0x242c2849f0596 0x340078519019a 0x17bc2a88565000a) (w 0x189400180070eca 0x4a008c2c70002 0x14643b285eb057e 0xc22009c003000e)) (q (w 0x8c1d886290342 0x119428483e506c2 0x185c008845f08e6 0x178c31c82c70026) (w 0x3343b285eb057e 0x1c002800d0a32 0x4600180010c4a 0x117c0d485d50b65))))))) (q (q (q (q (w 0xd9401785270392 0x176c265823704c2 0x178c00780110e1a 0x17bc2b285510b0a) (w 0x1c3b285eb057e 0x4312800d019a 0x2642d5400f800a 0xb240ac87e30fa2)) (q (w 0x5ec1e381be8023 0x4430b8259080a 0xb1c17f80c90c22 0x18fc2f78551093e) (w 0x146400487650bca 0x62c111821f043a 0x14006800f0dfe 0xc0008625000e))) (q (q (w 0x27c1f9816a8013 0x15b42be834f0aae 0x1241cd81a908ce 0x1ddc1308365046a) (w 0x1c342ed825d046e 0x87c11282230012 0x1400680cd001e 0x16142f1849f0826)) (q (w 0x1c3b285ef0aa2 0x600086250006 0x18a430f802b0c59 0x18a424081da8007) (w 0x187c28784db0016 0x2c00140058f32 0x43158799000a 0x4315400384f6)))) (w 0x6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h42 h44 h52 h56 h59 h63 h64 h96 h106 h108 h114 h122 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1142 21),(R u127 Z2416 127),Z3897⟩,⟨(R Z352 u69 69),(R Z1444 u84 84),(R u57 Z2918 57),(R Z352 u69 69)⟩,⟨Z566,(R u96 Z1657 96),(R u127 Z3247 127),Z566⟩,⟨(R u96 Z815 96),(R u56 Z2019 56),Z3577,(R u96 Z815 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1192 56),(R Z2459 u64 64),(R (R Z4103 u42 42) u106 106)⟩,⟨Z471,Z1519,(R u57 (R u50 Z2948 50) 57),Z471⟩,⟨Z645,Z1797,(R u96 Z3309 96),Z645⟩,⟨Z936,(R u57 Z2076 57),Z3663,Z936⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R (R Z2616 u52 52) u59 59),Z141⟩,⟨Z516,Z1544,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z516⟩,⟨Z734,(R u37 Z1879 37),Z3415,Z734⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z2304 101),Z3763,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨Z182,(R (R Z1366 u28 28) u59 59),Z2799,Z182⟩,⟨Z542,(R u127 Z1592 127),(R u127 (R u121 Z3143 121) 127),Z542⟩,⟨Z786,(R u101 Z1941 101),Z3510,Z786⟩,⟨(R u85 Z1103 85),Z2375,Z3854,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),(R u127 Z2424 127),Z3915⟩,⟨Z403,(R u21 Z1456 21),(R u57 Z2926 57),Z403⟩,⟨(R (R Z590 u28 28) u44 44),(R u50 Z1728 50),(R u127 Z3261 127),(R (R Z590 u28 28) u44 44)⟩,⟨(R u96 Z822 96),(R u56 Z2028 56),Z3602,(R u96 Z822 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1222 96),(R Z2484 u108 108),(R (R Z4117 u42 42) u106 106)⟩,⟨(R Z484 u42 42),(R u96 Z1527 96),(R u57 (R u50 Z2955 50) 57),(R Z484 u42 42)⟩,⟨(R Z668 u69 69),Z1808,Z3321,(R Z668 u69 69)⟩,⟨(R u20 Z945 20),Z2170,Z3670,(R u20 Z945 20)⟩⟩,⟨⟨(R u20 Z155 20),(R Z1311 u28 28),Z2630,(R u20 Z155 20)⟩,⟨Z520,Z1565,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z520⟩,⟨Z761,(R u101 Z1895 101),Z3432,Z761⟩,⟨(R u21 Z1044 21),Z2332,Z3778,(R u21 Z1044 21)⟩⟩,⟨⟨Z285,Z1389,(R u127 Z2849 127),Z285⟩,⟨Z546,(R u127 Z1598 127),Z3178,Z546⟩,⟨Z795,(R u37 Z1972 37),Z3521,Z795⟩,⟨(R u85 Z1108 85),Z2386,Z3861,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),Z2430,(R (R Z3950 u42 42) u106 106)⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),(R u121 Z2937 121),(R u1 Z408 1)⟩,⟨Z602,Z1765,(R u127 Z3293 127),Z602⟩,⟨(R u50 (R u20 Z896 20) 50),Z2042,Z3632,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),Z2488,Z4165⟩,⟨Z496,Z1536,(R u121 Z3029 121),Z496⟩,⟨Z694,Z1818,Z3327,Z694⟩,⟨Z980,(R (R Z2195 u44 44) u59 59),Z3745,Z980⟩⟩,⟨⟨(R u20 Z160 20),(R Z1337 u122 122),Z2646,(R u20 Z160 20)⟩,⟨Z528,(R u96 Z1582 96),(R (R Z3101 u108 108) u122 122),Z528⟩,⟨Z773,(R u37 Z1908 37),Z3439,Z773⟩,⟨(R u85 Z1062 85),Z2345,Z3789,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1393,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z296 u69 69)⟩,⟨Z551,(R u96 Z1641 96),(R Z3182 u64 64),Z551⟩,⟨(R u96 Z806 96),(R u101 Z1988 101),Z3540,(R u96 Z806 96)⟩,⟨(R u85 Z1112 85),Z2395,Z3866,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1171 85),Z2450,Z3978⟩,⟨Z460,Z1507,(R u121 Z2941 121),Z460⟩,⟨(R Z615 u108 108),Z1782,(R u127 (R u96 Z3300 96) 127),(R Z615 u108 108)⟩,⟨(R u50 Z901 50),Z2050,Z3651,(R u50 Z901 50)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1265 121),(R (R u50 Z2563 50) u52 52),(R u65 Z126 65)⟩,⟨(R Z507 u106 106),(R u96 Z1540 96),(R u121 Z3039 121),(R Z507 u106 106)⟩,⟨Z721,(R (R Z1843 u44 44) u52 52),Z3339,Z721⟩,⟨(R u20 Z990 20),(R Z2220 u108 108),Z3759,(R u20 Z990 20)⟩⟩,⟨⟨Z174,Z1353,Z2753,Z174⟩,⟨Z533,(R u127 (R u96 Z1586 96) 127),(R u57 Z3112 57),Z533⟩,⟨Z778,(R u101 Z1935 101),Z3501,Z778⟩,⟨(R u21 Z1078 21),Z2365,Z3825,(R u21 Z1078 21)⟩⟩,⟨⟨Z335,(R u96 Z1432 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z335⟩,⟨Z557,(R u96 Z1653 96),(R Z3206 u122 122),Z557⟩,⟨(R u96 Z811 96),(R u101 Z2000 101),Z3568,(R u96 Z811 96)⟩,⟨(R u21 Z1131 21),Z2412,Z3876,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1143 21),Z2417,Z3901⟩,⟨Z400,Z1447,(R u57 Z2923 57),Z400⟩,⟨(R Z586 u28 28),(R u96 Z1658 96),(R u127 Z3258 127),(R Z586 u28 28)⟩,⟨(R u96 Z817 96),Z2022,Z3578,(R u96 Z817 96)⟩⟩,⟨⟨Z88,(R u56 (R u20 Z1195 20) 56),(R (R Z2460 u44 44) u64 64),Z4105⟩,⟨Z473,Z1520,(R u57 Z2950 57),Z473⟩,⟨Z647,Z1799,Z3317,Z647⟩,⟨(R u20 Z941 20),(R u57 Z2080 57),Z3665,(R u20 Z941 20)⟩⟩,⟨⟨(R u20 Z147 20),Z1288,(R (R Z2618 u52 52) u59 59),(R u20 Z147 20)⟩,⟨Z517,Z1546,(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z517⟩,⟨Z743,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3417,Z743⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z2311 101),Z3764,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨Z185,Z1381,(R (R (R Z2802 u114 114) u117 117) u120 120),Z185⟩,⟨Z543,(R u127 Z1595 127),(R u127 (R u121 Z3144 121) 127),Z543⟩,⟨Z788,(R u37 Z1959 37),Z3512,Z788⟩,⟨(R u85 Z1104 85),(R Z2377 u106 106),Z3858,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1157 85),(R u127 Z2425 127),(R (R Z3929 u42 42) u106 106)⟩,⟨Z404,(R u21 Z1467 21),(R u57 Z2927 57),Z404⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1734 u33 33) u42 42),(R u127 Z3262 127),(R (R Z591 u28 28) u44 44)⟩,⟨(R u96 Z823 96),Z2029,Z3604,(R u96 Z823 96)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1231 u84 84) u120 120),Z2485,(R (R Z4121 u42 42) u106 106)⟩,⟨Z486,(R u96 Z1529 96),(R u127 (R u121 Z3026 121) 127),Z486⟩,⟨(R Z669 u69 69),Z1811,Z3322,(R Z669 u69 69)⟩,⟨(R u20 Z946 20),(R (R Z2191 u44 44) u59 59),Z3716,(R u20 Z946 20)⟩⟩,⟨⟨Z156,(R Z1312 u28 28),Z2639,Z156⟩,⟨Z521,Z1570,(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),Z521⟩,⟨Z763,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3433,Z763⟩,⟨(R u21 Z1050 21),Z2333,Z3780,(R u21 Z1050 21)⟩⟩,⟨⟨Z286,Z1390,(R u127 Z2850 127),Z286⟩,⟨Z547,(R u127 Z1599 127),(R Z3179 u64 64),Z547⟩,⟨(R Z801 u32 32),(R u101 Z1985 101),Z3522,(R Z801 u32 32)⟩,⟨(R u85 Z1109 85),Z2387,Z3862,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1167 85),Z2435,Z3958⟩,⟨(R u65 Z434 65),Z1496,(R u121 Z2938 121),(R u65 Z434 65)⟩,⟨Z612,Z1770,(R u127 (R u96 Z3294 96) 127),Z612⟩,⟨(R u20 Z897 20),Z2044,Z3635,(R u20 Z897 20)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R u57 (R u50 Z2490 50) 57),(R u65 Z117 65)⟩,⟨Z497,(R u96 Z1537 96),(R u127 (R u121 Z3036 121) 127),Z497⟩,⟨Z697,Z1819,Z3328,Z697⟩,⟨Z982,(R Z2217 u108 108),Z3746,Z982⟩⟩,⟨⟨(R u20 Z161 20),(R Z1338 u122 122),Z2681,(R u20 Z161 20)⟩,⟨Z529,(R u127 (R u96 Z1583 96) 127),(R (R Z3102 u108 108) u122 122),Z529⟩,⟨Z774,(R u37 Z1910 37),Z3446,Z774⟩,⟨(R u85 Z1066 85),(R Z2354 u42 42),Z3792,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1421 96),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z298 u69 69)⟩,⟨Z554,(R u96 Z1645 96),Z3183,Z554⟩,⟨Z808,(R u101 Z1996 101),Z3563,Z808⟩,⟨Z1128,Z2400,Z3868,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1180,(R (R Z2456 u44 44) u64 64),Z4034⟩,⟨Z462,Z1510,(R u121 Z2942 121),Z462⟩,⟨(R Z616 u108 108),Z1785,Z3302,(R Z616 u108 108)⟩,⟨(R u50 Z903 50),Z2052,Z3656,(R u50 Z903 50)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R (R u50 Z2565 50) u52 52),(R u65 Z128 65)⟩,⟨Z512,(R u96 Z1541 96),(R u121 Z3040 121),Z512⟩,⟨Z723,(R (R Z1844 u44 44) u52 52),Z3341,Z723⟩,⟨(R u20 Z992 20),(R Z2221 u108 108),Z3760,(R u20 Z992 20)⟩⟩,⟨⟨Z176,(R (R Z1363 u28 28) u59 59),(R u56 (R u50 Z2764 50) 56),Z176⟩,⟨Z534,(R u96 Z1587 96),(R u127 (R u121 Z3132 121) 127),Z534⟩,⟨Z781,(R u101 Z1936 101),Z3506,Z781⟩,⟨(R u21 Z1081 21),Z2369,Z3828,(R u21 Z1081 21)⟩⟩,⟨⟨Z344,(R u96 Z1433 96),(R u57 Z2915 57),Z344⟩,⟨Z558,(R u96 Z1654 96),(R Z3207 u122 122),Z558⟩,⟨Z812,Z2009,Z3569,Z812⟩,⟨(R u21 Z1133 21),Z2413,Z3879,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R u127 Z2418 127),Z3902⟩,⟨Z401,(R u21 Z1449 21),(R u57 Z2924 57),Z401⟩,⟨(R (R Z588 u28 28) u44 44),Z1712,(R u127 Z3259 127),(R (R Z588 u28 28) u44 44)⟩,⟨(R u96 Z819 96),(R u56 Z2023 56),Z3579,(R u96 Z819 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u56 (R u20 Z1201 20) 56),(R (R Z2461 u44 44) u64 64),(R (R Z4114 u42 42) u106 106)⟩,⟨Z476,(R Z1521 u32 32),(R u57 (R u50 Z2951 50) 57),Z476⟩,⟨Z648,Z1800,Z3318,Z648⟩,⟨(R u20 Z943 20),(R u121 Z2102 121),Z3666,(R u20 Z943 20)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1309 u28 28),(R (R Z2619 u52 52) u59 59),(R u20 Z149 20)⟩,⟨Z518,Z1551,(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z518⟩,⟨Z755,(R u101 Z1889 101),Z3424,Z755⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z2317 101),Z3775,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z1384,Z2806,(R Z190 u84 84)⟩,⟨Z544,Z1596,(R u121 Z3150 121),Z544⟩,⟨Z790,(R u37 Z1969 37),Z3515,Z790⟩,⟨(R u85 Z1106 85),Z2382,Z3859,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1158 85),(R u127 Z2427 127),Z3940⟩,⟨Z405,(R u85 Z1475 85),(R u57 Z2928 57),Z405⟩,⟨Z594,Z1751,(R u127 Z3263 127),Z594⟩,⟨Z883,(R u56 Z2030 56),Z3610,Z883⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R Z2486 u108 108),(R (R Z4122 u42 42) u106 106)⟩,⟨Z488,(R u96 Z1530 96),(R u121 Z3027 121),Z488⟩,⟨(R Z670 u69 69),(R Z1814 u97 97),Z3323,(R Z670 u69 69)⟩,⟨Z956,(R (R Z2193 u44 44) u59 59),Z3721,Z956⟩⟩,⟨⟨(R u20 Z157 20),(R Z1314 u28 28),Z2641,(R u20 Z157 20)⟩,⟨Z522,(R (R Z1577 u32 32) u63 63),Z3096,Z522⟩,⟨Z771,Z1905,Z3436,Z771⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2343,Z3783,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z287,Z1391,(R (R Z2855 u117 117) u120 120),Z287⟩,⟨Z548,(R u96 Z1634 96),(R Z3180 u64 64),Z548⟩,⟨Z804,(R u101 Z1986 101),Z3524,Z804⟩,⟨(R u85 Z1110 85),Z2389,Z3863,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1168 85),Z2439,Z3965⟩,⟨Z455,Z1500,(R u121 Z2939 121),Z455⟩,⟨(R Z613 u108 108),Z1773,(R u127 Z3296 127),(R Z613 u108 108)⟩,⟨(R u50 (R u20 Z898 20) 50),Z2046,Z3641,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R u50 Z2560 50),(R u65 Z118 65)⟩,⟨Z499,(R u96 Z1538 96),(R u127 (R u121 Z3037 121) 127),Z499⟩,⟨Z718,Z1825,Z3331,Z718⟩,⟨(R (R Z983 u81 81) u84 84),(R Z2218 u108 108),Z3756,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨Z163,(R Z1340 u122 122),(R (R (R Z2696 u84 84) u114 114) u120 120),Z163⟩,⟨Z531,(R u96 Z1584 96),Z3105,Z531⟩,⟨Z775,(R u101 Z1933 101),Z3456,Z775⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2358,Z3820,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z331,(R u96 Z1426 96),(R u56 (R Z2882 u52 52) 56),Z331⟩,⟨Z555,(R u96 Z1647 96),(R Z3184 u64 64),Z555⟩,⟨(R u96 Z809 96),(R u101 Z1997 101),Z3564,(R u96 Z809 96)⟩,⟨Z1129,Z2409,Z3874,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1182,(R Z2457 u44 44),(R (R Z4039 u42 42) u106 106)⟩,⟨Z465,Z1517,(R u121 Z2944 121),Z465⟩,⟨(R Z617 u108 108),(R Z1788 u33 33),(R u96 Z3303 96),(R Z617 u108 108)⟩,⟨Z926,(R Z2058 u120 120),Z3658,Z926⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R (R u50 Z2567 50) u52 52),(R u65 Z130 65)⟩,⟨Z513,(R u96 Z1542 96),(R u121 Z3041 121),Z513⟩,⟨Z730,(R Z1866 u108 108),Z3351,Z730⟩,⟨(R u20 Z995 20),Z2222,Z3761,(R u20 Z995 20)⟩⟩,⟨⟨Z178,(R (R Z1364 u28 28) u59 59),(R u56 Z2767 56),Z178⟩,⟨Z539,(R u127 (R u96 Z1588 96) 127),(R u121 Z3137 121),Z539⟩,⟨Z782,(R u101 Z1939 101),Z3508,Z782⟩,⟨(R u21 Z1083 21),Z2370,Z3829,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z348 u69 69),Z1436,(R u57 Z2916 57),(R Z348 u69 69)⟩,⟨Z559,(R u96 Z1655 96),(R Z3210 u122 122),Z559⟩,⟨(R u96 Z813 96),Z2011,Z3570,(R u96 Z813 96)⟩,⟨(R u21 Z1140 21),(R u127 Z2414 127),Z3881,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1154,(R u127 Z2420 127),(R (R Z3907 u42 42) u106 106)⟩,⟨Z402,(R u21 Z1452 21),(R u57 Z2925 57),Z402⟩,⟨(R (R Z589 u28 28) u44 44),(R u50 Z1724 50),(R u127 Z3260 127),(R (R Z589 u28 28) u44 44)⟩,⟨(R u96 Z820 96),(R u56 Z2025 56),Z3598,(R u96 Z820 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1216 96),(R Z2482 u108 108),(R (R Z4115 u42 42) u106 106)⟩,⟨(R Z481 u42 42),(R Z1524 u32 32),(R u57 Z2953 57),(R Z481 u42 42)⟩,⟨Z654,Z1801,Z3319,Z654⟩,⟨(R u20 Z944 20),(R u121 Z2106 121),Z3668,(R u20 Z944 20)⟩⟩,⟨⟨(R u20 Z153 20),(R Z1310 u28 28),Z2626,(R u20 Z153 20)⟩,⟨Z519,Z1553,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),Z519⟩,⟨Z756,(R u101 Z1891 101),Z3427,Z756⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2329,Z3776,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨Z284,Z1388,(R (R Z2832 u53 53) u63 63),Z284⟩,⟨Z545,(R u127 Z1597 127),Z3158,Z545⟩,⟨Z792,(R u37 Z1970 37),Z3517,Z792⟩,⟨(R u85 Z1107 85),Z2383,Z3860,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1159 85),(R u127 Z2428 127),Z3945⟩,⟨Z406,(R u85 Z1481 85),(R u121 Z2935 121),Z406⟩,⟨Z596,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u127 Z3291 127),Z596⟩,⟨(R u20 Z894 20),(R u56 Z2031 56),Z3613,(R u20 Z894 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),(R Z2487 u108 108),Z4138⟩,⟨Z491,Z1532,(R u121 Z3028 121),Z491⟩,⟨Z671,(R Z1817 u97 97),Z3325,Z671⟩,⟨(R Z962 u17 17),(R (R Z2194 u44 44) u59 59),Z3722,(R Z962 u17 17)⟩⟩,⟨⟨(R u20 Z158 20),(R Z1336 u122 122),Z2642,(R u20 Z158 20)⟩,⟨Z524,(R u96 Z1580 96),(R (R Z3099 u108 108) u122 122),Z524⟩,⟨Z772,(R u37 Z1907 37),Z3437,Z772⟩,⟨(R u85 Z1060 85),Z2344,Z3784,(R u85 Z1060 85)⟩⟩,⟨⟨Z288,Z1392,(R u56 Z2863 56),Z288⟩,⟨Z550,(R u96 Z1638 96),(R Z3181 u64 64),Z550⟩,⟨Z805,(R u101 Z1987 101),Z3525,Z805⟩,⟨(R u85 Z1111 85),Z2391,Z3864,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),Z2444,(R (R Z3970 u42 42) u106 106)⟩,⟨Z459,Z1506,(R u121 Z2940 121),Z459⟩,⟨(R Z614 u108 108),Z1774,(R u127 (R u96 Z3297 96) 127),(R Z614 u108 108)⟩,⟨(R u50 (R u20 Z899 20) 50),Z2048,Z3645,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),(R (R u50 Z2562 50) u52 52),(R u65 Z125 65)⟩,⟨Z502,(R u96 Z1539 96),(R u127 (R u121 Z3038 121) 127),Z502⟩,⟨Z720,(R (R Z1842 u44 44) u52 52),Z3337,Z720⟩,⟨(R (R Z985 u81 81) u84 84),(R Z2219 u108 108),Z3758,(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨Z172,Z1341,(R (R (R Z2699 u84 84) u114 114) u120 120),Z172⟩,⟨Z532,(R u96 Z1585 96),(R u57 Z3111 57),Z532⟩,⟨Z777,(R u101 Z1934 101),Z3473,Z777⟩,⟨Z1076,Z2359,Z3823,Z1076⟩⟩,⟨⟨Z334,(R u96 Z1427 96),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z334⟩,⟨Z556,(R u96 Z1650 96),(R Z3205 u122 122),Z556⟩,⟨Z810,(R u101 Z1998 101),Z3566,Z810⟩,⟨(R u21 Z1130 21),(R u127 Z2411 127),Z3875,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 (R u20 Z1189 20) 56),(R (R Z2458 u44 44) u64 64),(R (R Z4054 u42 42) u106 106)⟩,⟨Z470,Z1518,(R u57 Z2947 57),Z470⟩,⟨(R Z644 u5 5),(R Z1791 u33 33),(R u96 Z3306 96),(R Z644 u5 5)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R Z2060 u120 120),Z3661,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨Z139,(R u121 Z1274 121),Z2594,Z139⟩,⟨Z515,Z1543,Z3052,Z515⟩,⟨Z731,(R Z1870 u108 108),Z3412,Z731⟩,⟨(R u20 Z1001 20),(R u37 Z2296 37),Z3762,(R u20 Z1001 20)⟩⟩,⟨⟨Z180,(R (R Z1365 u28 28) u59 59),(R u56 Z2768 56),Z180⟩,⟨Z541,(R u127 (R u96 Z1589 96) 127),(R u121 Z3138 121),Z541⟩,⟨Z784,(R u101 Z1940 101),Z3509,Z784⟩,⟨(R u21 Z1085 21),Z2371,Z3830,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u96 Z1439 96),(R u57 Z2917 57),(R Z349 u69 69)⟩,⟨Z565,(R u96 Z1656 96),(R u127 Z3246 127),Z565⟩,⟨Z814,Z2016,Z3572,Z814⟩,⟨(R u21 Z1141 21),Z2415,Z3896,(R u21 Z1141 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
