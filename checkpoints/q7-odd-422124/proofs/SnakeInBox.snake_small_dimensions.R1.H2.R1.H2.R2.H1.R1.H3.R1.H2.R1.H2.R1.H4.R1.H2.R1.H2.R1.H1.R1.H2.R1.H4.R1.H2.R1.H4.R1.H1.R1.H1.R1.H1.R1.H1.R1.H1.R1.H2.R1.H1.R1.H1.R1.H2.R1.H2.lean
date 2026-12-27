import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 100065222246416) (lf 548869) (lf 548869)) (lf 417827) (lf 647245) (lf 1007715)) (node (node (lf 110510650499205) (lf 12080930868) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 123709085556881) (lf 68727731888189)) (node (node (lf 117110136316053) (lf 1597547) (lf 117110136316053) (lf 117110136316053)) (lf 9076653869361651826838) (lf 139103053766869) (lf 3178789)) (node (lf 120409073885339) (lf 21475344444) (lf 13208400242012121219142) (lf 3293533))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 94569074278532) (lf 5436448837) (lf 1728691)) (node (node (lf 96217938927759) (lf 1335396) (lf 96217938927759) (lf 96217938927759)) (lf 11879694480) (lf 121510330785989) (lf 17249034431)) (node (node (lf 47830836371475) (lf 15034122336) (lf 47830836371475) (lf 47830836371475)) (lf 12685107379) (lf 53332690034775) (lf 3375413)) (node (lf 103914386137229) (lf 112713432342661) (lf 9076870067985174806694) (lf 3457381))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 2617548809) (lf 1695823) (lf 16712130791)) (node (node (lf 3422724115) (lf 123157382692916) (lf 3422724115) (lf 3422724115)) (lf 33538661720085) (lf 122609976533143) (lf 141304157634784)) (node (node (lf 100615985488019) (lf 15033262176) (lf 100615985488019) (lf 100615985488019)) (lf 8389107757) (lf 122610245099679) (lf 3408193)) (node (lf 105014032031887) (lf 127008023060679) (lf 7315693645) (lf 3441009))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 16040714383) (lf 136905775456441)) (node (node (lf 29139004497941) (lf 136351656640566) (lf 29139004497941) (lf 29139004497941)) (lf 34638307581975) (lf 16846151899) (lf 3178761)) (node (node (lf 84122774184073) (lf 16913358972) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 140752589668572) (lf 3490121)) (node (lf 253977) (lf 1477224663142154308) (lf 1076488969238724782) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 14228258832) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 900803498022609030) (lf 1597475) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702695) (lf 1008921229322158224) (lf 14020088513050675216444)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (lf 136901614297241) (lf 139103322218709) (lf 3375401)) (node (lf 981886983952629915) (lf 680003) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 9463472261) (lf 109961363914776) (lf 9463472261) (lf 9463472261)) (lf 3691307015) (lf 7315497029) (lf 8121131061)) (node (node (lf 113811198828687) (lf 1335403) (lf 113811198828687) (lf 113811198828687)) (lf 3959857203) (lf 117112082825364) (lf 16846151871)) (node (node (lf 47832447049751) (lf 1925332) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 52232641437727) (lf 3522869)) (node (lf 990878240020267148) (lf 1630279) (lf 16644907208) (lf 3408231))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 19864535048) (lf 6375989319) (lf 2023639)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 11363716796102272647188) (lf 1108003719927611542) (lf 3227907)) (node (node (lf 118208171532423) (lf 15435874404) (lf 118208171532423) (lf 118208171532423)) (lf 68723570745373) (lf 14967038111) (lf 3547567)) (node (lf 122606218043535) (lf 118211393151111) (lf 68726792429645) (lf 3539313))) (node (node (node (lf 1140924421) (lf 13087522846) (lf 1140924421) (lf 1140924421)) (lf 7315234853) (lf 5436465225) (lf 140754200477880)) (node (node (lf 10182836931262867980292) (lf 1736771) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11437512780695877238806) (lf 9224371956933029675162) (lf 3277077)) (node (lf 828746454143238280) (lf 4228309023) (lf 1859683) (lf 3244363)) (node (lf 794655) (lf 1477224663142137864) (lf 202317522370640) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 6778363941) (lf 1925325) (lf 2023651)) (node (node (lf 112709673787525) (lf 13423108168) (lf 112709673787525) (lf 112709673787525)) (lf 12819226791) (lf 5839151123) (lf 141304224522429)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 136351858475160) (lf 139103322218653) (lf 3506473)) (node (lf 51129237069845) (lf 1728707) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 10000375941) (lf 10201366552) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 15906513101) (lf 2023543)) (node (node (lf 114910844559501) (lf 16912449571) (lf 114910844559501) (lf 114910844559501)) (lf 12282405043) (lf 47834326425623) (lf 1153058960070918334)) (node (node (lf 100615582834835) (lf 14362116182) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3506487)) (node (lf 1302559) (lf 56629748359175) (lf 876643) (lf 3539303))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 14966989007) (lf 16577650871)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 103916265447573) (lf 6376104027) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 16912449636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021021) (lf 6510338141) (lf 3342661)) (node (lf 999886538786652302) (lf 7896134315035445444742) (lf 1957999) (lf 3473779))) (node (node (node (lf 1677860873) (lf 123155906297886) (lf 1677860873) (lf 1677860873)) (lf 11879686285) (lf 6510223433) (lf 8389615675)) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 68725987057741) (lf 3408153)) (node (lf 101165338640520) (lf 12819325111) (lf 59930162520101) (lf 3359063)) (node (lf 794653) (lf 128106595147913) (lf 1007733) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 1794243) (lf 2056403)) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 14295916691) (lf 1139548160517701820)) (node (node (lf 30238247673863) (lf 15772221512) (lf 30238247673863) (lf 30238247673863)) (lf 4228341811) (lf 139103053652125) (lf 3244331)) (node (lf 103914386186389) (lf 55530236715013) (lf 9076870068535266394278) (lf 3342691))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 15906611405) (lf 7986798679)) (node (node (lf 936845489248256136) (lf 13087703092) (lf 936845489248256136) (lf 936845489248256136)) (lf 12282388627) (lf 12618104419007622332438) (lf 17249050873)) (node (node (lf 118208171548823) (lf 136353804124246) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860085) (lf 15101321423) (lf 3277117)) (node (lf 52231030431771) (lf 98531217785703672605851654) (lf 1925347) (lf 3309935))) (node (node (node (lf 11208417415) (lf 15771861020) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 16040714439) (lf 206716307161204)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 14967087323) (lf 3482023)) (node (node (lf 1677910037) (lf 138553901154406) (lf 1677910037) (lf 1677910037)) (lf 139100905906333) (lf 123710025212113) (lf 3375433)) (node (lf 8191210140077751713934) (lf 44535120453701) (lf 16040911055) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 15771877406) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 114912858284177) (lf 2056411)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 7010591510958326464662) (lf 12839492372788972978204) (lf 3293467)) (node (lf 102815008792731) (lf 12819292319) (lf 13134604253569890156580) (lf 3539287)) (node (lf 10625756948515482959888) (lf 8560226109437932765320) (lf 1007735) (lf 85771570872336))))) (node (node (node (node (node (lf 548883) (lf 9664225296) (lf 548883) (lf 548883)) (lf 811043) (lf 876621) (lf 1007699)) (node (node (lf 110511187370117) (lf 12214255651) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 123709085524113) (lf 68726792364093)) (node (node (lf 99516339626117) (lf 1925315) (lf 99516339626117) (lf 99516339626117)) (lf 9076653868811560468630) (lf 121510733455517) (lf 3227941)) (node (lf 120407194820755) (lf 1597507) (lf 13208400242012121219110) (lf 3342685))) (node (node (node (lf 2483200005) (lf 100065759117336) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 6241787981) (lf 1126035161941164210)) (node (node (lf 113810124972175) (lf 15435874339) (lf 113810124972175) (lf 113810124972175)) (lf 11879678096) (lf 121510330671253) (lf 17249001711)) (node (node (lf 47832446984211) (lf 1736804) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 53332690001999) (lf 3391797)) (node (lf 121506572181645) (lf 117111478853765) (lf 136904835915977) (lf 3506533))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (lf 19864535076) (lf 5436465223) (lf 16712130775)) (node (node (lf 5570207763) (lf 12080414772) (lf 5570207763) (lf 5570207763)) (lf 11363464594523139899412) (lf 1108007568553951430) (lf 3162371)) (node (node (lf 118208171532435) (lf 15772418144) (lf 118208171532435) (lf 118208171532435)) (lf 8389107741) (lf 14967070879) (lf 3440961)) (node (lf 122606218076303) (lf 118210990497927) (lf 7315693613) (lf 3457393))) (node (node (node (lf 1677795335) (lf 98966650126366) (lf 1677795335) (lf 1677795335)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 141303956185273)) (node (node (lf 29138736029701) (lf 138550679928886) (lf 29138736029701) (lf 29138736029701)) (lf 11437260579116744491030) (lf 14967070875) (lf 3326217)) (node (node (lf 101715094462613) (lf 138555109113976) (lf 101715094462613) (lf 101715094462613)) (lf 4228341815) (lf 1153045214564942032) (lf 3539273)) (node (lf 6509813785) (lf 12101424440460528091144) (lf 7449976913) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 117657408552976) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 1695949) (lf 679987)) (node (node (lf 900803498022609028) (lf 1335363) (lf 900803498022609028) (lf 900803498022609028)) (lf 12819243183) (lf 1008921229187940496) (lf 14020088513050138345532)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280857) (lf 123709890928797) (lf 3408169)) (node (lf 981886983818403986) (lf 811075) (lf 135805726957799) (lf 3375457))) (node (node (node (lf 10000343173) (lf 14228324376) (lf 10000343173) (lf 10000343173)) (lf 6912663591) (lf 7315628109) (lf 8389566565)) (node (node (lf 927837190414786694) (lf 1925283) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 990909030104334484) (lf 16040845503)) (node (node (lf 47832446984199) (lf 16644735096) (lf 47832446984199) (lf 47832446984199)) (lf 16845889723) (lf 12913153249393756454942) (lf 3359031)) (node (lf 990895282651873428) (lf 47834058006599) (lf 1925227) (lf 3424615))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 19864518664) (lf 7449731143) (lf 2023607)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 11363716799950764670996) (lf 1108007568553853078) (lf 3252619)) (node (node (lf 118209782210711) (lf 876644) (lf 118209782210711) (lf 118209782210711)) (lf 95509714816837451367415836) (lf 14966972575) (lf 3178821)) (node (lf 122608365592727) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3359091))) (node (node (node (lf 1677795333) (lf 109961766567966) (lf 1677795333) (lf 1677795333)) (lf 7315365933) (lf 6510223439) (lf 136905708339384)) (node (node (lf 86321931657363) (lf 1736899) (lf 86321931657363) (lf 86321931657363)) (lf 11437512784544503480342) (lf 1810525) (lf 3293461)) (node (lf 84122707067016) (lf 4228243487) (lf 6913040483) (lf 3260747)) (node (lf 237593) (lf 128106595147973) (lf 24696963152) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 15771762704) (lf 1597575) (lf 1597575)) (lf 3557072901) (lf 1695939) (lf 2023635)) (node (node (lf 95118293082253) (lf 1736739) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 6107586579) (lf 1153060609606910172)) (node (node (lf 47830433718291) (lf 13422592072) (lf 47830433718291) (lf 47830433718291)) (lf 136351858458776) (lf 139103053717709) (lf 3522857)) (node (lf 6241361941) (lf 1859779) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 14832738501) (lf 8121147495)) (node (node (lf 792713258540826760) (lf 16912769148) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550840499) (lf 12618104422856248672326) (lf 1153058959534047422)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 123710025162959) (lf 3522871)) (node (lf 4228112407) (lf 56630687948871) (lf 1007723) (lf 3342701))) (node (node (node (lf 13355786375) (lf 10469802012) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 16040730831) (lf 2039929)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (lf 846777897163571364) (lf 6241869907) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 15435915366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103915996946589) (lf 6510338129) (lf 3162439)) (node (lf 999903581552459926) (lf 8486430125394151096454) (lf 7449927759) (lf 3506547))) (node (node (node (lf 4899086345) (lf 10604019742) (lf 4899086345) (lf 4899086345)) (lf 15906250925) (lf 5436416017) (lf 2072827)) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091735) (lf 68725987057693) (lf 3473689)) (node (lf 101165338624136) (lf 12819325087) (lf 59930162274341) (lf 3408215)) (node (lf 204817) (lf 128107132035269) (lf 958563) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 86871619387416) (lf 1089541) (lf 1089541)) (lf 88255274414894044026257412) (lf 1925339) (lf 2056371)) (node (node (lf 918828891648401540) (lf 15033172003) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 14698602707) (lf 1153060608667254972)) (node (node (lf 47830433718279) (lf 136352864600136) (lf 47830433718279) (lf 47830433718279)) (lf 8254906427) (lf 9298167940976811344076) (lf 3260715)) (node (lf 103914386186381) (lf 11953832472922519257092) (lf 8781695141208057757862) (lf 3375461))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 14832738445) (lf 7986798647)) (node (node (lf 936845489248239752) (lf 109963242962996) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 12618104422856248573974) (lf 17249050849)) (node (node (lf 100615582834823) (lf 138552827412566) (lf 100615582834823) (lf 100615582834823)) (lf 4094074925) (lf 123710025097375) (lf 3277119)) (node (lf 87421577519247) (lf 118211393167559) (lf 2056427) (lf 3342703))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 13893165199) (lf 206716307161204)) (node (node (lf 1220629) (lf 12214632502) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 16846135515) (lf 3514795)) (node (node (lf 1677910025) (lf 16643981419) (lf 1677910025) (lf 1677910025)) (lf 851282596235411612) (lf 141302345474257) (lf 3408201)) (node (lf 2080612377) (lf 40136939708425) (lf 16040911023) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 136350046027806) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 123709085573265) (lf 2056379)) (node (node (lf 117108525703317) (lf 15436636262) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925158) (lf 123709890978005) (lf 3178785)) (node (lf 120407194837147) (lf 12819226783) (lf 13134604257418382180388) (lf 3178845)) (node (lf 1335331) (lf 1044945627757707400) (lf 974947) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 745551) (lf 1007667)) (node (node (lf 110511187435657) (lf 12215148598) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 1008921229322191048) (lf 14020088513050675347548)) (node (node (lf 117108525670533) (lf 16643981379) (lf 117108525670533) (lf 117108525670533)) (lf 101717107974297) (lf 139103053766813) (lf 3227943)) (node (lf 837756402579759250) (lf 565315) (lf 13208400238163494748198) (lf 3211615))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 3691372583) (lf 7315529805) (lf 8389599349)) (node (node (lf 96217938911367) (lf 15436374118) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 120960574963908) (lf 17248936159)) (node (node (lf 30238650327047) (lf 15436775526) (lf 30238650327047) (lf 30238650327047)) (lf 16845873339) (lf 53332690001951) (lf 3424565)) (node (lf 121508719730829) (lf 117111747289221) (lf 16644907238) (lf 3539301))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 162730271342600) (lf 6376005711) (lf 16712130743)) (node (node (lf 3422740499) (lf 126455917625396) (lf 3422740499) (lf 3422740499)) (lf 11363716799950764785700) (lf 999917328870719638) (lf 3187075)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810925) (lf 14967038159) (lf 3473729)) (node (lf 122608365592731) (lf 127007083520135) (lf 8389501005) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 100066161770526) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 1712209) (lf 140754200477928)) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578662) (lf 14698569883) (lf 3358995)) (node (lf 101715094462601) (lf 4228341791) (lf 140752589668560) (lf 3162443)) (node (lf 253969) (lf 1477220814650114056) (lf 202317522370640) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1679555) (lf 111830139851395718072385586)) (node (node (lf 86321394720901) (lf 1597603) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 1728595) (lf 14020088509751603462204)) (node (node (lf 7822230218758660702340) (lf 14228717640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101717040857240) (lf 139103322218701) (lf 3424553)) (node (lf 981886983952621714) (lf 1614019) (lf 131407277777095) (lf 3408225))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 6912532487) (lf 14027432133) (lf 8389566517)) (node (node (lf 114908697059465) (lf 16643981347) (lf 114908697059465) (lf 114908697059465)) (lf 3959873587) (lf 120960574849172) (lf 1153058960071049438)) (node (node (lf 84022336846697872777953286) (lf 16913170556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824091) (lf 123710025195735) (lf 3408183)) (node (lf 990895282651873420) (lf 56630687899719) (lf 893035) (lf 3457383))) (node (node (node (lf 9597689991) (lf 14228357148) (lf 9597689991) (lf 9597689991)) (lf 483375) (lf 7449862223) (lf 16577781975)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (lf 103916265447603) (lf 9076798001593970114710) (lf 3260675)) (node (node (lf 118209782145159) (lf 1925220) (lf 118209782145159) (lf 118209782145159)) (lf 103916399665309) (lf 8265145767599913156766) (lf 3227973)) (node (lf 122608365592719) (lf 127008023044231) (lf 139104127393965) (lf 3391859))) (node (node (node (lf 40133852209157) (lf 14228373534) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 5436448841) (lf 2056315)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091763) (lf 68725987057755) (lf 3211543)) (node (lf 101165338640532) (lf 11732412989545260630046) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 6509797401) (lf 110514274869385) (lf 24696946768) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (lf 6778429477) (lf 1794255) (lf 2023603)) (node (node (lf 112710479126669) (lf 1736867) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 14430150867) (lf 1153060609606910140)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 4228358203) (lf 121510330736797) (lf 3162411)) (node (lf 6241624093) (lf 1613893) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 100617059360903) (lf 15906480325) (lf 8121147479)) (node (node (lf 936828446616682632) (lf 100067638165556) (lf 936828446616682632) (lf 936828446616682632)) (lf 12148170899) (lf 12617996332616565440534) (lf 1153056760510791870)) (node (node (lf 87421443301511) (lf 14362173526) (lf 87421443301511) (lf 87421443301511)) (lf 4094124085) (lf 15101321431) (lf 3391803)) (node (lf 6375596055) (lf 56630687883271) (lf 1941739) (lf 3211631))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 1532077) (lf 14027448463) (lf 206716307161204)) (node (node (lf 12013756563) (lf 14228570166) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 8255152219) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 15772467302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100905971885) (lf 6510321745) (lf 3293511)) (node (lf 999903581552459918) (lf 8486466157489704943750) (lf 7449927727) (lf 3252619))) (node (node (node (lf 4899151881) (lf 126454441230366) (lf 4899151881) (lf 4899151881)) (lf 12684992677) (lf 6510223377) (lf 16980599003)) (node (node (lf 117110136283283) (lf 819267) (lf 117110136283283) (lf 117110136283283)) (lf 101717107859607) (lf 68725718491165) (lf 3490073)) (node (lf 10404369013426501156891) (lf 105015642808479) (lf 13134604257418382426180) (lf 3473751)) (node (lf 794649) (lf 1044949476249747652) (lf 958547) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 10200834072) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 14430134419) (lf 17249034479)) (node (node (lf 47832447000599) (lf 138551887888456) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3309867)) (node (lf 121506572230797) (lf 11953940561512599404548) (lf 9076843046387410583718) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 819750800901554310) (lf 15906480269) (lf 7986667575)) (node (node (lf 1204243) (lf 14228553780) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 103367511432038389123694614) (lf 17249018081)) (node (node (lf 118207768879239) (lf 15033204832) (lf 118207768879239) (lf 118207768879239)) (lf 4094074909) (lf 15101321375) (lf 3350935)) (node (lf 105014032031895) (lf 127007486189767) (lf 1941613) (lf 3375473))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 16040845519) (lf 25233924214)) (node (node (lf 29138736029715) (lf 126456051843126) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 14832853147) (lf 3547567)) (node (node (lf 1677893641) (lf 16644923512) (lf 1677893641) (lf 1677893641)) (lf 1135011022429913260) (lf 1153045214564942032) (lf 3424585)) (node (lf 253981) (lf 44535120453641) (lf 131407143362735) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 138549069316126) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 123709085556937) (lf 2072701)) (node (node (lf 99516071190661) (lf 876611) (lf 99516071190661) (lf 99516071190661)) (lf 9076653869361651925142) (lf 139103322218715) (lf 3244321)) (node (lf 102814874558611) (lf 860289795624386718) (lf 1892455) (lf 3244381)) (node (lf 303139) (lf 1044949476249747592) (lf 974931) (lf 10939924496))))) (node (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 876635) (lf 811091)) (node (node (lf 900799099506311300) (lf 548899) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449600047) (lf 941365585509941392) (lf 14020088513050675347516)) (node (node (lf 117110136348821) (lf 16644595832) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 123709890928845) (lf 3326247)) (node (lf 981871590655615122) (lf 581699) (lf 13208400242012120989734) (lf 3293535))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 6912598055) (lf 6241755205) (lf 8121131109)) (node (node (lf 113810124955783) (lf 1925155) (lf 113810124955783) (lf 113810124955783)) (lf 3691421747) (lf 120960574963860) (lf 17248805055)) (node (node (lf 47830836371463) (lf 1736811) (lf 47830836371463) (lf 47830836371463)) (lf 12819325107) (lf 52232909938719) (lf 3473717)) (node (lf 846763051944411276) (lf 918844288368394372) (lf 15638249672) (lf 3359079))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 162730271342600) (lf 7449747535) (lf 2023655)) (node (node (lf 82814444134824463330082835) (lf 12080472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363716799950764785684) (lf 1108007568553951382) (lf 3195139)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (lf 68723570810909) (lf 122609976598687) (lf 3522881)) (node (lf 105014031999119) (lf 127008023109831) (lf 8389500973) (lf 3506545))) (node (node (node (lf 4899020807) (lf 10603749406) (lf 4899020807) (lf 4899020807)) (lf 4094009381) (lf 53331750412361) (lf 1153058410315186360)) (node (node (lf 10182728842672787832836) (lf 13423370312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11437512784544503578646) (lf 16846119067) (lf 3178773)) (node (lf 101715094446217) (lf 4228309039) (lf 140752589652176) (lf 3195211)) (node (lf 6509813777) (lf 1477224663142154248) (lf 24696963180) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 9664495632) (lf 1204359) (lf 1204359)) (lf 3557138469) (lf 1794253) (lf 2056439)) (node (node (lf 95117487743109) (lf 13422362659) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 6107619411) (lf 139105067049149)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 136351858475188) (lf 123709890863261) (lf 3457321)) (node (lf 1286173) (lf 1630403) (lf 131407277777063) (lf 3473761))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 14832771277) (lf 7852564533)) (node (node (lf 114908697043081) (lf 16644333688) (lf 114908697043081) (lf 114908697043081)) (lf 3691405331) (lf 1761367) (lf 1153058960071049406)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 16845856923) (lf 15101321435) (lf 3473719)) (node (lf 990895282651824268) (lf 47833655336967) (lf 909419) (lf 3506535))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 14027448519) (lf 16577781943)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 1794139) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 16643981412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021045) (lf 1843297) (lf 3293509)) (node (lf 855771350710796430) (lf 8486466157489772093634) (lf 130307833036972) (lf 3424627))) (node (node (node (lf 4899020805) (lf 117658348077086) (lf 4899020805) (lf 4899020805)) (lf 12685025453) (lf 6510223437) (lf 8389615707)) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (lf 101717107957927) (lf 68725718605853) (lf 3375385)) (node (lf 828746454143238280) (lf 105015911309471) (lf 1053968771877191842) (lf 3342667)) (node (lf 237585) (lf 114912455614601) (lf 974965) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 6778298373) (lf 1925327) (lf 2056419)) (node (node (lf 95118293049477) (lf 14362001443) (lf 95118293049477) (lf 95118293049477)) (lf 12819226767) (lf 14698586323) (lf 1153060609606779068)) (node (node (lf 47830836387863) (lf 13422649416) (lf 47830836387863) (lf 47830836387863)) (lf 4094124083) (lf 139103053717661) (lf 3195179)) (node (lf 86322065875085) (lf 55530505183301) (lf 9076870068535266394310) (lf 3309923))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 13758931085) (lf 8121147447)) (node (node (lf 936845489248256140) (lf 12080144436) (lf 936845489248256140) (lf 936845489248256140)) (lf 12550856883) (lf 12618104422856248672278) (lf 1126035162746568894)) (node (node (lf 100615985504407) (lf 15772336214) (lf 100615985504407) (lf 100615985504407)) (lf 8389107771) (lf 123710025162911) (lf 3178813)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 1958123) (lf 3285391))) (node (node (node (lf 11208351879) (lf 10469859356) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 14966972615) (lf 206716307161204)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 6376087579) (lf 3449251)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 139100905971869) (lf 1585320401457348688) (lf 3342663)) (node (lf 999903581552427150) (lf 1646665) (lf 13503516619794991923246) (lf 3375481))) (node (node (node (lf 79791760533807327459983364) (lf 10604077086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611185293) (lf 123709085573321) (lf 16980598971)) (node (node (lf 86321931657349) (lf 1597540) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 12839366271999406604316) (lf 3522841)) (node (lf 87421711769747) (lf 12819292335) (lf 13134604257418382426148) (lf 3490135)) (node (lf 794641) (lf 936859236700815496) (lf 958515) (lf 83572547584016)))) (node (node (node (node (lf 2483101701) (lf 10939990040) (lf 2483101701) (lf 2483101701)) (lf 98967590576290) (lf 1679437) (lf 1859763)) (node (node (lf 87420906365063) (lf 819235) (lf 87420906365063) (lf 87420906365063)) (lf 11879694508) (lf 14698569875) (lf 17249034463)) (node (node (lf 30238650327059) (lf 14363033686) (lf 30238650327059) (lf 30238650327059)) (lf 12819341499) (lf 1826911) (lf 3326251)) (node (lf 121508719730843) (lf 117111747322053) (lf 9076870068535266164902) (lf 3424613))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 1035923583015338118) (lf 8707854109071898083468) (lf 2040055)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 122609976631447) (lf 141304224751841)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 8389107765) (lf 14967070935) (lf 3375425)) (node (lf 122606218076311) (lf 113812943986823) (lf 8389501029) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 14966972559) (lf 25233924212)) (node (node (lf 29139004465171) (lf 15772074038) (lf 29139004465171) (lf 29139004465171)) (lf 34638307680279) (lf 14967070931) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 16912449643) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1135011022429847708) (lf 123709958095056) (lf 3457353)) (node (lf 6509813789) (lf 44535120437257) (lf 16040714415) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 12080021539) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 114912724066449) (lf 68727732019261)) (node (node (lf 117108257235077) (lf 1925187) (lf 117108257235077) (lf 117108257235077)) (lf 9076626847213796245654) (lf 123709890977949) (lf 3293473)) (node (lf 120407060603027) (lf 516157) (lf 65428391780391) (lf 3277149)) (node (lf 319523) (lf 1044949476249731208) (lf 974899) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc024b2c3ad0965 0x153217cc2f90c2a 0x188426f8303097e 0x8741a982da8603) (w 0xac417e44bf8206 0x9d413b81a689bf 0x1f4041801892cf 0x1e763f6879c92d3)) (q (w 0x17f425a496b8f7e 0x10dc04d44b58976 0x19242a284c28977 0x25be3fa877092db) (w 0x25ce25a89718eb2 0x25d62c2860905d1 0x1b6436d87ad0e62 0x8ac25a87750eee))) (q (q (w 0x1caa36cc63d075a 0x1fb43f546db8fea 0x2aa4bcc78d12ef 0x187c2cc497b8536) (w 0x1864356497d8c2a 0xc8c0c6497f8c26 0x12da4c0c1a9035e 0x624c1c5ff0c16)) (q (w 0x1294253803901e6 0x261e30c84a6930b 0xa9c17349898d26 0x1a4a4c6c1291317) (w 0x1924263498f8ce6 0x69a4c9c1391323 0x624cac17701e2 0x12e24cbc12f026a)))) (q (q (q (w 0x184c26549998252 0x14cc1dd84c5898a 0x4241d184a89337 0x1efa4cfc619133b) (w 0x179434289a192ee 0x269607082c69347 0x269e15c82b70315 0x263a4d4c63f0cd5)) (q (w 0x232c46689ab8d72 0x26be2b58580935b 0x1d024d8c101094d 0x19cc34b49b38fda) (w 0x1e2e3fa878a936b 0x1f2e36f87cb0c19 0x168c4dbc6410cd5 0x19cc1aa86969373))) (q (q (w 0x1ae433249bb8d76 0x26fe32085a3137b 0x26424e0c7dd0e49 0x218c45e84950a92) (w 0x1dd24e2c8bf1387 0x1c824e3c7ad0f8a 0xde417c49c98db6 0x192c1bc82fc9397)) (q (w 0x1e2e3c58770939b 0x1c8a3c8c7930f21 0x1c8c16449b39366 0xf0426449cf8daa) (w 0x274e1cf84a493a3 0x132a4eac6730d29 0x132e32485490786 0x26d24ebc3c30989))))) (q (q (q (q (w 0x1bb409649d98d76 0x1bb636d873e825b 0x276e42181011099 0x12b24eec61505a9) (w 0x1cac17249df873e 0x278e15382c893c3 0xb0e16585f70585 0x1ef2165c63f0cd1)) (q (w 0x13124f2c7a70fea 0x40446a49e78a92 0x25ac2f649e9916a 0x1c743c4876c93d7) (w 0x19a24f6c24f0812 0x191433449ef8c86 0x27ce15a82d493e3 0x624fac0f50031))) (q (q (w 0x189c32c49f78786 0x93c369871e93f3 0x27ee321866a8e3f 0x27f639187ed0fb1) (w 0x28064f189ff8cb2 0xbf2501c495094d 0x18dc5004a058c96 0x281e30485789403)) (q (w 0x264a504c3570d2d 0x18a450049938a92 0x3e407d88bc9403 0x129a4edc9db1417) (w 0x145420e4a0d8a2e 0x10b41fe4a0f8a06 0x1fb43914a1187f6 0x22bc48380189427)))) (q (q (q (w 0x28561e184c8920f 0xe7c28a80f30959 0x145c3398a08942f 0x286e31486589433) (w 0x98a50ec35705a9 0x16fc4184a1f86e2 0x288e31084aa9443 0x1ae43334a2585b2)) (q (w 0xe3c4fb4a278c7e 0x28a62de869a93ef 0x1582515c7dd0fb5 0x1fd43d34a2d8a12) (w 0xbfa518c79b145f 0x1612519c6130c42 0x19d42744a359462 0x28e632582fe946f))) (q (q (w 0x93a51dc2a505fd 0x14244ec471d8e3a 0x28fe29e8564947b 0x2822520c4dd0ac1) (w 0x10cc20e4a098a22 0x159c22b8a4389b2 0x5fc2744a458aca 0x4cc00c417f893e)) (q (w 0x21a400c4a47827a 0x4f4099886990c2 0x265c4374a498272 0x2926524889911de) (w 0x23ac44a899710d9 0x221432882fe932f 0x2872525c2070412 0x27043f74a1d8562)))))) (q (q (q (q (q (w 0x283e50789849383 0x1a22526c7dd0fdd 0x4244fa49c19382 0xffc01682d893eb) (w 0x12b4289842f06be 0x126420e8019073e 0x188a527c621092e 0x107415a8a5189b6)) (q (w 0x129c1d1839f0032 0x27d64fa8a4f0952 0x14541cf81050959 0x125c24c841d0032) (w 0x14544ef4a4f941e 0x295624b841d14a7 0x12b252bc0fb141e 0x25a41cf83ff085e))) (q (q (w 0x25a624b8499083a 0x107426c84db0d6d 0x25a425484a7073e 0x3bc00c4969871e) (w 0xe3c4b48a5981fe 0x296e0f8884e92d3 0x17b252ec08502d5 0x5940eb4a5f8f7e)) (q (w 0x7a4405886f0172 0x13ac3444a6183ee 0xe9426d851c94c7 0x299625484a7141e) (w 0x129a533c6190d6d 0x290e52c84a91486 0x264a52cc495098e 0x22f2533c54914ce)))) (q (q (q (w 0x291a534c82b0616 0x291e24a816314ca 0x299641083071045 0x2994184830b1169) (w 0x20ac18488d494cb 0x1b54385824294d7 0x1c2a536c2c50e46 0x29b2537c7230fda)) (q (w 0x3dc0b94a6d842a 0x29ce2df868694e3 0x1de253aca6d1245 0x29de39984bd0dba) (w 0x17410383bd12d1 0x1c524b4c5950b22 0x39c12786e70fca 0x29ee10a883094f3))) (q (q (w 0x20c253eca6d1061 0x7c440c4a7f8c5e 0x144c25681051503 0x19e43114a83873e) (w 0x270441d4a85892e 0x36c27585130586 0x29524e0c4a9094a 0x96c4fa8a0f020e)) (q (w 0xc324fac23d04a2 0x18b453e4a5585ba 0x29f619e8a831076 0x12cc543c51f0d6d) (w 0x1a243f486df0ee2 0x13cc53e85ff0c0a 0xcf4541883b0c5a 0x208452a882305e2))))) (q (q (q (q (w 0x27d2541c66b0446 0x27d63358207060e 0x182c4e086191505 0x88c53e85f70c0a) (w 0x208453d833d073e 0x20ec31689c094fb 0x129431185130cda 0x29ec53e80190932)) (q (w 0x295441182ef067a 0x81c1d4838f073e 0x2706410866b00ba 0xbbc4118a550cd5) (w 0x107424b86790c46 0x293c40c89f51382 0xf041de882d0cd6 0x1741038641071e))) (q (q (w 0x20dc2c985950b22 0xb941b086b69383 0x1a32527c63d0e56 0x293c36f87e91442) (w 0x1ae441d862d09e6 0xbc435b4a4f8cca 0x208c1538a4e94fb 0x293e335822314fa)) (q (w 0x149417881d91035 0x182c15384b31046 0x1dc439282c70bfe 0x1b7c36b80c90196) (w 0x36c3f487ef0032 0x129425386890072 0x20ec28e862d09e6 0x293c30c866d137a)))) (q (q (q (w 0xf4420a845b08ae 0x153c1d4838f095e 0x63c335805d040e 0x32400c41d9867a) (w 0x129425384c70072 0x1c9624a84db09c2 0x188c527c2ef0619 0xf1c24a841d0e4a)) (q (w 0x81c1c781d9105a 0x20dc2c9859500ba 0x1644320866b1382 0x1a7c33241d99042) (w 0x131c17a830c8e4b 0x125452786230e4a 0xe3c0ec840b07a2 0x19ac4e0859300ba))) (q (q (w 0x17b20ecc5910c82 0x206a392c4711442 0x1efc3924a4f83d2 0xcfc34487eb0daa) (w 0x13ac28b883b0c5a 0xe3c30c866d130a 0x2704414805d040e 0x7660ec88191042)) (q (w 0x12541e884570d6d 0xc3417882ef0c46 0x283a177c05d071e 0x81c1c783d1092a) (w 0x165417742f180ba 0x1644320866b0b26 0x12920ecc9c103b2 0x18ac1ca868509d6))))))) (q (q (q (q (q (q (w 0x1fac3ae883107c2 0x1f0436a86d71442 0x19b423887250f7e 0xea422b86b70c32) (w 0xbc454042ef9076 0x20a441b86b905de 0xc1c11e82910cca 0x76402e82070cd6)) (q (w 0x27042ca85910c82 0xbbe3ee875c83b3 0x1ab236bc2910479 0x1cc3fb47258ce6) (w 0x1c643ea86c8930b 0xd5413149c1800a 0x1c363ee870c941f 0xbf2507c34f141d))) (q (q (w 0x288615c86230d42 0x29f636a87eb0d11 0xb124bcc9790d11 0x1f543b44a83854e) (w 0x2a2e30085769513 0x13a2546c2b105ad 0xb92547c17b0a0a 0xd641314a91854e)) (q (w 0x2a560d78a9386a2 0x15e254bc039087d 0x1b4c3684a99842a 0x1b4e15a80d88da3) (w 0x188a54dc0f10031 0x25bc3f44a9d856e 0x1dde3c98776953f 0x2041ff4aa18e62)))) (q (q (q (w 0x27ce07889f29547 0x98a552c2150485 0x299426f42b7856e 0x1a22553c8231042) (w 0x7644154aa98fd2 0x2aae2df88da83b3 0x2ab632085910cc9 0x8f24c6c63d1319)) (q (w 0x19ec1314aaf8512 0x2a8655082e89563 0x1d82559c5c70d0d 0x2ad638887618f26) (w 0x11c455bc24907ce 0x2aee32086649573 0x1237bc6dd0ded 0x2782364c6cb0d92))) (q (q (w 0x5e40e946cb8dbe 0x27862df89128dbf 0x212a55ec07507c9 0xadc17e4abf80ea) (w 0xb4a15bc207046e 0x1b743894ac18562 0x1cce36e87328e27 0x2b0e03a847107cd)) (q (w 0x93a394c6dd0e51 0xc1c54649c19382 0x2b1623883e0951b 0xb9238cc719049d) (w 0x18042ba4ac78c12 0x1da63b484089593 0x2b2e1a9834d04c5 0x25423e1c7c50f85))))) (q (q (q (q (w 0x186c16c4acd8d72 0x2b460bd84e8959f 0x1bc2569c6790a86 0x1d6a56ac7230fda) (w 0x1d841f04ad78f3a 0x2b6e3ce870a95b3 0x1d1c2f686dd0f91 0x2b7601b82d48dbb)) (q (w 0x1d7a56fc27505a9 0x35415d475f8f8a 0x2b8e0e180b295c3 0x2b02572c08d035d) (w 0xc1c26f4ae7860e 0x1b14361800495d3 0xb5401b8a9a8d87 0xac41838acb15ce))) (q (q (w 0x2a6e3e2870e8d8b 0x2882575caa10971 0xdc00c80cf0192 0xac41838ae705aa) (w 0x2ac62dd8ab09443 0x2bb633c85430d6d 0x1b1610382370d89 0x2bbe31e836905d5)) (q (w 0x2aba578c6730d5d 0x17fc1714aaf840e 0xbae1b082e385d6 0xba2579cad50591) (w 0x1ae45564af5854e 0xe3c1de89f495ef 0x164c2c8805d0c82 0x12e430582e893eb)))) (q (q (q (w 0x2bee30584b895f3 0x18f4395877115f1 0x2bf6183866a8ee3 0x76257fc11d0ee1) (w 0xde435b41d983ea 0x2c0e10a82469603 0x1a22582c1770355 0x1fac1638b078c0a)) (q (w 0x188a36ac6d50e46 0x362391c4990572 0x2c2607987eb82ee 0x1ada585c4990572) (w 0x18141634b0d86e6 0x2e404a8484961f 0x1fc05a4b118166 0x2c560398ab89627))) (q (q (w 0x190458bc3090cd5 0x1c2258cc1d90b22 0x1cae3958b1b8fea 0x205a58ec17b0355) (w 0x2ae403080731622 0x2474557823d0526 0x81c11183c1078e 0x2bdc2a7805d0752)) (q (w 0x18f45754b1f9632 0x2c860bb81ce95d7 0x25841de8a571259 0x295e103838f00ba) (w 0x113c03080b9102d 0x24741e88ab9162a 0x2abc11e829314ae 0xe3c1d482070446)))))) (q (q (q (q (q (w 0x2c7c58c81d900ba 0x7c442e4a5795ee 0x295e57b8a571633 0x2a4257bc0cb03a1) (w 0x16fc3424b1f86d2 0x2c9624a84c69647 0x29661c783c714b1 0x2c9e197832d0c45)) (q (w 0x2ca62e383450d0d 0x2ca3c5c78b0aad 0x2345894b2b8526 0x2cbe191835c965b) (w 0x19ec11e83710d6d 0x2c32598c20704b6 0xa4c0554b0d8cf6 0x88c53688729667))) (q (q (w 0xa9c52b833f0c5a 0x18b41118a74966b 0x2aa259bc2a7067e 0x1dc425387f509d6) (w 0x2cdc0eb810f02c6 0x186433681e9166a 0x8f414982910d6e 0xea432082070446)) (q (w 0x18b40ec859500ba 0x19ac16e8a57067e 0x26da3b8c5910c82 0x18405c49b78b22) (w 0x2c5455c88011553 0x25a41e888d3089e 0x237c11e82930522 0x26dc1848aaf14d6)))) (q (q (q (w 0x190410382230ee2 0x55c02e838f0752 0x113c530477183b2 0xa4c148896907a2) (w 0x19ac1848aaf047a 0x81c3b8891f126e 0x164402e838f0c82 0xa9c53a477183b2)) (q (w 0x8f412e896911aa 0x190410382230612 0x1a9c52b833f0c5a 0xe3c3b8845707a2) (w 0x1fc23b8c1d900ba 0x181438786870f8a 0xcfc3168a6d154a 0x1dc433549b78b7e))) (q (q (w 0x19aa3b8c5910c82 0x7a44364a6194d6 0xb7436b8a6714d7 0x55c02e8a61040e) (w 0x29860f488648daf 0x29645218a470d6d 0xc2411e825d0522 0x1904103866b092a)) (q (w 0x16542c8805d071e 0x76452b867d0a9e 0x1dc436b8a43878e 0x7642ca85910c82) (w 0x1dc6185866a8daf 0x19043b88a431179 0x290e36b81d90b22 0x2c5455c8aa90ffd))))) (q (q (q (q (w 0x25a41e888bb089e 0x1741c783a90446 0xa4c14888bd1192 0xc241858aaf047a) (w 0x76402e8641040e 0x16443358a430dae 0x9d41af41d98c82 0x2a345108b3104eb)) (q (w 0xe3c32082070d8a 0x164e2ca859300ba 0x174362c2070479 0x19040ec86648daf) (w 0x272416341d98b22 0x26de4db893c92d3 0x12b2510c3070ccd 0x26dc4604a43872a))) (q (q (w 0x295e4a38223148f 0x295a52cc7130485 0x1ae42c886410ee2 0x295e55686bd03b2) (w 0x57c06d8593148d 0x115c35c89471286 0x236438787c50de6 0x92438487f515fe)) (q (w 0x24bc1de891100ea 0xea452b882f078e 0x2ab435e81d90446 0x21c41bc81d68b27) (w 0x23642c9810f022e 0x92438487f515fe 0xef4497891100ea 0x88c22b845b078e)))) (q (q (q (w 0x1af452b882f0752 0x26da2c9c1d9155a 0x1af435c89470446 0x2482387c1d9155a) (w 0x125425449b793ea 0x291e0f5885093eb 0x26dc4a1892105e2 0x20bc2c9870f1182)) (q (w 0x1af40ec894314ae 0x17ec2ba42f1955a 0xc2409b82fc8b27 0x26de30485768e1f) (w 0x1d41244a578592 0x29d6303858094cf 0x2a40ea4aa98972 0x240038150955b))) (q (q (w 0x2bfe04981ae955f 0x1e7a58ac5db04c5 0x14cc2614b31949a 0xac456e8ae6966b) (w 0x126c29684c295bb 0x51424e84c8966f 0x1c44034b398ca2 0x14f43584b3b80ea)) (q (w 0xacc11082d2967b 0x17417f4b3f84aa 0x83416d4b4180b6 0x2d1630385849687) (w 0x19aa5a3c97107c9 0x1f743e04b498b46 0x1eae3d585e71697 0x62a5a6c291047d)))))))) (q (q (q (q (q (q (q (w 0x1eac2c14b4f89ba 0x2d4602881708f57 0xbfc17e8b411699 0xb5a5a6c13f0992) (w 0x2d4e07e8173005a 0x16025aac96b0bcd 0x11f42b34b578c02 0x1e7a5adc50d16b3)) (q (w 0x16f434a479f8fba 0x2d7e3ba84b296bb 0x15923d6c7c50f59 0x4fc5254b618a6e) (w 0x143c2b34a4b969a 0x1e9e58d87a6969b 0x8fa58dc3d70b4d 0xbf410382890276))) (q (q (w 0x20c5384b6385f6 0x2d961d485a094e3 0x1646264859105fd 0x5b23d0c7c50f41) (w 0x12b23e2c1710056 0xc7c13a4b6789d6 0xb6a13ac2d705aa 0x2d2c3ae4b6981f2)) (q (w 0x11cc1f485ed0ebb 0x28414e4b6b80e6 0x2dbe11b82fa96db 0x19543448a4d0fb5) (w 0x2dc65a284b8949b 0x12d45b9c96f0fad 0x16125bac3ad0caa 0x2dcc25b4b778752)))) (q (q (q (w 0x5e41984b798caa 0x2df61ca857896f7 0x2dfe015802d05b5 0xa4417b80590479) (w 0xbde34a8960847b 0x12a25c0c0530b39 0x26842f64b838202 0xe541f44b858d0a)) (q (w 0x2e2623983e8970f 0x2e0a5c5c64d0b41 0x10c42b34b8d892a 0x1b463688004971f) (w 0x13125c8c52d0989 0x8ec17f4b938a6a 0x2e5e24180b8972b 0x75a5ccc3ad0b0d))) (q (q (w 0x27c05c4b9b8142 0x287e1bb8a1e973b 0xbea5cfc25b06bd 0xddc3578ba1852a) (w 0xbfa5d1c64b0ce6 0x2e9615884df0522 0x2dba5d3c56b0b05 0x2b7c16b4ba98c9e)) (q (w 0x1f6e5a587da95bf 0x17aa5a5c5351321 0xccc5a14bab8eba 0x2eb62e886b69687) (w 0x17b23a3c7490e8d 0x287c26f474988e6 0x2ebe01981ae89bf 0xeb45d8c56b0b09))))) (q (q (q (q (w 0x2ed6136829e9767 0x2eca26fc64b09bd 0x28c2314bb38c72 0xac45d18a0e976f) (w 0x14402b80b29747 0x2eee02c82fa9773 0x12a25dec509094d 0x4dc0b64bbf805e)) (q (w 0x238c1a188449783 0x24741a1884a9787 0xb9c1b086b0978b 0x1d325e3c6050cda) (w 0x2732544c4091512 0x238a5e4c2b1026e 0x1ac25e5c87d0252 0x2f36558826306e6))) (q (q (w 0x1ace359860f0d69 0xce01982770441 0x12ea35ac46112f5 0x15c59944bb806a) (w 0x8f6103823c92f7 0xaea019c2050065 0xe3c1ea42bb8412 0x17862db85e087ab)) (q (w 0xf4a1e7c38f079d 0xe4c2b743d3871e 0xf461c783d08adf 0x8fa1d3c38d074d) (w 0x16d42e7423f840e 0x88610282208b9f 0x2ba210fc205043d 0x190c3324ae98c8a)))) (q (q (q (w 0x2b861968ae09667 0x2f22510c6451441 0x16b42e54bc9860a 0x8ce0ff82328b97) (w 0xeda1cec3850739 0xe1c1dc43b7870e 0xe6e1c2839a8773 0x15b22ebc5af0bad)) (q (w 0x7f410d456d8b62 0x278e31489e28437 0x2b72265c1490995 0x19143874add860e) (w 0x259631c89648e1f 0x2bba5e7c62f1531 0x184c1804aef8252 0x29161c68a448603))) (q (q (w 0x2cfa15bc64f056d 0x18e45ba4b3f84be 0x2f1e2fc8bc696eb 0x12525c2dd1495) (w 0x1b1c00246cf8d9e 0x1636680048d8f 0x93a063c6e5018d 0x1c5c12746cd8e2a)) (q (w 0x93e38d824e8dcb 0x102218ec7350639 0x1d9c20447158eca 0x1c6e3b584088e2f) (w 0x102239ac76d0811 0x1e642b644098ede 0x15b63cb856c8ecb 0x18323b3c7cd0c19)))))) (q (q (q (q (q (w 0x1f4c306476b8f9e 0x18363e8860c8edb 0xc72063c7f5018d 0x1fb43b3431d8fda) (w 0x1dae3ee876a8ecf 0x1d4a37ac7930de9 0x1f9436647538fca 0x1c563f287148d9b)) (q (w 0x1b92363c7e70d8d 0x1f9c38b46e58fce 0x1c0e3ea87028e2f 0x1d32382c7d50e09) (w 0x1edc002474d8faa 0x93e3db824e800b 0x1baa38dc7b70e35 0x1e2437c46eb8f12))) (q (q (w 0x1bfe3c486fe8df3 0x1d523a7c7890e9d 0x1e243c047558f12 0x1e063c487868edf) (w 0x1cd2367c7890d9d 0x1cf438347358f12 0x1b8e39e86e28e0f 0x6239ec9030031)) (q (w 0xe4400c44138826 0xe361c680188723 0x623c3c8890031 0xe0c00c47899202) (w 0xe3e1c780188707 0x621c9c3930031 0x106400c440d881a 0x1e4e47b80188833)))) (q (q (q (w 0x623cbc8e70031 0x242c00c479991d6 0x1f3647780188f6f 0x623e7c8d10031) (w 0x209c00c47d191f6 0x1f5647980188fa7 0x623eec8b90031 0x212400c47e5900a)) (q (w 0x5e00b841c8033 0x10723f3c88d0839 0x4c20e400d801a 0x107645587e68027) (w 0x15ba39ec8ab0e79 0x824570456f8416 0x1e1e0fd87868fcf 0xe0a3c4c8a90f11))) (q (q (w 0x82c1c943839116 0x1d9610187648727 0x1e4a2b6c2030ad9 0x22443cb47939142) (w 0x1e6644a87988f2f 0x1f323dbc8b30f6d 0x22143e747cd9132 0x1f4645287d08f9f)) (q (w 0x1f523e9c81f0fa5 0x22043ee47d5913a 0x1f963fe87e48fbb 0xbe200cc8410031) (w 0x18bc53642b7856e 0x1fd63288a4a8fdb 0x15ea3fec21514ad 0x281c1624805842a))))) (q (q (q (q (w 0xe8c1c84827842a 0x142425384ad0932 0xcf419f885c9093 0xaac15489c09113) (w 0x2b7c0168220911b 0x1e74413489185ae 0x241a413c62f1426 0x25740068013002e)) (q (w 0x23463ce85769173 0x239e09d81310719 0x1e7c475c9b70589 0x1a1c3f987ef0e52) (w 0x23be31682150b7e 0x23ce1b4812905cd 0xb9a47bc62b14e5 0x14e400948fb8e66))) (q (q (w 0x9f434b49018a5e 0x1864485c5cf1207 0x129c25689b7886a 0x292e2848a079312) (w 0x19ec56f835f05a9 0x27f41634a578c36 0xa9c536c65713fb 0x2b8650f8a0494e7)) (q (w 0xdf25e8c5bf0e91 0x19cc39286b10532 0x12441d786c897a7 0x1cd25eac4b7096a) (w 0x210a5ebc5290a4e 0x1a4a5ecc33f0686 0x189c4a8490b9216 0x12641c64bdb8c4a)))) (q (q (q (w 0x2f7e25689b117bb 0x2f8631386291185 0x2f8e25284351215 0x14244c78be58ce6) (w 0xa9c4b4898c97cf 0x4c43ee496986d2 0x1f6c2f64be98276 0x15da3edc4730caa)) (q (w 0x18045f5c7270f42 0x85431788ef058a 0xe542554bed8b7e 0x23bc3028bec97df) (w 0x2ee65dc82fe91df 0x2cfc159803705a5 0x2fc63a5839a967f 0x2fce16d8033035d))) (q (q (w 0x25dc2bb86010d09 0xfa25fac62b0f3a 0x8b44e04bf788e2 0x19cc35849c1844e) (w 0x2fee2e885e697f3 0xb525fec2790441 0x1b2259fc2b3167e 0x11bc2044bff8222)) (q (w 0x8ac5d34c0188d6 0x2dee1598b7a9807 0x30162d685af0bcd 0x301e0ff81fd0485) (w 0x19d42a0849b151d 0x12740a180d88a83 0x2a3e0788177056a 0x444604c2af05cd))))))) (q (q (q (q (q (q (w 0x302e54d87de8223 0x3036324854917f1 0x19245fc4c0f90e6 0x304e21c85ce9823) (w 0x1a5a60ac20d05b1 0x28c05b4c178cee 0xd2c12787389833 0x1600286e88e73)) (q (w 0x145c374c107094d 0x19742f7865e9837 0x307601d83a68cbb 0x161260fc5490985) (w 0x308e2b58c218456 0x309607a81090705 0x25b2613c4390d2d 0x144c4e94c298776))) (q (q (w 0x1d763ae83e89857 0x17b2616c109094d 0xfa41258c2f8ae6 0x8a41744c3188e2) (w 0x23404080ba9867 0x2e7603d8b9c986b 0x20400684790175 0x16bc2f24c37811a)) (q (w 0x15dc44f4c398b5a 0x30f60fe82031877 0x275a08cc11917fd 0x16fc2ba49d78292) (w 0xe2c47a890917ff 0x1a1c4af4c3f870a 0xe9a620c5ad0b66 0x12ac621c437006a)))) (q (q (q (w 0x1a12622c107035e 0x12543744c478b66 0x28560a48a149893 0x1a22625c5470989) (w 0x192435b4c4d8ce2 0x30d45ce8906989f 0x314606d84a8973b 0xc42629c6490985)) (q (w 0x315616d82d90562 0x130a62bc0250af5 0x1d4262cc64d0782 0xe14012839b0da2) (w 0x2db61ba8b6c8ea3 0x15da62dc37917f1 0x16b46234c5d8b62 0x317e19b8c4c988f))) (q (q (w 0x1084630cac90d09 0x140744c638b92 0x3a60248584800b 0x15dc632c7a10fbd) (w 0x189c319856b0cb6 0x3a602380e898cf 0xe6a634c54910f9 0xd841724c6b8842)) (q (w 0x31be2b5857498db 0x315a638c075048d 0x12542554c57842e 0x2ec63198bb098e7) (w 0x317263ac07507cd 0x2b243434c5d8b5a 0x31de23383e69593 0x1e4a63cc03b0719))))) (q (q (q (q (w 0x31ee00680170026 0x92a63ec6c10d61 0xba263fc21700d6 0x302c1254c818482) (w 0x32163b087e09907 0x81463c4c8787d2 0x3226106857a98f3 0x322e25484330a39)) (q (w 0x32363fc8517102d 0xe3a647c2230605 0xd843574c91802e 0x325610b85789927) (w 0x5c00680130f99 0x1cec1b64c97926e 0x1cee30b86b686db 0x19441e1814d0991))) (q (q (w 0x326e31d8c029933 0x161264ecb310ae9 0x18ec2b58c030896 0x125462c4c038456) (w 0x2cfe1928b3e98b3 0x129c2548433074d 0x328600480f5193f 0xc1c5608add0441)) (q (w 0x1aa635486229947 0x10cc652c00d074d 0x1ec2653c4a70952 0x1b2c3844ca98e66) (w 0x32ae56d85788d97 0x219a656c54910d9 0x52c4e64caf8a92 0x32ce35c89d49963)))) (q (q (q (w 0x17b265ac1091519 0x116435b4cb78b7e 0x32ee22784849973 0xb4a65ec5bb0d59) (w 0x32f265fc209040a 0x186c16b4cbd8b6e 0x43c1d484cc9983 0x331633686ae9987)) (q (w 0x331e08381090031 0x3242664c79d0ae9 0x3082648c3bb0786 0xcc0d34ccb8c76) (w 0x25dc6304ccd85b2 0x1b6c1734c618f3a 0x1a942cf4ccf8e7e 0x334e07a838e99a3))) (q (q (w 0x1a1266ac4951339 0x1ec1fe4cd78cde 0x331e07a8cc699b3 0x16742cb82950d89) (w 0x33762dc856e99b7 0x90a66fc0f50951 0x338e1068ce18456 0x1c94672c2990bc1)) (q (w 0x309c6594ce79822 0x33a608782e2984f 0x179a5aec33316b9 0x12741c84ceb8f86) (w 0x33be04a81ae99db 0x328e1838ba31945 0xb525b7c37516dd 0x2b9a678c1071596)))))) (q (q (q (q (q (w 0x2e8c651869504f2 0x328e18386b90ce6 0x33ce019862105b1 0x1ada67ac63f1379) (w 0x17242ba4cf786fa 0xb9a2e4c62b072e 0xe9a67cc11506d2 0x8bc1724cfb886a)) (q (w 0xba267ec63b06ce 0xf844724cff8462 0x2da680c387070a 0x130a681c0b90052) (w 0xda41714d058a7e 0x180c5264115822a 0xbc42cc45fd8bfa 0x1a1a178c63f0b2e))) (q (q (w 0x11641e94d07867e 0xe3a685c58d1a13 0x141c27d80c9001a 0x343602d84a50952) (w 0x16c22b84c107a1 0x343e3c887e08983 0x14ec688c4770ac9 0x74414b80aa9a27)) (q (w 0x178435740ab83a6 0x1afc33442978c7e 0x345e35e82ca9a2b 0xc421d81a30139) (w 0xc605a80b904e2 0x5ca0d1c45707a9 0x2bc268cc08301fa 0x191468a4d1b8c96)))) (q (q (q (w 0x347e28484ac9a3b 0x2e52690c03b0441 0x1d745e84b958c9e 0x164c32a475d88e6) (w 0x1ab22c9ca2b0f3e 0x1445c04d239a16 0xbfc028816e9703 0x16fc64e868c9a4b)) (q (w 0xbe264ec62f067e 0x4fc2634d278d4e 0xa542ca823e9a53 0x1fc0b94d2b80ba) (w 0x34be23a85ec9a5b 0xf4a698c07d0721 0x5c2699c4c708ae 0x34de03c8d35826a))) (q (q (w 0x5ca598cb310d19 0x88269cc16d009e 0x2b7c1104d3b8746 0x161a69fc2d71a7b) (w 0x343c2ab4d4193ca 0x343e31a85250caa 0x199a5a2cb4512c9 0x7642cc4d438c82)) (q (w 0x1fc0b44d458b2e 0xa240594d4781ee 0x352e3628d498142 0x13225d0c2991741) (w 0x34ec2564d4d892a 0x19145dd8ae89a9f 0x2e8c34b4bbb8562 0x8fa6a8c6730d72))))) (q (q (q (q (w 0x46c3684d5380b2 0x1da42048bd50226 0x12d44e385809aab 0x15ac3158bfe9aaf) (w 0x271e4e3858497ff 0x2ac26acc63f17f1 0x287c35986b11742 0x348656f8d209ab7)) (q (w 0x2aa26aec20d17e9 0x8fa554c96f145e 0x142434d4d5f8512 0x358e4b784b89ac3) (w 0x6a26b2c56b0aed 0x8041724d67837e 0x47425c4d6983fe 0x35ac5b986589ad7))) (q (q (w 0x35b631a8389070e 0x30fc6b7cc650ca9 0x35ce36d87d69ae3 0xa9c31b82e71436) (w 0x35de19f88ee9aeb 0x35e62528039094d 0xb6c16a82b518f1 0x211c0bd88669af7)) (q (w 0x35ee6bd84aa9afb 0x129c6bfc0cb0705 0x23a426e84e51af2 0xe141c38ac49b03) (w 0x35fa6c2c75f1b07 0x19f46b84d7f81fe 0x18dc6b84d878c4a 0x19526c4c6250cfa)))) (q (q (q (w 0xe8c2564d8b8c4a 0x361c4844d8d820a 0x36466c188e49b1f 0x19646c9c62711e9) (w 0x7a40f88d7c9b2b 0x195c63285749afb 0xe2c1c2862718cb 0x36662de88f51b2f)) (q (w 0x366e23284831a01 0x24126cbc5bf1b2d 0xe1c4cc4d9d9b12 0x28454a49998712) (w 0x2a5647f888b011a 0x1adc6cfc613094d 0x2a5435a4da18ce6 0x25bc3eb8d948d6b))) (q (q (w 0x75c08784b9152b 0x145c1c18da10d6a 0x18dc1c4838702ee 0x165a35acd7f06c2) (w 0x368632385d9077a 0xe0c6d1c07f02d5 0x369e0f888469b4b 0x23a46c489090d6a)) (q (w 0xd5c57283828d6b 0x211c40181770a2e 0x12ca572c1f103ee 0xe1c35a851f152a) (w 0x1a6235ac6370712 0xc3c0b44d999b32 0x35d41c1810f00fe 0x211c40188b702ee))))))))) (q (q (q (q (q (q (q (q (w 0x194c0f881f715ca 0x233c4748d7f0d6a 0x200c0bb8da48d6b 0x35fc0f881f7108e) (w 0x1f5c4b784b9021e 0x1ad448486250cb2 0x18dc1c4838711d2 0x7a443346b5919e)) (q (w 0x129a35ac6b515cb 0x369647484951afe 0x264a6d4cae511e1 0x23b44748dab892a) (w 0x1ad647886b51b52 0x24226d4c0991301 0xe1c25c4d9d9b3a 0xbc0b54dad8712))) (q (q (w 0x43c4748d7f095a 0x18dc6d288ed1b5a 0xc3c0b64daf919e 0x32c4748bdf1b63) (w 0x36b40878daf0706 0x23b431b86531116 0x36526d2c8cf1b4a 0x25bc3eb88cf0c6e)) (q (w 0x14e43594d959b4a 0x5c00683829b4b 0x23a42848d8e9b5b 0x233c31b86b51b2a) (w 0x363e28488e88d6b 0x36562b2845503ad 0x36be1c2838707c9 0x2a626d9c64d0991)))) (q (q (q (w 0x18a454cc38b070a 0x36de3ec86569b6b 0x23d26dccd6f1b69 0x36ee3ec879d1b6a) (w 0x23c26dec58111f1 0x17642d04d919b22 0x37060bb88469b7f 0x30824e8c64d13a1)) (q (w 0x1972610c38b070e 0x1d46d78dc3990a 0x37166b785789b5f 0x1aca6e3c79d187d) (w 0x145c34c4dc98a7a 0x233c31b8db89b97 0x4141c14dcd8c52 0x36244674dcf8196))) (q (q (w 0x19cc5044d899212 0x374e18882d49ba3 0x354065865306ae 0xe1c54a8d6a9bab) (w 0x1de26ebc6370712 0xc8c6e948fb91f6 0x35406586530312 0x23b4657899081ab)) (q (w 0x364c41288cf1ada 0x36046ea80d50362 0x34406b8d890d6a 0x7c46e0886681ab) (w 0x1f8c3998cf91b83 0x375615386371436 0x14446ecc4a711d1 0x211a6edc0d70196))))) (q (q (q (q (w 0x23c46ed8ddd83d6 0x209406a88b71baa 0x3566c488cf0d6a 0x375624a8dd711d9) (w 0xb1a612cc251ba5 0x3844fe4dd38e52 0xa9c3148a1b067a 0xcb41918c25116e)) (q (w 0x194c6c0818f0316 0x35447488250c6e 0x129a06ac8cf0d6a 0x211c6e785171baa) (w 0x20946c488e901aa 0x36f206ac8cf0d6a 0x2bc43d685d10bb6 0x35ac0c6837b0eea))) (q (q (w 0x23b41918a930c7a 0x373c28b8a030d2e 0xe2447f888b070e 0x19cc35c863f0716) (w 0x309c2a5800c865b 0x95412d8323179a 0x23fc445818b030e 0x1ad633986b90c7e)) (q (w 0x1dca196c383065a 0x43c45b84b9104e 0x6bc0b5830b0666 0xe141c4838702e6) (w 0xbc01a863d11ea 0x145c50184ad11da 0xcb441286b501fe 0x168c47c432d8706)))) (q (q (q (w 0x27f652c87a48d6b 0x18fc339837b1679 0xcb44744c258d7e 0x3544828d81119e) (w 0x36f623d8564865b 0x13226eac7290f49 0x190c6edc4c708ae 0xe1c31e84b89bbf)) (q (w 0x190c2634de18712 0x37966c788f09bc7 0x37026f3c30b05a9 0x37646f28dc183d2) (w 0x280a6ecc0cb01ae 0x1ae46ac4de58a26 0x37a62d18aba9ab3 0x12a2196cdd90659))) (q (q (w 0x129a6ecc4a70866 0x7b44784c8b9916 0x2fb447a4deb908e 0xa9c1a38bed9212) (w 0x62c1918de7116e 0x35fc645862101ae 0x24244238deb104a 0x1fc0fb88029aff)) (q (w 0xa9c19f8bec9bcf 0x379c0b9830b116e 0xe0c6e7832d1212 0x2fb646780d5120a) (w 0xc32306cd850c19 0x7d44124dcf857a 0xcb46bf8bed1bcf 0x233c6c080d5120a)))))) (q (q (q (q (q (w 0xf1c4b64bed91e2 0x23c46e08bec9aff 0x370631d8c2097db 0x23a26f5c5d10b01) (w 0xca43584bed97da 0x142c4744ded865e 0x263431e8a769bdf 0x219c47683690252)) (q (w 0xe241c3853d0a6a 0x23bc47a4a778a3e 0x345c18588b7067e 0x24141968bed1212) (w 0x18ac61f4df181aa 0x1ddc3b64df391ea 0x1194275855e8edb 0x1efc3f885ed0d0a))) (q (q (w 0x16fc61f879d0f42 0x37d648488f50c56 0x1af46fbc63f0cc9 0x371e6e387729bf3) (w 0x30fe61f8a311841 0x35e26e3cdc71ad5 0x3441c1818b0a16 0x37b447484951696)) (q (w 0x37ee35e863f0a6a 0x18ac1c483871b8d 0x23b46fec63d1212 0x37c441288f51bf6) (w 0x354482832d17da 0x63206ac8cf1b02 0x16c263432d8936 0x2c9c0c64bed8986)))) (q (q (q (w 0x3c2d18a150ade 0x28563218bed09c6 0x36063ad879d1be5 0x2854472807507ca) (w 0x23fc1c388e9092a 0x37c648480d5070a 0x2c9c27185490319 0x190c007849517da)) (q (w 0x62c66e8b269bf7 0xf240098dd901f6 0x2fb426484e3079a 0x209409e88e9092a) (w 0x35400788ff1be2 0x19b43064df18c86 0x23c4153862f0c46 0x306c29b88b70fce))) (q (q (w 0x15bc593818b031a 0x233c1c5838911ea 0x190c5f684e3001e 0x37c424a8a1511ca) (w 0x173a2b7c8ff01aa 0x372c252860d886a 0x954191832f0a2e 0x13240df818d030e)) (q (w 0x2fb4271856f079a 0x190c06a800f092a 0xf24262456f9be2 0x14340c380130292) (w 0x23a23f3c00f0a22 0x12545f6456f8ade 0x2c9e4748a158c86 0x37643d880db1ba5))))) (q (q (q (q (w 0x18b419f80131b82 0x132445b83c9054e 0x190c47f813d0ee2 0x7846574c1b892a) (w 0x138c4748c1b104a 0x19fc2ba4b27964e 0x374e32189bc9837 0x3544678b271212)) (q (w 0x11440094b278ade 0x114424d80129be3 0xff450884c9098a 0x284602880590c86) (w 0x33426ffc1490999 0x19942648bed00b2 0x334630e83cd0c86 0x1992700c6bd0cc9))) (q (q (w 0x165c02c84c50d4a 0x23e41e68cd10b3a 0x190c06a856f164e 0x32bc0f188248adf) (w 0x18742648bed027a 0x37ec47446a5879a 0xcb2352c6430d4a 0x1af40a48bed1bda)) (q (w 0x1a944788b930a6a 0x15bc31d88f9079a 0x35400788cf0c86 0x1ab43368df4865b) (w 0x144428780130bb2 0x3c47f818b0ac2 0x290432086bd1bda 0x200a2b7c0d50d7a)))) (q (q (q (w 0x143c2b3848103ca 0x14f44808867030e 0x1af400788ff09c6 0x35646fe88f48d4b) (w 0x2c9e09a81bd104a 0x15be06a86a50add 0x11c42ba896b0bc9 0x23d447285bf0c56)) (q (w 0x24242e886650b46 0xe2c1c28d590d66 0x11c452f46a58c82 0x168c2ba88e50f3a) (w 0x18ac2df838b070a 0x33463208665195f 0x1842388bab07c9 0x16342d1805f11ca))) (q (q (w 0x1c9433285d10b1e 0x2eae3208385070e 0x2eac4848cd111e9 0x70659386a50382) (w 0x1dc4352cd77116d 0x2c9c6e38824964f 0xe241c388f50c56 0x233c5d5c9090c7a)) (q (w 0x1ae4320832d11da 0x334465788f499a3 0x15bc47886b91212 0x7046be818c99a3) (w 0x3c4678cd11bda 0x190419688ed01aa 0x2d7a0e0c56f11e2 0xe1c2d188e51b0a))))))) (q (q (q (q (q (q (w 0x19925afc63d0712 0x70428f8b5f19a2 0x23b4467856f11e2 0x35aa0e0c641065a) (w 0x209403a83e512e2 0xe141c483870616 0x4d40eb456f8c7a 0x159423283e092e3)) (q (w 0xe1c6b587750ebe 0x14ec31e83850712 0x29c1948971104a 0x4c0c3818b0a76) (w 0x137447485070a16 0x23c435e800f11fe 0x2d7e29e856092e3 0x96c1978329052d))) (q (q (w 0x159c2718451031a 0x2d7c14bc00f0ac2 0x23b447886bd12e2 0x1ab467286b0865f) (w 0x23c2668c63f12e3 0x24042b24297852e 0x61c287801308ee 0x3c47f829709ba)) (q (w 0x1af419788e511e2 0x344c668429791e2 0x30fa672c53d0ce6 0x30fe48488f50c56) (w 0x239414b86bd19ca 0x18f406a88f1065e 0x23e4467832d11da 0xe1c6b542978382)))) (q (q (q (w 0x22da197c63d0712 0x8ac1858ce5954a 0x5bc0808ce49afb 0x1f409a88e91afa) (w 0x1c4c3bb832f104a 0x8ac61087b10f5e 0x23b431e80d511ea 0x70447c88cf065a)) (q (w 0x1dd43d68c20865f 0xe1c1c48525097a 0xcbc433863d0252 0x23e4467832d11da) (w 0x2b12196c2970382 0xe1c6e087af0ec2 0x233c19688e5070a 0x70614b81c111f2))) (q (q (w 0xa5e153862d058d 0x360a196c0db058d 0xb52197c8e51b86 0x2e0c25686210d22) (w 0x364c48247778202 0x43c0b54ce58382 0x19643eb896f1bc2 0x35f66b688250c6e)) (q (w 0xa9c6c1c33d058d 0x40407d88b7108e 0x35b44128d7d01b6 0x18dc32c87e30e52) (w 0x7044828ce511d2 0x1f46f34ce5919e 0x241406a832f19ca 0x1254615432f8382))))) (q (q (q (q (w 0xb9c6b9865899cb 0x35b631b86050be2 0x19de33b84e70315 0x12546bec0fb1419) (w 0x23a46d58ae49b0b 0xcbe19788ed1bce 0x129a572c6490991 0x20926c9c4e509ba)) (q (w 0xd6c27289b11bae 0x1a4c191827d0316 0x1aec28486770d2e 0x70448280d5001e) (w 0x23a419788f1119e 0x158421a8df09b8f 0x186435d86930ace 0x3ec6c984a71a3e))) (q (q (w 0x144406a88ff11d2 0x347e19788f11b8e 0x286c45b8a1911d1 0xe246b5896f0fae) (w 0x209435d8637070e 0x7044828dc71a3e 0x347e19788f1119e 0x61e2718537030d)) (q (w 0x3c0c384dd0fcd 0x62c1918d98830f 0x23fc0c3800f0cee 0x61c19189d88cef) (w 0x13945a5418791fe 0x6140a486370cee 0x23c20c2c00f030e 0x18645f641878d76)))) (q (q (q (w 0x14442b046778c1e 0x347c4768185030e 0x704482832f11e2 0x23c429a88cf01aa) (w 0x35668f88ed065e 0xc3a0c2c53713ad 0x3546ce432f857a 0xb1a06ac8cf0382)) (q (w 0x12545a541c1854e 0x211a4ebc8e90fcf 0x23b268fc0fb068e 0x138c5204d939bc2) (w 0x290623e855e89c7 0x3626cec4951361 0x4cc07682b5093a 0x375e24c84a69b8f))) (q (q (w 0x36b26f6c49513a1 0x18dc32d4dad8026 0x36b647f8dac9be3 0x37726fac0db02d5) (w 0x18dc6cb4ddd820e 0x37ee29d855e9b2f 0x24246fec6bb1495 0x2092701c8f51b2e)) (q (w 0x233c70181011bba 0x1840b54ddd91d2 0x4e40878d929c07 0x36be6d788249b27) (w 0x219c6f0813911d9 0xe040b58369021e 0x36b204dc09b0052 0x23b4702c52d0a66)))))) (q (q (q (q (q (w 0x366c2af851f0966 0x18dc1c483870136 0x6a41998359086e 0x35407d84ad0356) (w 0x25bc3f187470a16 0x286c3f087610fae 0x22dc46788e90c6e 0x61c2b0409b9bba)) (q (w 0x33e447688670a6e 0xe1c04d88251ad6 0x142c153854f0712 0x1f5c4b787e30e66) (w 0x233c47486371436 0x12ea04dcddd116e 0x12b40d581a904f6 0xb1c2af80db1b36))) (q (q (w 0x26c484833f14ee 0x1f8c3f087290ec2 0xa9c31b80d51436 0x377445b8629119e) (w 0x23b204dc8e90a16 0x19e427441878966 0x114c359427b8a5e 0x14dc0c344bb88a2)) (q (w 0x61e1c483870a3e 0x13422a80ad0155 0x157c6c981d102d6 0x36c0708825030e) (w 0xcf40ee82c710ce 0x26c42382a701aa 0x1f5c4b787e30e52 0x377445b86290cb2)))) (q (q (q (w 0x35c2026c8cf0c6e 0x18dc474804d0a12 0x377445b8629119e 0x26e24a8c28809b) (w 0x1a4a055c6730d31 0x10b421884a50c32 0x36b424b8a36830f 0x141c4744a37830e)) (q (w 0x33e61858d1694ef 0x29de35e8a770acd 0x157a559c3411565 0x29dc4824d938a1e) (w 0x7ac4124a77809a 0x37bc4234d9b8616 0x23b4702855d1b36 0x168c472856f8ade))) (q (q (w 0x366e5178dc111f2 0x211a6eecdef0acd 0x1ca41628ddd067a 0x2f3c31782150f4a) (w 0x23d46cd88b7054e 0x2414467838b070a 0x24143348a77009a 0x134482863f009a)) (q (w 0x366e02689051bee 0x37760268df71209 0x4546f7ca3f10cd 0x8ac61087b10e66) (w 0x381631d830b104a 0x22dc4678b1f1bdd 0x8ac61087b10e66 0x241468b8e050c76))))) (q (q (q (q (w 0x19a2610c8cf009a 0x23d45e788b70ade 0x23e432085a311ca 0x366c3cd8ddd1842) (w 0x2414467838b070a 0x241435e8a77009a 0x13ec474456f809a 0x23a424b827a94ef)) (q (w 0x2fb2610ca7701aa 0x3bc1c14d9b8936 0x1ad661f86b49bbb 0x370411185a111f1) (w 0x1d643898a2f0492 0x200c03983e30ec6 0x11ec229844f11ca 0xe1c6108dad08ee))) (q (q (w 0x15bc23288cf070a 0x1cc6c083e29843 0x11dc23d88e51006 0x11941c283871b5a) (w 0x29dc2744c3f8cfa 0x35461086170c3a 0x241253bc56f187e 0x29de53b804d0c7e)) (q (w 0x23e42d086171215 0x28bc1248dc10446 0xf8c3b187590e26 0x113c472880300e6) (w 0x36b423b847b08a6 0x1afc2328385070e 0x105451b88e89843 0x3544678d8f1842)))) (q (q (q (w 0x29dc48486bf0ade 0x241431f804d120a 0x14bc6d64a37809a 0x28de2b78a3708a2) (w 0x29de217818711d1 0x29dc610cdf31211 0x1cc1f1875b0f3a 0x23942328385070e)) (q (w 0x28dc240880308fa 0x1e7461043e38ade 0x1af41f1456f8eb6 0x2a62026c04d120a) (w 0xc2c6f343e38c5e 0xb2c51bc04d11e2 0x1ea43ce83e3116e 0x168c47c88f51b82))) (q (q (w 0x19043344a77919e 0x28de53b85a7146e 0x2f3c3d187611a01 0xe1451b88b711ea) (w 0x29dc47284710716 0x28de6fb804d11e2 0x233c31e86b51755 0x29de51b86b90c7e)) (q (w 0x11c42b7c56f1a01 0x29dc02688f111ca 0x29e253bca370d72 0x7c41b18367041e) (w 0x29e61c082c5058e 0x23b22b7c67d0add 0x29e254cca7713f6 0x23f4443873f0e42)))))))) (q (q (q (q (q (q (q (w 0x13447880030002 0x619f88cf054e 0x23c447a8b271bcd 0x29dc4768643009a) (w 0x168c31d88f88007 0x15bc00186b58d6a 0x379a001c67d119e 0x23b435a86430ee2)) (q (w 0xc23888e514ee 0x233c026867d11e2 0x2a640ab830c8adf 0x11c447288cf0d6a) (w 0x13433e88f10006 0x28bc2c248878ade 0x18b4443822b0002 0x23e431d856f116e))) (q (q (w 0x6467838b070e 0xf041fe80851bcd 0x200c47286b50002 0xc232847508e2) (w 0x13447888cf0cfa 0x2742000ca7711da 0x28442ce4003893a 0x168c1e0864319b6)) (q (w 0x435c89088adf 0x3fc6ee4001946e 0x200e08782e68d6b 0x23c2443c0fb1405) (w 0x23c247ec04d03ea 0x145c423804d03e2 0x284600089051b12 0x233c0008d971209)))) (q (q (q (w 0x29de03e816a946f 0x23a253cc3d30985 0x28dc47a4a119422 0x3ec4744a379212) (w 0x74c1bd8a930356 0x209406a88ff1116 0x219c51b8a1111fa 0x147c6f0810f1332)) (q (w 0xe1c46786370966 0x369c1c48001120a 0x18a432c87d712de 0x13447888cf0c6e) (w 0x74a026c001120a 0x283c6cc40d581aa 0x219c28f80d506f6 0x222c1c389990966))) (q (q (w 0x233c31b838911fe 0x22dc00089051422 0x2a5451b8673009a 0x448288cf0c6e) (w 0x43c54a8de0809b 0x24144678637009a 0x43c174404d8002 0x46e6890481ab)) (q (w 0x22dc6ce88e88003 0x23f441288f50002 0x602688ed1422 0x131a026c2230491) (w 0x370c1f248cf8936 0x14945e4886691fb 0x1f40b849998002 0x349251bc13b1423))))) (q (q (q (q (w 0x16f42f64a958276 0xd841c04a998d32 0x2eae3288302964f 0x12f261fc6b90cd1) (w 0xde408788670a4a 0xe241c382fb05fe 0x13ac64e4d018002 0x188415884a5116e)) (q (w 0x18e42c282231a02 0x1e6c47c896f145e 0x30fc4848c21195e 0x23d41c58385070e) (w 0x23a433580010c8a 0x22da680c0010c8a 0x25bc25989991b6a 0x19543ec87d70f3a))) (q (q (w 0x340448286350c4e 0x266647a8389070e 0x241431486351b71 0x26641828309116e) (w 0x197a4ccc8f50002 0x18a46da879d0fb2 0xc1418488b7120a 0x23b2680c0010cbf)) (q (w 0x5c2692c99913ea 0x132469286b500a6 0x409f8651092a 0x23d44cc88ed1a02) (w 0x345c478499991d2 0x340600083091332 0x34966808d871209 0x18d4476813f13ad)))) (q (q (q (w 0x266447880011a4a 0x1a4a4ebcd01120a 0x36b450f850d0b9a 0x1aec1e3849b1822) (w 0x19cc5a58b930a6a 0x18cc47688f9027e 0x447f888b0c6a 0x3404482899911e2)) (q (w 0x304628484a49333 0x349628486bb131d 0x340448286271b71 0x275c484899911ea) (w 0x275e08082d69333 0x23b410686351b89 0xc144748b8d13ae 0x189c4cc88b70562))) (q (q (w 0xe1447a8d01120a 0x5ba4ccc0010716 0x2d2a680c02f0072 0x191458b4d81893a) (w 0x1d845a58d90962f 0x23e43d1849513a2 0x18d43198c2111da 0x347c45b47a39ae2)) (q (w 0x23c24e8cd9d1406 0x18e447c8d17195e 0x1a1427589d111da 0x16fc31585f911ee) (w 0x274600086450cd6 0xe0c35a84991bb1 0x23e42d1823b074e 0xe2c1c382230b0a)))))) (q (q (q (q (q (w 0x12ca47cc9990002 0x32be1c483870a4a 0x32bc35384c711d9 0x345c1bc88f110ce) (w 0x274447c8a3305f2 0x1e844b78a2f0fe2 0x19ac3348c210f36 0x34043d189050c8a)) (q (w 0x18ac33e89990002 0xc1435247a391ea 0x1a9600088f50f46 0x19723d1c6511649) (w 0x2b7c26f48679b76 0x22dc15883050202 0x447f888b10ce 0x23b61848c3e90cf))) (q (q (w 0x219c48288f98c8a 0x1a9635289090002 0x5cc000865f11e9 0x4ec47386b5005e) (w 0x2664000888b0d4a 0x1c14119465f91d2 0x1ad63258b008d4b 0x1c1632583790605)) (q (w 0xba2433c65f1b5d 0x5c3cc49059306 0x24264948013001a 0x1e624ccc37316f5) (w 0x33b24e8c0ed01fa 0x193426284c7079a 0x3ac07b87989603 0x143c04a81a896f7)))) (q (q (q (w 0x32be32385969843 0x16642cd864d07a1 0x2a763278a9c99db 0xb5a5dbc479176d) (w 0x347e1588307020e 0x35c60fb81e90ff5 0x1f4a6c3c1f5149d 0x20dc0068013002e)) (q (w 0x9cc13f80b69b13 0x126407a86d29b1f 0x2bde0648af69b23 0x2cf2194c3290315) (w 0x11f40094d978d76 0x287c68d4d9988ee 0x369e4c182e69a37 0x1a4c13e831f04c5))) (q (q (w 0x22341634dad8d2e 0x192424d8d04911b 0x36be09a816a9a0b 0x2fe46dac32903a1) (w 0x2b7a6dcc4150a96 0x4fc2624dbb81fa 0x274e28389d29b83 0x4ac6194dc38c3a)) (q (w 0x371638e86cf1867 0x17826e6c2690d19 0xb1214dc29b08c2 0x25dc50983451b9a) (w 0x110e22183b89b9b 0x1aca6eec1f51135 0x4742e888970a92 0xba45d3885f06c2))))) (q (q (q (q (w 0x1b6c51781151ad2 0x168c4518c070e12 0xfa26f0c20103fe 0x1cfc1c04de7956a) (w 0x191435e86689bdf 0x37766ee8df3860e 0x15da4f8c30713e1 0x7a442f4e058b7e)) (q (w 0x37766ee881d1792 0xc1c6ee8d171135 0x301c56d8c3c9bbb 0x30f644f862b0b7e) (w 0x31c2703c13f0991 0x301a638c1fd03fe 0x382e3f18e098e26 0x14d46e04e0d8cae))) (q (q (w 0x22b4705865c9c1f 0x1f626eecddd1c17 0x147c25b4e1197ea 0x1adc28f8b789c27) (w 0x189c44f4e158c6a 0x38662848d9c9c2f 0xd84324853517f1 0x224a70dc6371ad2)) (q (w 0x1eb42c14e1d9c32 0x188416b4e1f8e5e 0x388e6b982e89c43 0x217c449853d1459) (w 0x7fc38486db15de 0x4c00b8786945b 0x28b46034e25801a 0x220c70e88970d76)))) (q (q (q (w 0x47444b4a2d9bba 0x8040ff8e1b05d2 0x1f5c32e4e1b8c6e 0x207435d8e1b0db6) (w 0x386e6ee8883145a 0x386c45686bb1bed 0x227c31d8de09c3b 0x22b435d85a31146)) (q (w 0x28b440e8e1d1c36 0x30ea451cddd1106 0x32cc6b485bd0bde 0x30946ac8a0f06c2) (w 0x7ec08a885f0a7a 0x386c4568203114e 0x1c2436d870b0f3a 0x228c4478075048e))) (q (q (w 0x28b440e81fd03fe 0xba208acddd1106 0x7d440e41fb823a 0x226c165830b0bdf) (w 0x1a6208ace0b022a 0x22b2451c5bd0666 0x385c08a86b91c1a 0x309635c88ac945b)) (q (w 0x3092516c115145a 0x220c08a8a2d0c6e 0x30f445841159bba 0x133208ac115145b) (w 0x30ee35b8c258c32 0x199e31f86bd0ccd 0x19a2468c8d10e15 0x7fc0fd4d698616))))))) (q (q (q (q (q (q (w 0x11641e841fb8402 0x140c7124ddd8b32 0x28a26f0c8a70a2a 0x9fc2e74a298666) (w 0xc2468e4e0b887a 0x385e28b883e9a3b 0x386e199833d0d2e 0x290a70ec6190955)) (q (w 0x33d44584a4381b6 0x23b44584e25987a 0x17be2f78645187a 0x2a9406d89cf0e15) (w 0x7f410081ff1496 0x45443f889f0c5e 0x22c42f7889b0d7e 0x1a6a2f7c893187a))) (q (q (w 0x16f407083331c2e 0x23b62bb82c9058a 0x186434a83330fd9 0x22c435c820103fe) (w 0x1e942bb85bd187a 0x18bc0fe82031c12 0x36e24e7c11510fe 0x43c35c82cb0cc2)) (q (w 0x29c10081ff05d2 0x1b6c174812910be 0xb243c387210026 0x3fc07785130a02) (w 0x35f425484a501b6 0x1e942bc8395139e 0x229c10081ff1c12 0x220c449820303fa)))) (q (q (q (w 0x389461e88b10bde 0xb2e08a887f0c5e 0x1cb4509879d11d9 0x18bc165881d03f6) (w 0x21fc10181fd0402 0x220c35c8893022a 0x227c61e88b10bde 0x80e28b869683f7)) (q (w 0xb2e08a8e1b10fd 0x38322f7c9ff0589 0x21fc0fd88ad0c52 0x11442b341fb822a) (w 0x217e33a890a8f0f 0x7fc441c7ed113d 0x229e08a887f0402 0x1ae445382cb1125))) (q (q (w 0x22b461e88b10ce6 0x31c20fdc1fb0c6a 0xb2e23880751bce 0x226c1658c29111d) (w 0x20fc1ca8de10a16 0x36c07084a9094e 0x225c24a811510fe 0x18bc44f42cb83f6)) (q (w 0x7f410082cb0592 0x301a0fec11510fe 0x7f60fe87271536 0x35f441f833d1105) (w 0x45443f820103fe 0x20740fd8897092a 0x4564498a2d03fa 0x2ef2001c1330005))))) (q (q (q (q (w 0x310c25641fb892a 0x14d426141fd835e 0x8066fa82c883ff 0x15b2165c65f1049) (w 0xe2c3b2456d8716 0x197e1838bba8717 0x27423b2c4951bc5 0x18fc61f481d8202)) (q (w 0x20fe3208d44904b 0x37c243fc64f16dd 0x12546ef48838c4e 0x61e2178186911f) (w 0x2012449c63d11e5 0x19cc52b48058c5e 0x226e3398c26912f 0x196244fc63d1ad5))) (q (q (w 0x18dc53948a78c6a 0x22c635d8be6915b 0x17f2476c10117bd 0x189c2c945fd8bea) (w 0x23ce3248ce68b27 0x2aa24e7c3071aa1 0x18bc3fe49d18c72 0x164632785908ffb)) (q (w 0x318a4ffc62b1591 0x192c6ad4a2d8c56 0x241631e890494af 0x22a539c64718f9) (w 0xa8a044c089000e 0x1222045c2a104a2 0x167a150c48b0816 0x3282151c59b0c22)))) (q (q (q (w 0x1ae444d44898932 0x166e31488ac8917 0x28022cfc4231459 0x15ac5e7489b842a) (w 0x2cec4c28828915b 0x18cc6b788ac930b 0x2aa621e85ce945b 0x1a6c564ce0b035d)) (q (w 0x29b63148a6c96df 0x90a5ddc22b14b1 0x8ac31d82870d96 0x2fc36746cb9936) (w 0x15e4174802501d2 0x284c3ce86db0592 0xa9c317870b0e12 0x18ec2b582dd0002))) (q (q (w 0x90c08a822b042a 0xa9c365822b0e3a 0x45464d85af042a 0x16bc2e187188d97) (w 0x1aec3924bcf822a 0x2f9e11582e897bf 0x18545c18d2113ad 0xc2c08086690c26)) (q (w 0x124408984b8980f 0x15e2613c639075a 0x30a631782c91baa 0xb9261ec64b18b5) (w 0x160a18ac315062e 0xeb42c04317958e 0x236464d893e958f 0x310e2b58ac6987f)))))) (q (q (q (q (q (w 0x12cc1f0848d17dd 0x1f843b087d712de 0x318e08e815e98b7 0x188a638c94d18f5) (w 0x31f63398c7b8c96 0x1e1638b87850a55 0x328631c83ad0971 0x17d41cb85c10ae9)) (q (w 0x32a417443978c0e 0x334a673c63d1766 0x34862538cd38212 0x351609182af05d1) (w 0x86a6a8c2850bad 0x3f469647018e02 0x4cc076816c9a5b 0x40469e89d69ab7))) (q (q (w 0x35ae2ed82a29a7b 0x1a8e351869d0c45 0x35be31a863711ad 0x1ada643cc870ca9) (w 0x18f449c4db98bb6 0x23da6efcd6f11c2 0x4bc3ea4de19516 0x2cc46b24de3826a)) (q (w 0x16842db8b149663 0x1e1c2b04b158c8e 0x379e35c87248f0f 0x1332704c5110d31) (w 0x17aa705c6490a6a 0x1e743fe4e0d850a 0x2ab61bd8aac9c2f 0x1312667cccf0701)))) (q (q (q (w 0x2cda70dc04f00a6 0xee259bc64d0782 0x2b643f04e258eae 0x11ec0064ad98cb2) (w 0x1aec61e4e278902 0x38ae30e84aa9c53 0x1b0a4e0c1151381 0x45436346c3822a)) (q (w 0x1b4608a86d08d8f 0x1b3a364c1150d91 0x45438e46cf822a 0x1c7e08a871e8e3b) (w 0x1b3238cc1150e31 0x45437246cd822a 0x93e08a824e8dcb 0x27b25eac11517a9))) (q (q (w 0x45439c49ed822a 0x1d4608a87508e73 0x462002c1150009 0x4546aa4119822a) (w 0x223608a888c9aab 0x153208ac1151b89 0x1c6c3bf4dc589b2 0x1dfe367871c8e37)) (q (w 0x26e21d8c3b10b09 0x1b0c3704e2d8612 0x38c631f8de69c5f 0x1f52719c4710bd5) (w 0x250c00b800d0026 0x38de36884089c6b 0x119e23383ab07c1 0x28bc17486090b05))))) (q (q (q (q (w 0x38e63f187d70e66 0x6ba71dc2150591 0x2e9271ec27f04fa 0x13940c54ba5860a) (w 0x386c0b544e581ae 0x4fc3d14e1b827a 0x1c543bd84f68f47 0x4b6363812c9c7f)) (q (w 0x1b1e128825b06b5 0x390629185210ed1 0x12b2721ca1f0d6d 0xfda722c3a301fe) (w 0xae1d184ad0056 0x2d92723c1090955 0x4741734b658446 0xf42724c2a70c7a))) (q (q (w 0x8544a64e4b80a6 0x393e10a824a9c9b 0x37fa728c0f9106d 0x29643f14dff879a) (w 0x4044944a599106 0x196c60582489ca7 0x395610a8c709817 0x395e0b880c902e5)) (q (w 0x3966098813b0e79 0x263a72dc22b1521 0x171c4f64e5d8a12 0x39863048ac69cbf) (w 0x922731c23f05f5 0x8541614e658456 0xbec6a982fc9ccf 0x27f64fe85769aa7)))) (q (q (q (w 0xb12734c3ad07c1 0x854153824b14de 0x191c3574e6b8c5e 0x38963688e249cdb) (w 0x39be4b08dcb10b1 0x12da543ca870969 0x1643624e718246 0x2d4602c8b509ce7)) (q (w 0x39d612e8257053d 0x39de01c80cb071d 0x5ac07b80eb071d 0xac41828d3c9cf3) (w 0x39f628585629cf7 0x232416d8e5110b1 0x3042728c1f103ea 0x12546bc4e7f892a))) (q (q (w 0x12aa741c5091d03 0xcfc7374b7d96fa 0x16d42dd8333067a 0x3a161b389ec9cdf) (w 0x1ada743c5490d6d 0x3a262db85bb0a6a 0xda4743ce8710f1 0x3a2e2db85bb06c2)) (q (w 0x99e133826b0aed 0x1c7a135c6491d15 0xe02745c3350676 0x3e41af49b39366) (w 0x2702746c2d305ae 0xb12747c2a90556 0x4fc2a64e4d9c9a 0x3a4620d8417026e)))))))))) (q (q (q (q (q (w 0x1da5a2c3ad1689 0x4ac5b84e2f9c5e 0xd0c42c4b71876a 0x21e429e86b69d27) (w 0x39bc4944e9586c2 0x3a5e03a824a9cdf 0x16ec199833f05ed 0x1e8c1be42f78b6a)) (q (w 0x98412e85351d12 0x3a664948dab0c92 0x3a6e4b78a2f1689 0x1eea74ecbb31299) (w 0x1741e94e9f8e3e 0x3a8e2ea89ec9d43 0x2e9e55287a7174d 0x1b2a6f7c6db1bdd))) (q (q (w 0xce410a8d651462 0x18b42df88ef068a 0x3a96464894d1463 0x16ec31f853d0d59) (w 0x3a9446f4ea78b6e 0x25544d483090616 0x25842dc85b7107e 0x1af44a149a999ea)) (q (w 0x250a4d4cdf71352 0x26a441b86bd03ea 0xe9c25249a99bee 0x33ae67587f09bef) (w 0xf824f2c9e5158d 0x1cf256bc57515ae 0x21469b8a711cae 0x7c4409887910b2)))) (q (q (q (w 0x7d441b81f703d2 0x7340d280b69d4b 0x2bc46f389d50d26 0x16d42db85bb0d72) (w 0xe9a754c63f1cea 0x3ec256817300fe 0x3a9420884eb1252 0x3942755c1f5106e)) (q (w 0x2fd4199833f041a 0x1efc4bb8eab0d1a 0x258431585bf0bda 0x204c43c88591d52) (w 0x12140fb81e903e2 0x11c420b854f0822 0x39464a68ea51232 0x3a962e185c113d9))) (q (q (w 0x250a753c6bd1d4d 0x2c02728ce511a2e 0x2d9a754c1390f8a 0x78443c4eab872a) (w 0x7d44a18ea71d5b 0x85431782c49d4f 0x1d04509894d1d5f 0x232417b82a70702)) (q (w 0x20dc184830b11be 0x16ec35783611d4e 0x394433086630b6e 0x85470242f79352) (w 0xb1a330c62d0ad6 0x13b42ab49a98666 0x394615482c49c0b 0x2c22753c2110495))))) (q (q (q (w 0x2c2624c82b90282 0x3ac611683b51761 0x157a759c07507d1 0x8a43644eb58906) (w 0x39744944eb78e32 0x3ab272ec5b50d76 0x16dc2dd86b70a7a 0x8ac4824ead86c2)) (q (w 0x191c46f8955023a 0x1f8c3998ead0c96 0x3a22482c7d712de 0xd8448289370c92) (w 0x83474b8918920b 0x353e0838c551a9e 0x39744b085bf1299 0x20dc482865c9d13))) (w 0x24164a182f712ba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1040449724912705683),(2,19949194611137382822494212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,8117526773515532419205),(24,8154397711225463095432),(25,1351821),(38,19865591816),(68,109961364504713),(69,1450128),(77,118211795869897),(85,139104060407996),(99,124824616366432827151122451),(106,11437661434118532382758),(116,13208400238163494363143),(136,11437512784544503373843),(138,3456776136663468947104060695799192578456436740),(140,14647012062339038109700),(150,163424406791147737239764647940),(191,9224371956933029240979),(194,1013428127148531847),(195,1153060607123661005),(209,1035950524204638342),(224,11363716799950899027988),(236,1121523314164293729),(253,1139534415213011092),(254,8117526769116613157012),(255,1108009217821393094),(256,762617311147030284341212495908),(257,9445872513898264363165),(269,10773348927599370608644),(271,12081004709),(272,11544076420),(281,10847144912193109417990),(286,12819161239),(287,126455515504774),(295,1806001728584532012),(307,13134604253569890099245),(309,129207045185591),(314,76169374120719644240347284),(317,1013430877135978650),(331,11363757332347545362452),(333,16040902799),(336,123159329702032),(337,1071984270166769830),(347,70730683699002957085638806),(349,837769598330101906),(353,1387141674136010772),(357,548888),(369,1396149973036613654),(373,1396220891536605206),(375,3449161),(376,1121527164670107874),(379,2040043),(380,855785096552431766),(384,554664542999747723825853546654),(394,11437512783995016241190),(395,886458764233279464572287639590),(398,126035017979635242799349786),(404,981889732597473426),(406,11363865449525263376434),(407,136351858475061),(438,14757679017633627095070),(449,80273342496835),(453,224307217989731),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(459,1603336998251765833),(461,1459208065542299652),(462,1459221259950268420),(467,112163609419908),(472,108203214751035349178564615),(475,12027664488512367419398),(476,12027736546106405347334),(487,1035945575865450695),(488,963883583378350214),(489,1035941177416278150),(490,1035945575865442438),(497,195719848288309),(516,15053020595190753755202),(518,923326993851793540),(521,932334193106534532),(524,986377388634980484),(526,119860593524899),(545,12027736547755672788998),(563,12101501009351378804804),(580,117111411613843),(581,139104932700348),(602,1540282755446259734),(605,140751515803838),(607,828761848849604741),(608,122608969900183),(610,122060220711062),(613,118210990170247),(623,70728949673533180990472342),(625,140752589643931),(626,116010960257179),(672,1139531116677685405),(694,222108194734179),(695,75264266387692935362191542),(712,576949881706115761722038304918),(713,1896081970825044036),(717,544968543952085012),(719,14021128846212858519629),(740,13134644785966536564809),(741,13429788191944442740780),(743,15906472108),(747,1648378493358686254),(752,131407076245678),(759,36574359997394473670033444),(766,563016480049487932),(774,15906414764),(814,3080313),(815,1121500773102297223),(816,1603350193733673013),(819,136904768757944),(827,138003609215111),(849,1157556511042060466),(850,14647174191377277050886),(852,9076816020390526050482),(857,140753462083774),(858,1126030763625996447),(865,1751936540138848260),(866,100067236438150),(867,103915929854108),(868,1787965337157812228),(869,108202661339683947196882988),(870,1751958533056086060),(871,1823994134176776196),(872,1842008532686258180),(873,7748447747163028619411),(874,126035128903311657187844116),(875,109413622202535),(876,3800452665382795665430),(877,3383607),(878,21542830160),(879,8191210155471250104470),(881,3350793),(882,1769972931565568044),(884,990909030104211613),(885,3318037),(886,2629943),(890,3514649),(891,3547417),(892,3318043),(895,3318049),(896,14315123789751604518916),(897,3252517),(898,824256599485046934),(899,3350823),(902,3449129),(903,9187334333253817720985),(905,3547433),(906,14352044320389790793794),(907,14499618272979467206722),(908,1783483730447679532),(909,12876304794493026664514),(910,1819512527466643500),(911,1842030525603495980),(913,9224480046622218576019),(914,1153060609338491102),(916,3547445),(917,2548009),(921,3547447),(922,14942340130748496445506),(924,307041168527758110209454997532),(925,1108016365452378302),(926,129202415255684),(931,3547457),(932,202317387866129),(934,3252549),(935,3318085),(936,2804229396311583113222),(937,3187015),(938,3318087),(942,4612140922126490279944),(943,3481929),(944,3514697),(946,1121518367436087446),(947,126035018231867610875183154),(948,14610298737421724516418),(949,127243944051482240049889330),(950,103669890568996971143118898),(951,3318109),(952,1121531562716209305),(955,77682818922115706626941081),(959,262463237744553761983627837444),(960,3318111),(962,262472306053458110236139733022),(963,140752589652175),(964,80273342496875),(965,1544788004811014224),(968,3514721),(969,80273342496868),(971,900800198816596040),(972,116558031536260),(974,3416421),(975,3449189),(976,3481957),(977,999917329071923353),(979,2941225),(981,4353927056735005851686),(982,3481959),(987,1134987379439861884),(993,3481969),(994,101165338640517),(997,124826092412252981700476978),(998,963850593599782998),(999,819735405523927094),(1000,1035908187637710950),(1001,684627416702812184),(1002,1008886589873487968),(1005,4464643554372663975953),(1006,810728206269186100),(1010,657604719426961424),(1011,123709488275606),(1013,63475173286816934754680979),(1014,454896551270432806),(1018,69521167673649961752739993),(1022,13135468948546837192724),(1025,11437661434119002185778),(1026,1603340847750348853),(1038,99516071190662),(1042,16980582584),(1043,1878056574514593845),(1055,9187550532977523703905),(1060,76472860084835697019748486),(1071,1153060607593504972),(1075,8120770627),(1076,711649014467035166),(1087,8523224525002509770911),(1089,206716307021879),(1091,990910129816969369),(1092,138548934582325),(1094,419247152002633912475140212974032112369668),(1095,1121514519011123350),(1096,828761849185075337),(1097,1396163716932059167),(1099,1130504673687732372),(1101,544991083940454420),(1103,12617964804669589348377),(1105,1139548159443050557),(1107,206716307144791),(1110,1603338098971279413),(1112,139103322153170),(1116,1117012568181407864),(1127,1108007568822427798),(1128,10957888456720655335460),(1139,7268841412844082880644),(1141,881506399539432151564364980260),(1142,66498779207020608142491780),(1143,68726255222837),(1145,9445872502903752286414),(1147,1711436586065633340),(1148,139104932520089),(1149,12654997893409333985302),(1150,544975691784421384),(1152,1053966022829768839),(1153,9445872513899875238061),(1154,1058429481758998591),(1155,1116972980930379896),(1156,119860996194508),(1157,1153060609606779084),(1202,12618036868861838114889),(1203,779213455781740692),(1204,35062058772539289297477652),(1205,3023205),(1206,118211594543302),(1207,3383639),(1208,9445859000901500125390),(1209,1481735960290443286),(1210,886458764233247921232484286486),(1211,3416445),(1212,13023964333070359429180),(1213,113260906021007),(1214,1071984270166614182),(1215,140753462083795),(1216,66498963570875804693971084),(1217,1540282755446104086),(1218,109961364504585),(1219,138003474981012),(1220,9445872506202152935572),(1221,11437512784544503603222),(1222,11437373172956055117855),(1223,140754468831452),(1224,122060220809366),(1225,118211594150041),(1226,6936791010669057171596),(1227,954847243776589854),(1228,9224218816401206665373),(1229,1013428127551529110),(1230,959382182841196677),(1231,1130520617948717189),(1232,3121521),(1233,37783433390989184003178576),(1234,93091568025196665124397081),(1235,981885336094474395),(1236,11364045593509888409620),(1237,139104932954332),(1238,8707854093673298853940),(1239,13208400242012121243718),(1240,990909030104211609),(1241,20737146940),(1242,140754468700348),(1243,9445872506751908733125),(1244,136904701452472),(1245,1139534415548293293),(1246,139104933036264),(1247,139104932913353),(1248,262474420603587145679784525828),(1249,968372885997912094),(1250,810730402070560798),(1251,12654997915952208199718),(1252,2548021),(1253,828762947891486870),(1254,828762948696793238),(1255,76473745623137274023026850),(1256,15237506057473788264470),(1257,1013427028241260745),(1258,140754468831420),(1259,7859141737249454194841),(1260,139103322210492),(1261,84122639171612),(1262,1112492474403037332),(1263,990909029768831124),(1264,109959552278600),(1265,11363739315200122454036),(1266,111527760786503527257792585),(1267,118210788843670),(1268,819739254820618292),(1269,23958749264),(1270,262470492037476332793191841836),(1271,140754200223928),(1272,140754199961781),(1273,846777897163399315),(1274,118211795779732),(1275,7933005284632488460420),(1276,206716307161189),(1277,136904768676024),(1278,4280131069392286171172),(1279,114861087508179586625601596),(1280,544965795038658580),(1281,120960709206164),(1282,855785096552530070),(1283,1153060607593455764),(1284,9445872513899069612189),(1285,86321931657268),(1286,1139527817807241364),(1287,9335106447525834768546),(1288,905324690440110215),(1289,3416373),(1290,1121518367436087431),(1291,959379434061930643),(1292,1153060607123431581),(1293,206716307161141),(1294,9334881264245931221140),(1295,1053947328447479970),(1296,1153058409375260853),(1297,990909029164671124),(1298,66498779274588898083504276),(1299,139104932921528),(1300,1153060607592603709),(1301,3449209),(1302,4464634540026113851445),(1303,3383655),(1304,563006585048588341),(1305,950360688727212182),(1306,13171506750016075644966),(1307,905324692453400711),(1308,828762948696850582),(1309,9076626847212990808115),(1310,139103322153148),(1311,140752589553823),(1312,1013431976714674377),(1313,120960573808661),(1314,9445786931761113522373),(1315,123155772080153),(1316,689133764974657566),(1317,1153060607929000084),(1318,37783433413511580723413052),(1319,86871619936280),(1320,9076816019291618558130),(1321,959379434061930644),(1322,101716906410039),(1323,633896030465745288230809731234),(1324,544991083940331556),(1325,117658213949526),(1326,905307647808536721),(1327,27918172240),(1328,100066162122806),(1329,14020520860264573075516),(1330,1121498015665127448),(1331,162732620169241),(1332,1121512867863363608),(1333,14228373601),(1334,4464643523582647222292),(1335,2531625),(1336,905324690708570245),(1337,76171551124778208997392574),(1338,13208400242012121096262),(1339,905307647808536711),(1340,609136020754357694537387278470),(1341,83566440783896),(1342,15385147574505182036028),(1343,83570735882264),(1344,85772108308504),(1345,11363716799950899028004),(1346,1108009767845666994),(1347,846826553811796067790277361686),(1348,11990861078954968186946),(1349,13134635787014290317348),(1350,1121496924677243028),(1351,968373436358566035),(1352,11437512784544503603238),(1353,9335106447525364908189),(1354,74355727132375417971966087),(1355,71334740861516985945653381),(1356,13577943186409673687120),(1357,3481897),(1358,9224412492627606724791),(1359,3121495),(1360,12654997889560707645462),(1361,8560226109437798129797),(1362,162734499340326),(1363,616568495512473054213994610712),(1364,15906209933),(1365,100063947628598),(1366,999912928475078810),(1367,963857191877664901),(1368,138000387637410),(1369,1711436586065756205),(1370,2695465),(1371,360328107061985288),(1372,436889300727283720),(1373,140754200363239),(1374,1477220814650114073),(1375,900805689260318729),(1376,846777897297813668),(1377,1477234008990990361),(1378,1477234008990990404),(1379,108203214782563297027350601),(1380,1067474070583615636),(1381,8633927506343123763357),(1382,141303955292260),(1383,1130506872711053460),(1384,75566055071195379098968221),(1385,990912328638914717),(1386,2531609),(1387,287234733838021518402490253380),(1388,36574359997405470128652356),(1389,2924841),(1390,1121499673590669445),(1391,828761849185280148),(1392,70728949673531531723030678),(1393,67404108413587084887031944),(1394,118211594469526),(1395,1121499673590669476),(1396,1121500773102297238),(1397,26297162157928486757777430),(1398,1108016364915245215),(1399,1396163716931960863),(1400,1153060609338491070),(1401,10367592616121956859924),(1402,11437512780696078565398),(1403,999886538451083406),(1404,846844682976043694841674383382),(1405,12618104419006816870422),(1406,1121531562716225717),(1407,8117414164280441471121),(1408,8523395679379461947524),(1409,1333121018595950600),(1410,8117414156583860076691),(1411,14020088509750529458227),(1412,959367336615452819),(1413,7859137221553789517971),(1414,1108016365116547231),(1415,11363748355934951743508),(1416,554659404659050865896937603208),(1417,7674534665130284777605),(1418,69823804902881143901438114),(1419,136904768413849),(1420,138548935098465),(1421,15638249545),(1422,8117553784115361456276),(1423,11437512780696078565407),(1424,7010478906672111837326),(1425,14020088513050675290204),(1426,1108007568553975958),(1427,21476401212),(1428,14020088513050674896941),(1429,6494042135699504857224),(1430,7674552683927042113669),(1431,1135011022027194523),(1432,309520072655074539185241554980),(1433,140754200363223),(1434,9076811512392852299974),(1435,1040455223679312073),(1436,118210789040275),(1437,109960826658825),(1438,9445859000901164318879),(1439,138001260150965),(1440,9076694401758298259591),(1441,828761847171096613),(1442,886468435639804851462169239590),(1443,1544774809060671496),(1444,1121531562649264312),(1445,123709488251030),(1446,1153045213625295005),(1447,995397782700515474),(1448,101166278189191),(1449,828761849185116293),(1450,23958765676),(1451,13208422764408774385734),(1452,1153045214430601417),(1453,1153060607928934601),(1454,1153060609605869629),(1455,140752589652127),(1456,1153045214095081631),(1457,609136019573626447386241278105),(1458,9076870067985173766183),(1459,117111142907997),(1460,6936804533563037032601),(1461,59378527404049),(1462,71937838568131166416920721),(1463,9445872497403911970964),(1464,886468435639804847611730771975),(1465,3088727),(1466,36574286151890077655572502),(1467,13208765037979984740390),(1468,36574359997413167649669142),(1469,954849442934202502),(1470,7221082576900328431832661941305380),(1471,846777897163235461),(1472,9076843046387410083975),(1473,959382182505652377),(1474,4612235521360850026576),(1475,1477288985042165768),(1476,1477220814515478536),(1477,8781690634858913120422),(1478,968391031027835033),(1479,1153051811836035277),(1480,1013430327111630998),(1481,123709488152726),(1482,8523224525002509566087),(1483,8301940153461154889864),(1484,108203214782563296289038374),(1485,8191210148874180280465),(1486,5030552625516973389041000359534712),(1487,1135011021691650204),(1488,9076874545743393079471),(1489,633901773306132834036647108770),(1490,9076622342514455814294),(1491,4353927053986092195878),(1492,8523251547150365376687),(1493,7932955736241568268438),(1494,1126035161672564847),(1495,8117414159882394960005),(1496,13208413748962578186278),(1497,13208332683068834390054),(1498,11879694501),(1499,71939277553794800009076881),(1500,4989928379747692025207719558480007),(1501,238051180077092),(1502,1139534415078768788),(1503,959382179284066437),(1504,828762947421675668),(1505,1135007172124975158),(1506,1135017067729715261),(1507,93701196861107062708822038),(1508,100617461948569),(1509,9297978755151536250903),(1510,633899657686097121724998107295),(1511,14610321265866765189166),(1512,1657393389127671825),(1513,77380587615845130821877918),(1514,8052963399303364416785811996065796),(1515,122407650373614628820762655),(1516,98966516506685),(1517,16912425077),(1518,7859263343234412232836),(1519,1139545961628704990),(1520,12080586869),(1521,77380587633867777950523602),(1522,9445872506751908749522),(1523,11437512807084491948054),(1524,6752319063033396625460),(1525,11400610314489684574244),(1526,1108007568553951367),(1527,990909030103941189),(1528,1747438441694011396),(1529,8117414170329366110356),(1530,15385147566807594008612),(1531,1477234008990973960),(1532,1153060609338359998),(1533,24698019948),(1534,15906152580),(1535,1603350193733673028),(1536,15053020599039849799746),(1537,1612345298226110519),(1538,3014763),(1539,1153058408100176025),(1540,11437512784544503349267),(1541,545000433882808328),(1542,1153060607257723039),(1543,9445872494655266652190),(1544,1139534415078768836),(1545,15906611372),(1546,846776247694557221),(1547,1153060607593251003),(1548,7674777876553733906572),(1549,881451091441475228111125119037),(1550,112163609419941),(1551,1108003719927611551),(1552,8301958157414907936913),(1553,13208400238163696074807),(1554,9261373532570748764310),(1555,12618036865012607426579),(1556,30528992813381748808515604),(1557,1139527817807634633),(1558,990909030104211589),(1559,1657380193578819621),(1560,111233277801779259087855624),(1561,11437512798288398925831),(1562,7674750854955835465861),(1563,579421832369903868308970676357),(1564,24696938576),(1565,74357719556396108056346774),(1566,1153060607727427743),(1567,108207347366689597001867360),(1568,1711506404651393084),(1569,108203214782563297228677193),(1570,66498779337645890406359197),(1571,1711436585663029340),(1572,990910129817165981),(1573,968387732626989206),(1574,14020088509750529458235),(1575,1126030763626258622),(1576,117112082825237),(1577,122060220809414),(1578,9150431836806692667540),(1579,13134604257418381795333),(1580,1040453574143418569),(1581,62644331958884155222837902092037333062),(1582,1603345246199783460),(1583,1711436585662906427),(1584,126035128903320456032649284),(1585,10330568524683177787400),(1586,36574359997420865170718788),(1587,544994935452770340),(1588,1135029716073283614),(1589,1459210814321369092),(1590,11437841578103627202598),(1591,13134604257418516668484),(1592,119860593524836),(1593,990910129817288852),(1594,1477224663142154265),(1595,12101501004952929615880),(1596,108312969494662),(1597,1126024165750923442),(1598,1139534964633034930),(1599,162734499110917),(1600,93696104699460626273189897),(1601,25300336648),(1602,3088713),(1603,36574359997405470128635912),(1604,13134824938198639878212),(1605,76170591758968490734878868),(1606,8154420226473410658320),(1607,9076653868811560337447),(1608,579421832775745762476176982148),(1609,1153058960071049279),(1610,13134604253569890156549),(1611,981902380337037398),(1612,968389382095954055),(1613,1612349146651205687),(1614,4612140935871996657717),(1615,959382182773817476),(1616,12618036865013211799574),(1617,9335174026259391226018),(1618,8634058124478226432197),(1619,70730204187254127261712532),(1620,2941239),(1621,10957888452872163065892),(1622,122609976639518),(1623,1071984270166999238),(1624,968375087236792479),(1625,139104932954300),(1626,9187437916045448609925),(1627,202318528946256),(1628,9224480044422792798398),(1629,1008921229187940551),(1630,140753999061214),(1631,103366442524835),(1632,1130504673687797908),(1633,9076798001593969074199),(1634,1153056760510529659),(1635,959366236432547868),(1636,15385107034410947723332),(1637,1612345298024710199),(1638,6936791021114417692820),(1639,4353710857561391382550),(1640,9445859002550767567054),(1641,7859209291242790887558),(1642,968391031363379333),(1643,14020088509751603462235),(1644,8560226109437932347527),(1645,74357498236005667501949062),(1646,1884387),(1647,959382182505652371),(1648,162734633574436),(1649,162738794717239),(1650,1139528917520589001),(1651,255046176679795867854066466838),(1652,1396198901773951014),(1653,25569378412),(1654,589329584920792348176835461254),(1655,8117490733720443977873),(1656,579420320474669516182225436829),(1657,950362887616102541),(1658,16980582632),(1659,619044377362246517613625983134),(1660,136904298635417),(1661,130305551278212),(1662,1396172513025081391),(1663,93696104915636158038458375),(1664,887310291930628229),(1665,936845489248256133),(1666,14698602694),(1667,14020088513050675347509),(1668,1076486768202145926),(1669,1076488417469587590),(1670,4746640984655217755168260771561623),(1671,36574286124867380379779103),(1672,1153045214564835529),(1673,1153045213558153375),(1674,1139547611433017528),(1675,16711950520),(1676,905324692319182981),(1677,77380587579822930671272098),(1678,1139547610023387289),(1679,9187437916045448609949),(1680,66498779337645340180627590),(1681,633900867054688160109261545606),(1682,139104060448981),(1683,9482630857770965188758),(1684,9076798001593969991833),(1685,16040648871),(1686,828761847507329157),(1687,202317388062737),(1688,63778253305456582278062212),(1689,609136020496080754009288392838),(1690,828749752879349895),(1691,828749752879423623),(1692,101165338624135),(1693,959377234770362533),(1694,7859141737249454104708),(1695,828761849185075332),(1696,13614228611633731125286),(1697,1153058409375654072),(1698,11437512798288398827539),(1699,6789108968389319204997),(1700,6457112614357020278920),(1701,55012286721138311180648582),(1702,1108003720128938134),(1703,402935533269171487990360355663461355814937),(1704,1648378493358686247),(1705,74357424264358697190703278),(1706,3813588059840100953665745196412329075820142596),(1707,292187098531859830809033228310),(1708,139104932839614),(1709,968375087102369939),(1710,15385327720139007500380),(1711,126455716831366),(1712,9445872506202488479932),(1713,15237542077474378661910),(1714,13134604257418516668452),(1715,67405731727066671241920652),(1716,1153058410314768537),(1717,1044962120431952038),(1718,554009278781251606),(1719,117659958976631),(1720,10604380257),(1721,3088695),(1722,544969643463712790),(1723,8389435445),(1724,120960574963845),(1725,544758000333941088814342766726),(1726,1139527817807241369),(1727,127008023134415),(1728,123709487759507),(1729,11363716796102272589844),(1730,1139528917520195737),(1731,10604445793),(1732,981897982155882520),(1733,206716575621238),(1734,990909029500035205),(1735,1067467472507117710),(1736,959366236768223379),(1737,1013431975909367965),(1738,77379554490082365961134230),(1739,9335178536458907009183),(1740,8634089656273023344775),(1741,1108007568822427783),(1742,990910129817165977),(1743,135804451725460),(1744,1044962122311262409),(1745,689133216293068933),(1746,1153052361591742654),(1747,846844682976075229385384714262),(1748,544759511306613043529272934533),(1749,118211795476633),(1750,633901773896631326170330546338),(1751,716156463324659847),(1752,9150404814658434416788),(1753,1040449725517054102),(1754,549711270947250233615007760526),(1755,228706539716724),(1756,9224480049371601682607),(1757,6789217068525815013509),(1758,1153045214564835473),(1759,9076838540037729075366),(1760,999917328065290393),(1761,1022440824767094985),(1762,8265145769249180598430),(1763,968373436022988947),(1764,1153052361591603359),(1765,9335178530960543547549),(1766,126035128903311656718057517),(1767,101717040627765),(1768,1153060607928737949),(1769,139104932921559),(1770,2924853),(1771,120960574455955),(1772,117112082899092),(1773,1108003719927685270),(1774,4990047236500344315685013342699654),(1775,136353804632183),(1776,940942028867043206284452528164),(1777,8264857501485405077600),(1778,1139528917520588948),(1779,1139547611433124062),(1780,140754200355017),(1781,13208945181965079560262),(1782,1040449725718405270),(1783,20871364668),(1784,206716307144759),(1785,136904298651829),(1786,84122706968597),(1787,8117526774615245389956),(1788,16712007905),(1789,1013430876397756575),(1790,139103322153108),(1791,74357461301979076927676551),(1792,136905708339425),(1793,84122707066889),(1794,12987070831177568575568),(1795,9076766473646994022553),(1796,9335178530961348853917),(1797,1013428127752831126),(1798,202315508604967),(1799,1013428126947401881),(1800,13909408040910829879332),(1801,12618577314011262107670),(1802,5071211539350342587899841140637718),(1803,15385971725539402489876),(1804,9335065929424987136153),(1805,999917325045104775),(1806,1130524467044843668),(1807,11474406299083423367206),(1808,950360688592978068),(1809,13909376486572957155350),(1810,252563344724350999821138575364),(1811,8634089656273022886021),(1812,1139534415682527391),(1813,1022438075987951764),(1814,1121523314298642585),(1815,178283313818643190094904737796),(1816,139104932970718),(1817,202317522280521),(1818,1008926177124515936),(1819,262470492037476332790507159556),(1820,113945612425732782721122326),(1821,11363716822490753155092),(1822,1067474069576982676),(1823,262472305979671133941301526556),(1824,119687567288493311217205314),(1825,619044377362300580600430821538),(1826,990909029500002437),(1827,8117526774614708363397),(1828,11437373172956055117849),(1829,963883583378350217),(1830,11364252759093217239090),(1831,162734499340296),(1832,11363716799951167463460),(1833,129204764221589),(1834,981897982155071525),(1835,101165338615944),(1836,1058446528014901380),(1837,11437512807084961751093),(1838,16980467937),(1839,2535571103424878000936832075251758),(1840,108203214782563296289038387),(1841,609136019573626447386241253510),(1842,162734633574408),(1843,1387164214594281492),(1844,12101528030949210136644),(1845,454896551404675080),(1846,1153058959534121150),(1847,15771082805),(1848,103367511432038389123571731),(1849,100067236438167),(1850,1925297),(1851,7342691439533838475398),(1852,60150036978056947540492422),(1853,959367338091815044),(1854,9445746397715535364253),(1855,1139534415213011140),(1856,120960709206149),(1857,1139534415213011077),(1858,2150158270771006118244577152786476),(1859,75566940595984506878935070),(1860,15772426349),(1861,1842030525804879918),(1862,623978001639660807331530440857),(1863,262474420603564631530274086916),(1864,8670978643567848923287),(1865,129203086270525),(1866,75566940595984507548983326),(1867,162732620152857),(1868,129207717519513),(1869,124825944770734302247329830),(1870,13208927159319158923302),(1871,1652879341253935148),(1872,1035941177416278183),(1873,2251609940426824538008949281472556),(1874,269902968825080357342314709038),(1875,162734499274760),(1876,69823657405488647707549849),(1877,117107921231941),(1879,1387164214594281522),(1880,13208413748962578325511),(1881,1477224663142137881),(1882,1013431976714641553),(1883,2150098843603716468584701136879620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc12b850b1a9d 0x2164464892905ee 0xe040f58333067e 0x1c4c3a389051a9f) (w 0x39744b0865d0fc6 0x20dc4a182f712ba 0x18145598718920b 0x18c6a282e90d92)) (q (w 0x399408e822b00d6 0x24dc46f895506c6 0x18c4324864b0c8e 0x16ec1b082870d6e) (w 0x189447f85ab0b6e 0x1c4c39989050a3e 0x179c3ec89770fc6 0x20dc32e87df0f86))) (q (q (w 0x250c72e89611d12 0x1a122d5c2f712ba 0x353a482c66f09a2 0x19743f187130e8e) (w 0x257472e8961106e 0x16ae2d5894305ee 0x16ae2d581f5106d 0x20de089811b0da1)) (q (w 0x353e33883390d0d 0x1b22744c3410701 0x108c2f24ead875e 0x1f644bb85c50d0a) (w 0x16aa75cc7df0f86 0xbc2564e539ca6 0x3af603c8dae9d77 0x3afe11180610491)))) (q (q (q (w 0x192c2d5816f05fe 0x3b045a98e589d83 0x195c3f187131ca6 0x18d472e89610c4a) (w 0x16ac18282f712ba 0xfc42cc4e598562 0x95c7328955162a 0x16e413088ab0b6e)) (q (w 0x8ac74e43f180c2 0x246472585a112aa 0x16e420b85b707e2 0x305412343f1895e) (w 0x2554285822b06be 0x184c30a8647094e 0x95c0308ebf07e2 0x1f8c3898e5304c2))) (q (q (w 0x189432b87d7145e 0x257431a8e5d12c2 0x24a472c88df05ee 0x95e72985ab02d6) (w 0x13ac2858e930d19 0xfac4a684ad0b7e 0x16842cc805b07a2 0x18942dc84170b6e)) (q (w 0xb8a1f8c2f712ba 0x25541158aef1d2a 0x12bc2db85bb07e2 0xd0c58343f1821e) (w 0x142c115885905d2 0x191c253895509d6 0x24a473983f10c26 0x394c12e8257021e))))) (q (q (q (q (w 0x1f644bb87e30e66 0x39744b086250cae 0x237c17b895d0c6a 0x253212bc9431cb2) (w 0x232472e89611aee 0x16aa12bc2571286 0x250c12b89371d32 0xfc6448816884af)) (q (w 0x19743f187291c99 0xa9c17b895d0c52 0x1c1415282008b73 0x2a94125822300c2) (w 0x2324314894d042a 0xbdc4ae85ab1792 0x16ec32586b71d22 0x16ac12b854f0b6e))) (q (q (w 0x19743f187130e52 0x1adc2a682f712ba 0x106c2db85bb0c96 0x95c2a784af082e) (w 0x7a443c420186c2 0x95c2d58bc9082f 0x232473783809157 0x19743f187471156)) (q (w 0x80617b895d0402 0x191c16c8ce312a9 0x372c49448ab8c2a 0x16ec0f8885906ae) (w 0x16d646482570b6a 0x90c00f81f71c5d 0x2dc45a28e651a8a 0x1acc4aa851f0456)))) (q (q (q (w 0x23fc2db85bb1cda 0x1ccc31a85ab02ae 0x28bc4b787e30e26 0x80446f865d0fae) (w 0x23fe12b82f712ba 0x1cf405c807d1231 0x155c6c8846508e2 0x6ac04684eb0a36)) (q (w 0x7140e681cb034e 0x16ac73a841b0822 0x22aa0e2c2570a9e 0x237c32e87e30e26) (w 0x73617b895d0402 0x32f428f81c506f9 0x7dc42c8813039a 0xd841c083330686))) (q (q (w 0x98412e86c111fe 0x1e443f187470a9e 0x394c100865d0fc2 0x95c17b895d12c2) (w 0x4a44c18892838b 0x16d40e241cd8a4a 0x226c4a641c59192 0x97617b895d01b6)) (q (w 0x71410085b911bd 0xdfc401816c84c3 0x97413082a70b56 0xaf418787e30e66) (w 0x80446f86291be2 0xbdc4ae8635038a 0x80609586c8838b 0x160a118c23116e1)))))) (q (q (q (q (q (w 0xe0212ec283050e 0x10463f182618e8e 0xbde17b895d0cba 0x323a20dca8f0e79) (w 0x7a474345b5854a 0x24dc32885b70b76 0x16de12b8361038a 0xbda2dcc0ff02dd)) (q (w 0x9ac17b45b78b6e 0x16dc46f81c5126e 0xbc03c841a84d7 0x5ac43c88591026) (w 0x2e340f481f103ee 0x71449b85ab1252 0xbde4648e5304ae 0x16ac17b8139082d))) (q (q (w 0x39bc12b81c5126e 0x8545dd41c584d6 0x1cd4108871c84af 0x18c08d815e84d7) (w 0x114025824880c7 0x11142f5411b8772 0x14f471442f7889a 0x106e09586d0882f)) (q (w 0x8fa222c6bb17f1 0x75c226c0570526 0x16de38283790b57 0x16ee42287051079) (w 0x91a2dbc53d0b6d 0x19c4343473d8096 0x233420b88c09007 0xb0a409c8b510c6)))) (q (q (q (w 0x374242cc215067a 0x20bc40c883b0d76 0x105c40d48799042 0x2f2443848ab9046) (w 0x28e410384de9193 0x237e0e283050562 0x2b7c11d80ed0fa9 0xac446f8a391b76)) (q (w 0x1c7246fc93f060a 0x1f43db48ff855a 0x3e41828a1c9233 0x232646488d89253) (w 0x200a49bc3051471 0x8ec2ce4943866e 0x74011824a929b 0x20ec18288e292ab))) (q (q (w 0x24de158893692bb 0x2586107833b0585 0x17a250ec09f00bd 0x21ca2f4c249050a) (w 0x28e646d893d082e 0x39425a2c64b0605 0xdac38c4b718672 0xc6c3e5436586ca)) (q (w 0x1814342431b85ca 0x323e02b823e982b 0x32f60eb84610d6d 0x91a39ec0450e79) (w 0x1cf425c80470082 0x102421485ec8e7b 0x81c17d4ce39802 0x19c1f24d918412))))) (q (q (q (q (w 0x8ac2c34dd1875e 0x38a609d87b68b0f 0x2f7a464c8c9105d 0x3022726c6470bb6) (w 0x841234c098246 0x91e6a286d1004e 0x2912131c1c504c5 0x71415b4a45838a)) (q (w 0x2a4e0e28a92856f 0x287a565c1c51595 0x7145074a1f838a 0x2f360e28bcc941f) (w 0x137a5d1c1c51745 0x71457044df838a 0x360e2800c95c3 0x5a009c1c50025))) (q (q (w 0x7144804017838a 0x329e0e28ca69203 0x329261bc1c5186d 0x7146784ca5838a) (w 0x34360e28d0c99e3 0x273a651c1c51945 0x71464849cf838a 0x295e0e28a569923)) (q (w 0x15ba6d6c1c51b59 0x71468d456f838a 0x36660e28d989a37 0x390a713c1c51c4d) (w 0xab43e541c5838a 0xc6e156831a9c87 0x4b210dc2690435 0x1eda096c2cb017e)))) (q (q (q (w 0x34e40b68269825e 0x390e3388e429ca3 0x1f72464c8c91181 0x2f2441e4e53801a) (w 0xd9c38e4e59908a 0x2fd45a1868c9cbb 0x10f471e85ce9687 0x1eda71ec1af0d32)) (q (w 0x36640068e6f802e 0x38f273ac47d08ee 0x3e4743c3570ce6 0x3a4e30b86ac9d23) (w 0x19543ec89771685 0x4c7294b438b7e 0xdec1314e53802e 0x29c6da81d69d2b))) (q (q (w 0x23401e40a7826a 0x3a6619f868c9b6b 0x39be00680131cdd 0x3a7619a833b0e39) (w 0xb5a75fc1f30ff1 0x75a760c209040a 0xdec3594ec38536 0x11dc23e841c9d8b)) (q (w 0x7844c688209d8f 0x2542e74ec986d2 0x3b2e0d786990126 0x36e6323837b1b71) (w 0x15ea766c5d10d65 0x7943fb4ecf8b7e 0x24c0bc82629da3 0x3b4e54981af0356))))))) (q (q (q (q (q (q (w 0x98a455c8ab1075 0x15321b7c37506de 0x3b565fc8af108ba 0x3400b80130031) (w 0x3c408187d29daf 0xdec5654ed99032 0x150c2a58e349db7 0x38a671488e29dbb)) (q (w 0x3b7e19d82190589 0x175c6a883671521 0x3b8e05080b49dc3 0x1f52772c5d50bd5) (w 0x394a773c141028e 0x98a774c5310a76 0xf8236fc36f0dbe 0x5044834eeb8846))) (q (q (w 0x37742ce4eed828e 0x3bbe28f8bac9bbb 0x3bc616a8a0f04e9 0x69a779c29b03a9) (w 0x1ae44da4097812e 0x3bd62df88c2936b 0x3bde23d84811171 0x26661318ab11331)) (q (w 0x22e24e3c9c7113d 0x10c42b14ef98a76 0x1aec29e890b0d26 0x150c45c4efb8ce6) (w 0x2da61ab8b689dfb 0x1ada77fc3a90979 0x4bc4394f0186f6 0x2b2c16d4f038f26)))) (q (q (q (w 0x173c6594f0581f2 0x17442cc4f078916 0x175411785829e13 0x397e2e28e5e845f) (w 0x5a785c12f0fb9 0x1f72786c4ff0a1e 0x179a72bca711cae 0x1ada787c5ed088e)) (q (w 0x2d1c44f4f118bbe 0x17643238bde968f 0x14bc29c88b89e27 0x3bf62a58efc9e2b) (w 0x1ccc3d68e6105cd 0x18f465087790eea 0x35646f383610ba2 0x4d41344de78c7e))) (q (q (w 0xffc22783d484d3 0x17441514e6187f6 0x75c14d86b69e2f 0x2d065a0838e9e33) (w 0xfda742c3631d09 0x1e2c4b24f1b88b6 0x1bfc38e478b88e2 0xdd61ba83028dff)) (q (w 0x237278ec52f1171 0x6a278fc6390c7a 0xde43874f2182f6 0xed41d98e368e1f) (w 0x3c5e1d48f169e47 0x22e236ec6dd0701 0x1dfa792c4fd0a1a 0x246a3bfc36306ce))))) (q (q (q (q (w 0x3972793c94516b6 0xdec5784e5d86c6 0x2762794c6470bb6 0x1a5a795c5111526) (w 0x2a8425b4f2d9526 0x3cbe0398b889543 0x8542bb8bbb0f49 0x1b6c18d4bbb8ad6)) (q (w 0x1abc22e8bf88637 0x1f0c7194f318ce6 0xb0c51487fc9e67 0x2b3e0198ace9e6b) (w 0x57a563c639158d 0x8a45504ad595aa 0x43c25b4f378256 0x3cee02c859c9e73))) (q (q (w 0x75c0e78531134d 0x3cf6152887e934f 0x17dc2f98e1f05d1 0x3400987969c3f) (w 0x14ec6ca4f3f802e 0x3d0628286969b2b 0x3c5a7a1c1f700ed 0xdcc74a4f178446)) (q (w 0x3a5609b816a86e7 0x3d1632283090cd1 0x2a4a7a3c4790169 0x179a7a4cd1b0bb6) (w 0x176c68d4f4b8f7e 0x3d261ac8f489e9b 0x242a7a7c5e115e1 0x3d463498b8f971e)))) (q (q (q (w 0xa7a5aacb551ac9 0x2ec7a9c0b5051a 0x3d5e1b782b69eab 0x32c0bd8c370219) (w 0x1734139827f035a 0xc2409b8170986f 0x3d6e3678e9c9eb3 0x30f25e0c3091781)) (q (w 0x2fa40b84f5d9dba 0x3ca45494be994e2 0x1a5a7b0cb6f1ebf 0x10c44854f5f9ebe) (w 0x3d8e0918f5a8863 0xd6a7a7cf311e9d 0x10c43494f65863e 0xdd611b83748863))) (q (q (w 0x254a7b3c3951ba1 0x16bc2d88c0513ca 0x5d626b817492a7 0x255426bcab517ed) (w 0x143477449e5803a 0x2ad635f85670aca 0xda41b586a506c9 0x1a962e98ea286d7)) (q (w 0x4dc751cec30d69 0x3c742b04ec386f2 0x3da610782c49e3b 0x299a7b5c5d912fd) (w 0x193c1ba4f6d8e26 0x3dbe033824886eb 0x2dea7b8c079120d 0x190c68a4b7b81f6)))))) (q (q (q (q (q (w 0x2ab62a58aac9ee7 0x37c26a2c63d1a89 0x18f46044df18c52 0x70631481c09813) (w 0x310a516c6271459 0x192c0e24c438c72 0x396e31d8e5a838b 0x12ca717c2cb1c5d)) (q (w 0xe1c7124f758c6a 0x161e31d85869c4b 0x2c8a594c62d1651 0x18bc76f4f778c4e) (w 0x3b3e3158ece9dbf 0x341a4cccacb1331 0x18b474c4d078c5a 0x2c8e3158b229d33))) (q (q (w 0x3d72117c63b045d 0x18b46e64f5d882e 0x3a6e31c8e9a9b9b 0x3aa2118c63d0461) (w 0x3c05345378a6e 0x397e2d68e5e814f 0x3c8a752c5ad1d49 0x18ec70f4ea9870e)) (q (w 0x1a962d786a49c3f 0x2de26abc6391aad 0x18945264b798c6a 0x3bc67608ef0949b) (w 0x3cda550c63d1541 0x189c56c4f238c7a 0x3cde10a8ce095b3 0x2d0a671c38519c5)))) (q (q (q (w 0x18f408a4b438c4e 0x35ec0038bfc822b 0xb5430d86990c42 0xd5c08382db0a2e) (w 0x1a4c3098be297fb 0x1afc334860f0a12 0x29e20a80a69af7 0x338a5ddc62f1775)) (q (w 0x1afc6f44ce3980a 0x2fe47268dac9ef3 0x3dee03a8c629c9b 0x3df62de85f30f55) (w 0x38de236806f1c6d 0x3cda4e4c9c91cb5 0x186c1814f379536 0x14c477c4f7f8c1e))) (q (q (w 0xdbc5cd86de9df3 0x2e6e654858486df 0x38de1f08e3707c9 0x3e062a585d9176d) (w 0x74a74fce9f0bad 0x84c1644f8382f6 0x3c763c38f1c9f0b 0x3c94688c5391a21)) (q (w 0x1aec48d8f271e3a 0x7d440c4f1d928a 0x18245754f2583e2 0x271e08e863d138e) (w 0x3c4226bc4d70495 0x3d1a788c54b06f6 0x2b3c7044f278146 0xd5c2888ac9035e))))) (q (q (q (q (w 0xac409b83f0959f 0x14c42b043f1860a 0x11dc6fd4e0989fa 0x283c60b82629bf7) (w 0x3d1e00b8868982f 0x3cd2785c1351e15 0x3cd610a8a130f3a 0x385a3f5c4990fd5)) (q (w 0x3d2e7a58e179426 0x251420b81e110f5 0x19924dec64f137a 0x144479a4f878d7e) (w 0x7ac125884d0e16 0x248448686bf00ea 0x26f27c4c2151256 0x2a4c24549bd83ea))) (q (q (w 0x21c44288f291eba 0x34927aec6b9113a 0x3d745c7c509171e 0x19cc35c81e103d6) (w 0x38246384f5d9f12 0x159c3c38873030e 0x24f435f850903c2 0x3d762d18f5d1246)) (q (w 0x21fc5ce85cd053d 0x2543108499087e 0x216c77c839f1856 0x7840f5855f10f6) (w 0x7cc40a84830a12 0xc4c49585a9128a 0x3ba221fc1f51eba 0x159c2b08863030e)))) (q (q (q (w 0x230435f850903c2 0x7d421f88cb117a 0x1ae47af443f937a 0x7c440c85170ce6) (w 0x26f6415881f1b0e 0x1e1c0c3885f1b11 0x20bc35f85090ace 0x10fc41c882b137a)) (q (w 0x26f60fa88d8887f 0x208c46a830d1af6 0x157a21fc43f11c2 0x12645064b9d88f6) (w 0x1ec50e4ef981e6 0x3d7e01b84ac9ebb 0x240e3398903131d 0x35e43ee87fd0f25))) (q (q (w 0xae411d8dcb0b7a 0xbe41ac861b0c42 0xc4c32782b705fa 0x81c17f42b78ca6) (w 0xde415b4f898412 0xf147ae42b78a2e 0x80c40c4f5d8476 0x129467d8dca8407)) (q (w 0x3d7417f8a330c36 0x6bc08287d30476 0x24c28b83591616 0x7dc7ab88190fee) (w 0x193c40f8d8703e2 0x3cf41634a339056 0x4140d783331526 0x1fdc3e98517011a)))))))) (q (q (q (q (q (q (q (w 0x7dc0a381411032 0xc4c5198d8703e2 0x2084314882b103e 0x194c32e87e30e52) (w 0x28ce21f81f51046 0x214251cc2151471 0x1f8c3948871056e 0x92a15bc7d90f3a)) (q (w 0x28e63f187131472 0x28e279ec2130495 0x56c08b865d1466 0x19f408b8813087e) (w 0x21fc549415b9466 0x41425581af0c42 0x3b9c28b83a3011a 0x21c440688511222))) (q (q (w 0x2a5c4844813913a 0x5dc61b80a3021a 0x6b40d780b502f6 0x3d5a086c3590126) (w 0x30d251cc64f1f12 0x5043cc808d1ea6 0x14440868a39028e 0x7ac241886d109a)) (q (w 0x2484486880903c2 0x6b40e1855e821b 0x70e0498483016a 0x2a9416482231475) (w 0x28ee3948713042a 0x244c28481c3101d 0x1c403a80611476 0x214a0e1ca390c9e)))) (q (q (q (w 0x70a54bc64f1476 0x21ca0e1ca3906b2 0xadc54b81c31476 0x194c18987e303d6) (w 0x39520e1c6290c9e 0x260c0d682c9012a 0x157c28f8531037e 0x21220dfcdfb0906)) (q (w 0x6fc3f2800b020a 0x4140d741bf8a12 0x2cec3cb82b7811a 0x14240388075037e) (w 0x12e42248e24837f 0x28ee30582ab1306 0x21cc0a38141037d 0xb1c10a833310a6))) (q (q (w 0x70c4098a3b0592 0x18a408681e103d6 0x1f5c4b787291466 0x1d403080630626) (w 0x56c0af806b00e2 0x18d432e87e30dee 0x43621f86530afa 0x3ba425b848d1855)) (q (w 0x120c431855f0a3e 0x22ec3ff81e10a12 0x1c408688bd1182 0x28cc0ad815f00ea) (w 0x1f5c4b787e30dee 0x43621f86350cba 0x5ec0dd8e270169 0x6fe10986ce82b7))))) (q (q (q (q (w 0x14243ec8f3511b5 0x235446c86bb116a 0x10fc32e8a33021a 0x70e05181d6821b) (w 0x143448442c98a76 0x12042b34a3b89fa 0x2c2c15b87d4952f 0xccc53d82c29677)) (q (w 0x28cc4178821147a 0x229a519c10d1056 0x28ca61ac8210c52 0x43461a87e30e52) (w 0x93c1b6410d887e 0xdb61458262849f 0x10fe28085131dad 0x14444264a338a2e))) (q (q (w 0x240c7a64c378a12 0x389628486bb1e56 0x1da20adc08d02b5 0x12dc5ea848f072e) (w 0x395621683a6872f 0x191c35d853d1c99 0x77440c4e4d8ce6 0x208c33e88ab1c4a)) (q (w 0xccc54c48ab903e 0x389615482c69533 0x23044318c371c99 0x22040fa81e103d6) (w 0x3d4e07987dc9dd3 0x18f41538c811401 0x1bdc6318ee9023a 0x43432e87e30e66)))) (q (q (q (w 0x2c160798b049903 0x3ba64578e4d10f5 0x38d42fa89a90915 0x3cc428f8543096e) (w 0x17d643886b91ab2 0x253c4d4c62f1c75 0x38ee153872d1426 0x142415388931dd1)) (q (w 0x251271dce3b1256 0x38ee71d8f5783ea 0x17d268ac6411a29 0x25bc724889306c2) (w 0x1bc43778a130db6 0x17d6153811d0c7a 0x17d47bd8b491221 0x38ec68a81f50c82))) (q (q (w 0x320408682dd061a 0x2d266f489108beb 0x35ec68ac1f51181 0x320446582dd061a) (w 0x17d608685f5117a 0x32063c381871ca5 0x1a642de84710bd9 0x1ca44d44e3b8666)) (q (w 0xa9c61a88310fc6 0x17d4410810d1072 0xba402584b4986b 0x35ea025c63d0256) (w 0x3e2641582dd061a 0x80e199833d0405 0x2a04796c5171e59 0x1b6c449881b1e52)))))) (q (q (q (q (q (w 0x19cc415881f0e42 0x3e2c53f82c69f17 0x19cc41082a70406 0x3e24417882b0d72) (w 0x4362fa8c35021a 0x283425689b71311 0xe4425542038a2e 0x4c0068ca5002e)) (q (w 0x393c49e45f5883a 0x1f8c389891100ea 0x3d741ac8b3a9313 0x145c40688131472) (w 0x204e1eb887110a2 0x1e624dbc74b0739 0x6ac0d7808d02ee 0x29fe0f188629473))) (q (q (w 0x145c33a849715a1 0x45610781149677 0xe3a61ac6bf1495 0xe7c24c8497083a) (w 0x129c1de83c50746 0x3e262d183fd07fe 0x16745c082070721 0xbc1f6861d0932)) (q (w 0x168c7c484a7095a 0x3d0448443ed8c82 0x214420b883c9703 0x43406d82029e83) (w 0x262450d4f419e82 0x3d0435d89450c6a 0xf5c08680e103c2 0x39340f088649313)))) (q (q (q (w 0x221442288d90a2e 0x221608680e11312 0x14240f08e4d1079 0x4524c4c84110a2) (w 0x45616e8001054e 0x38c7a0c37f058a 0xa9c394862901ba 0x1ccc724836706c6)) (q (w 0x3e2e32e8f898fc6 0x3e244548e4d10ed 0x145c0f08ee90cba 0x25144a08f8a9dd3) (w 0x43407089891dd2 0x7844364885910a 0x1aec61b8b5f1313 0x43407088851242))) (q (q (w 0x37f66fe8850910b 0x36c774c6bb0405 0xc4c4094f89821a 0x204e46c81f303c2) (w 0x3e2e3398f291e59 0x145c4818f4d1e59 0x204c4884f4d8ce6 0x3844428dfd1f12)) (q (w 0x3d02409c10d01b6 0x39241b383631282 0x1f8c3998729054e 0x3ba44a286291436) (w 0x37407188130c7a 0x43406d80e11bfa 0x7847b0886c9027 0x213449086bb186e))))) (q (q (q (q (w 0x38406d8813112a 0x21ea409c1f5021a 0x21fc769488583d2 0x214444e8f4c90ff) (w 0x3ba60f1883c9bfb 0x30d407081f51bf9 0x3e2a6fec6b901b6 0x38c27a0c851113a)) (q (w 0x3d027b0c5d90a96 0x36c61a86b903ea 0x3ba44284f4181c2 0x102c207854c9dd3) (w 0x3e265e9890b0a9b 0x3ba428b869706a2 0x19cc35c8dfd1e82 0x38406d84af186a))) (q (q (w 0x37f64098641021a 0x3d84549848b1701 0x1ae433988951e52 0x434070884d1312) (w 0x3932409cdfd1026 0x144c7294b818a12 0x22f45c08d149bfb 0x218a726c8131102)) (q (w 0x204c7268ee983c2 0x37f62808dfc9027 0x393601a802f0169 0x39a7a0c48f096d) (w 0x3e3616586c30dce 0x49e364812717a9 0x2ae2738c4911ce1 0xebc03384b5008e)))) (q (q (q (w 0x4b424884b680cf 0x944f24ab99f1a 0x1ccc76488aa93cb 0x2e0440d8a1b0fc6) (w 0x204c415881f1042 0x21fc40d48ab8c6a 0x18840fb81e90fee 0x36c28b8a0d0626)) (q (w 0x22ac417882b103e 0x2a0408688131072 0x204c41c88ab105e 0x12e429183b890ff) (w 0x124405f875316f2 0x10c03b8e2f0dc2 0x7dc4aa82430496 0x1f5c4b787e30e26))) (q (q (w 0x1b8653d86350cb2 0x145c71d8eaf1061 0x19cc41581f11032 0x1f7c3e18729105e) (w 0x18d432c87e3054e 0x15f437088390c52 0x208c455882f021a 0x208441c862910fe)) (q (w 0x3d3454046e19026 0x3e223a9c6b9103e 0x145c7c58f2d04b6 0x2a0435c86470ce6) (w 0x20bc3a9881f095e 0x1b8408680db186a 0x17b2086c8131056 0x1a4c2b385bd08ca))))))) (q (q (q (q (q (q (w 0x1d4e04f89a68dc3 0x17d4589845f0abd 0x12b41d280351c4e 0x260243fc4a7092e) (w 0x22ae01a802f1d2a 0x269e07780ff0fa9 0x5ca506c09f0169 0xcf44284e3b861e)) (q (w 0x3a5606d80fb0382 0x15da764c21511d5 0x290c1614f2d842a 0x24f410a8a43904e) (w 0x3e2e1d38c109e9b 0x16d675785b51549 0x3aba4d9c9b31d5d 0xccc7574f8f854e))) (q (q (w 0x1b2e51786ca9f23 0x3e4e16182ab0ea1 0xa9c1158e231435 0x3e5610a8c669c47) (w 0x388a7cbc22b1d35 0x181c5be4e23823a 0x25bc6d34f99891a 0x196c3f187d70e66)) (q (w 0x38e432d4da78c6a 0x25bc0e64e1f9c3e 0x125c31141cd8db6 0x38e6104820b083a) (w 0x33d27cdc33d1089 0x9541be4f9d8b4e 0x3d947834f9f84a2 0x12927d1cf9f1f43)))) (q (q (q (w 0x3e963498d7919f6 0xa9c5dd8b5d1d5d 0x2ecc3d38b0296bb 0x183c3098fa48f4f) (w 0xba43038b9a9f4f 0x182c6f34aeb95d6 0x8ac36c8aeb0a3e 0x2baa36cc3ad0c7a)) (q (w 0x326a4e3c9c70c16 0xd842e882e31952 0x2e6e1158d591c62 0x305c1a78f291f11) (w 0x24fa6f3c9030d2e 0x23044a2893d1f2a 0x3e561ca88049f13 0x2eca6eacdd50585))) (q (q (w 0xe642bc4bb38456 0x144c71a4579842e 0x3840e04fa98a02 0x14246bc8f8a9f57) (w 0x3eb61d68d569f17 0x36c2e98bef1c6d 0x30cc0e085871a8a 0x1ca439982a70456)) (q (w 0x1d843eb8a2f0fc6 0x18a431a865b0fc2 0x181c5634bef875a 0x271a303c5d112ca) (w 0x8546b249c7823a 0x4045034ac79062 0x8ac4e34e378a12 0x8ac1d689c69f5f))))) (q (q (q (q (w 0x8e41e585a0938f 0x32408545dd8bba 0x3eb67d6891a9f63 0x3ece31e89c71235) (w 0x92c50680731019 0x3cd44b4870b10e2 0x269c0b3862f042a 0x19a450388c101b6)) (q (w 0x10c431f893d180e 0x153471849698ce6 0x230460b85db1e52 0x47436c893f1cd6) (w 0x12bc4b4882f00ea 0x10f4481893d113a 0x10f62458333131e 0x1c2c509879d11d5))) (q (q (w 0x1d431782150496 0x3d144e7882f1182 0x24f444e843d11b2 0x122c199898f0b7a) (w 0x1b665798f7a887b 0x3e842d38f611f3d 0x3cc46b48f450cca 0x145c52349698c7e)) (q (w 0x273e31c8fae934f 0x3d42579cf311c69 0x3e2a60bc5090ce6 0x18646084f618c32) (w 0x358434b8cfb1f17 0x142467dc2d10212 0x61c7b04d619496 0xe427b0c5090862)))) (q (q (q (w 0xfcc7c54faf883a 0x14245ad85671216 0x3c4e29c8f1287e7 0x355a4e3c63d138d) (w 0x2d726abc5d10a3e 0x7b441949c99392 0x4041f84f8b90aa 0x5ac24c8d3087e3)) (q (w 0x16f44754d31894e 0x85434b898f0666 0x391469848eb8ce6 0x4d4097838c9a63) (w 0x3ed67228d31095a 0x21127dbc1071031 0x255455c4c3d987a 0x3ec28b8fb49f73))) (q (q (w 0x20c443988531f77 0x22840fa81e903e2 0x3efe1d18e469f7b 0x12ac61580fb1095) (w 0x30ac3098af09857 0x179c21a84710ba2 0x16f413e85cf0bda 0x2084563883284fb)) (q (w 0x263c2de827d021a 0x1d1c5f0838106c2 0x1f0c3ec879d0fc6 0x9f6199865d0fbe) (w 0x21547da8bb31095 0x98c79481011cb2 0x214c41e88411032 0x9f450c8355069e)))))) (q (q (q (q (q (w 0x7c432e87d7145e 0x215213ec1f503d2 0x1acc32385d11936 0x30f41c083611e62) (w 0x10fc429883d0a96 0x9f428b81e903e2 0x1f5c51787e30e8e 0x363a13ec3330cba)) (q (w 0x173c41e80a308ca 0x145c646843f0bda 0x275434b85bd0872 0x7a40f881f70ce6) (w 0x19743ef87c30cfa 0xe24259427d84fa 0x39c47c6434f870e 0xe1e05181d486ab))) (q (q (w 0x3b321c4c26f053d 0x123479c4ac78a96 0x30ae65f888097c3 0xa9c02581bf0589) (w 0x18a431a8e5d1ce2 0x30f62ef8ec4837f 0x18a40df82a71ed1 0x32fe143824e837f)) (q (w 0x184c6c7c1010955 0x17440f58af1105e 0x16f450c85e710a2 0x242c4c788c1086a) (w 0x23ae49e867311d6 0x191c4388ac7187d 0x214479881dd0c96 0xd8447585171f52)))) (q (q (q (w 0x1e7451787c30702 0x1f5c3ef87470e52 0x189c32b87e30fb2 0xccc13e8635127a) (w 0x203460c887091d7 0x1194563c1ef03ba 0x1f7c3e185ed1833 0x189c139827f0cae)) (q (w 0x16f431a893d0b9e 0x21447d489d50872 0x23ac33986970a2e 0x9fc60c427d84fa) (w 0x16f42e785ed04e6 0x173e11a8a1c8873 0x23ae28b81071d0d 0x4865ea8121024d))) (q (q (w 0x6ba093c48d1339 0x13e260ccc4519e6 0x2f84698471b8e36 0x64c1614be1894e) (w 0x3e4c4134cf3832a 0x3aba698c2151d5e 0x32547544ec58552 0x8ac2c282471a8a)) (q (w 0x189c31a856b1d62 0x325603c8168848f 0xfdc1ff83bd0b49 0x1bc1cc8bf69d53) (w 0x35ae11b8d6a9e73 0x2b2628b8ac91b95 0x106a7c9c2ab1f19 0x12a20dc34f1ce2))))) (q (q (q (q (w 0x1ccc368841b1306 0x25bc738834f0fc6 0x26ba20dc6350fae 0x21124c1c5d30766) (w 0x22ea1f8c83d07e2 0x26be43188811f6a 0x8cc3b385710485 0x1b94383841b0632)) (q (w 0xeb42eb87b50f76 0x1c4c3ec86271e72 0x1243f087610fc6 0x25bc31a84b3096e) (w 0x8ce2e182870fae 0xc664208be11095 0x106e4ed89af1d0e 0x17b41c082331a62))) (q (q (w 0x12dc0248a990bd6 0x1c6c24784d50966 0x1ca43a387d90cfa 0x1f0c3eb896f0fc6) (w 0x19cc0ab82cb0fbe 0x1e442ab84eb03d2 0x12631a89f90fc2 0x155c024842b0bd9)) (q (w 0x1f0c60287e10f22 0x12631a89f90fbe 0x1ff2119cac90631 0x1a6411985bd01b6) (w 0x92c0218d310666 0x106c3ce8aa5042a 0x49c18742338ce6 0x43c09b809d16f2)))) (q (q (q (w 0x2d452e817304e2 0x21405180310172 0x3234425843f107a 0x7a411985170a26) (w 0x189c33e847108ea 0x1f8c39487130fb2 0x18d44fc87d712de 0x7c4329804908ca)) (q (w 0xc60f8804908de 0x3ce425984910da1 0x17ac119844b00ce 0x155c27584f90f06) (w 0x1c4c3ec867d03d2 0x1f5c4b787e30e52 0x1f0c3f087910ec2 0xb2c31a89f90fbe))) (q (q (w 0x11ac202840102ae 0x3b12018c1f10062 0x2a947068ea51d3a 0xe5456c40498bda) (w 0x175c30983ad0956 0xe041b082870d6e 0x1f0c3f187471532 0x19cc31a89f90fbe)) (q (w 0x9341a540678ba2 0x91c72e85d70702 0x1c5439b84090e6a 0x210a04ec7170f6a) (w 0x19c4d7412787e2 0x274093851711d6 0x17b42e1804913b6 0x1c5c39a87b50bd6))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c39987470cfa 0x1f643ce87e30e52 0x55c16587d7145e 0x149429085230a3e) (w 0x1f0c01881f1180a 0x19e31a89f90fbe 0x19c04ec5c10bd9 0x18d44fc87df0f86)) (q (w 0x49e5d685e680cf 0xc6018855300cd 0xde44d482a505f5 0x88c4118fb90c96) (w 0x20cc55282571d62 0x23ac08688210626 0x7d40f48d871032 0x25bc3f187290e26))) (q (q (w 0x7c401887d7145e 0x19e329863513f2 0x22da04ec46f0139 0x8ce1f1884711d6) (w 0x206402488eb1041 0x8cc39a81f50aa6 0x1e743f187290e26 0x30140f880310fb2)) (q (w 0x18d44fc87df0f86 0x27403385210a46 0x18d44fc87df0f86 0x12607d8ac88063) (w 0xeb446d8d6b1291 0x18d462d81bf0752 0x1ca439988f51296 0x19e3eb896f0fc6)))) (q (q (q (w 0x184c46d8bef1291 0x148435b86b51b72 0xdec1c080670a3e 0x38cc76983330ba2) (w 0x230c07d804908e2 0x20c443985a91226 0x7d40f48fbd11d6 0x252c0f888530a2e)) (q (w 0x1f8c3a388f51142 0x1f7c3e181f7101e 0xc432986730cba 0xf84037839c8063) (w 0x19e07d84ac8093 0xe5a04ec22305d5 0x48c10041bf8756 0x12602483e68403))) (q (q (w 0x8ce024874d1c81 0x1c6a123c6170b41 0xe54512424d891e 0x16f46338575041a) (w 0x9c62b586270d32 0xbae00f80210af5 0x1f5a187c10d1065 0xeb455e41cd839a)) (q (w 0x1ddc56f8d3a8633 0xac4182810113ae 0x83430c8b7c8697 0x189c3298c5504e2) (w 0x372c42842718ad6 0x3a3c7578333067a 0x15ac2de85c30af2 0x23c449e8f89154a))))) (q (q (q (q (w 0x18a4460893f1282 0x1c4c33989111182 0x1f643ce87e30e52 0xe5e32980310cba) (w 0xf8e43881e1105d 0x147c08786b5126e 0x31f424689651942 0x23642e882230562)) (q (w 0x24f45d98c431762 0x19cc49f83ad19ba 0x1f5c4b78a2f072e 0xe5e01889110cba) (w 0x1f0c28486730dc1 0x19741f8c6bb0fbe 0x3d421cbc397080b 0x106e28486730d76))) (q (q (w 0x8547a688a31ac9 0x13563ce893d0c4e 0x31bc00f86c9179d 0xc6c1ca8d450486) (w 0x12341158e65045e 0x26c446c8c3f095a 0x1354460834b0202 0x1c4c399856b11e2)) (q (w 0x1f643ce87e30e52 0x195c3eb8a2f1d62 0x19cc31a8627072e 0x8be13e8031127a) (w 0xcf46b284291a61 0x13563ce8215115a 0x90c00f81ef1c5d 0x23641158e651a8a)))) (q (q (q (w 0x214426a88c10696 0x28bc758822f0a2e 0x1f5c39987130e52 0x189c32b87e30fb2) (w 0x20bc1eb8635127a 0x8be018839704fa 0x170434c83331a61 0x24f44608f890b7a)) (q (w 0x13561ab8a468697 0x13541388107148d 0x55c1cb83d70696 0x3ac43ec879d0e52) (w 0x19743f187d7145e 0xc4117893d0ce6 0x8bc01889a70ca6 0x9c624b8ad2845f))) (q (q (w 0xd2e1ff805307e9 0xc0a117c405045d 0xfc432b4397828e 0x24fc31a89490c4e) (w 0x2142117c031045e 0x80467f43f19592 0xd8c72e87190d9e 0xfdc1118b7689ab)) (q (w 0x154e08487d289f3 0xb14199833d07e1 0x189c10a82a71d2a 0x1ce21f8c031127a) (w 0x8941c0826703ba 0x2bbc1b48609055a 0x1f8c39987471126 0x18d432b87d90f3a)))))) (q (q (q (q (q (w 0xeac13542678c4e 0x385425a848f1f32 0x8443bf45718c4e 0x4ac1708a59042e) (w 0x39c42fa841f0ae2 0x3c441b1851f0a86 0xa046dc85db06f6 0xccc3488a0f0702)) (q (w 0x1d1c44e894111e2 0x25bc3ec879d0fc6 0x189c31a86570fae 0x8bc3238673127a) (w 0x15c6018891104fa 0x165c2cc805d07a1 0x17d421a8e2b0af3 0x15ee323854b0a86))) (q (q (w 0x10e430f8e4b0b2d 0x9fc2e682d90176 0x2c34131827904e6 0x1744406857b1b72) (w 0x17b42f387db08ca 0x227425786990b7a 0x18d432b87df0f86 0x191c339893d0c4e)) (q (w 0x194c2d48101045e 0x2b1a139c0311222 0xb6465d8033176a 0x29c362897d0546) (w 0x3ea42ec854b1e22 0x191c0c782730a26 0x194c2d482dd045e 0x250413388710ae2)))) (q (q (q (w 0xfc446081010cfa 0x195c3f187290ce6 0xc449e86270c6a 0x9fe475885084e7) (w 0xb6221cc6911f69 0x16f431083951912 0x40434c89b1095a 0x2edc0f7880c8ae3)) (q (w 0x3ea42ec83bd0a96 0x9fc13984390ae2 0x250433e826710e2 0x8bc3ec879d113a) (w 0x19cc1f888c10202 0x195c3f1872904fa 0xc449e86270c6a 0xe042e1836a84cf))) (q (q (w 0x3ec56483331d92 0x1d1c4a081dd10a2 0x85412580430e52 0x9ce49e8713154a) (w 0x26a442880db1591 0x16d41528333067a 0x21c41bc81370606 0x24f4552822304e6)) (q (w 0x236433987290e26 0x9f60ee885084e7 0x9cc46088c91252 0x15f4417826711b2) (w 0x195c3ec879d0fc6 0x191c49e86270c6a 0x9fa133c031045e 0x99c0ab881303d6))))) (q (q (q (q (w 0x12d2018c031045e 0x97c1ad41bf837e 0xc62028030845f 0x365a133c23b072d) (w 0x3e32139c6730c8e 0x19cc5ae427f817e 0x232c5d987b10e52 0xc448d894f12ae)) (q (w 0x1c4c552435b99ea 0xdae5d9822b0f62 0x246c4a789571196 0xd6e018835b0d72) (w 0x173a1cbc9eb1ac9 0xf21f8c13700f2 0xfc448383a500fe 0x87c0e783cf0336))) (q (q (w 0xd64050837b1e22 0x19cc39188af1526 0x4dc07d864b19ba 0x3ec7618efd1592) (w 0x7a442d881510f6 0x12bc33981f103ee 0xc44a288e10062 0x87e2d3835b19ea)) (q (w 0x16f44c785171501 0x8543178471072e 0x20ca1adc1f51062 0x87c1ad83cf83ea) (w 0xfc621e890a86b7 0x20bc0f588510a2e 0xc4339835b128a 0x1ae441c435b843e)))) (q (q (q (w 0xd6c10f803103ea 0x101435c8944880b 0x20a21adc03106b6 0x244410f840583ea) (w 0x3454410435b86b6 0x87e20d821f06b6 0x3e9c1adc5a71f0d 0x7c442d44398d7e)) (q (w 0x251450c8031087b 0x2a0441745718062 0x15ee10f8c071432 0x28842bd89cf1379) (w 0xeb410f85a70ae2 0xc4494843c8ae3 0x90c61783e08af7 0x28bc38987610f7a))) (q (q (w 0x8ac5d987b10f5e 0x173e47085b5875a 0x15ec2fac1f51071 0x25144a784710b9e) (w 0x15c435c8031043e 0x28646038f8a8ae3 0x24fc0188957043e 0x15c44ab86b90ae2)) (q (w 0x301c20245718062 0x2444018891b043e 0x15c448d86b90ae2 0x147c7d645718062) (w 0x21ec5fc85d1022e 0x105c50f864b1a36 0x3ecc47088af1376 0x255c2b58e371072))))))) (q (q (q (q (q (q (w 0x15c42848031129e 0x35846bd457b843e 0x1aec2b8821f0af6 0x23ac21e421f8ae2) (w 0x12da2b8c031128a 0x147c4b787a11f32 0x36e4390872705c2 0x2a4c4d982c50fda)) (q (w 0x18bc10a8ac90666 0xa9c07d85170ce6 0x12bc6ef88e1110a 0x15ee018894f115e) (w 0x176c11b897d06e9 0x19cc09b8ac91526 0x216c2bd888501f6 0x15c408688cb03e2))) (q (q (w 0x22bc4a2821f0b52 0x2a6c61845718062 0x3c922bdc7c30ebe 0x379a2e7c10d1432) (w 0x173c10f46918ce6 0x328c4d386908b9f 0x4342e7889d105e 0x87c2b88641095e)) (q (w 0x145c4b48fa88b9f 0x15c410f8b4907e2 0x7dc3fc43f18ce6 0x3b54506869183e2) (w 0x3ec0b383911f42 0x2aa420780ef01fe 0x242c2188a071f4a 0x301c257898f1206)))) (q (q (q (w 0x87c2b886410cd2 0x10fa0b3c3f10ce6 0x87e28b896903e2 0x281c0b380fb045d) (w 0xfc410f89030d2e 0x173c2b88c070ce6 0x305a0b3c5710d72 0x8be0b3821f8d7e)) (q (w 0x159a1f8c1eb10b5 0x59c21fc5091ec2 0x13320b3c1670d76 0x1acc30c8f7f1a56) (w 0x252a2b8c64b0d62 0x11c461c45cf9e5a 0x1b866bf8ca48da3 0x130a2dcc0830b71))) (q (q (w 0x341c4634707892a 0x16c42d785808e2f 0x1c6e2d185968b03 0x2302391c01f0485) (w 0xc2c42181f10d7a 0x1dde1128eb68e6f 0x2e723c1cd771279 0x4fc18147af8a76)) (q (w 0x310c10c86a48f77 0x1dd43ce87ad1aca 0x180c33784b90ee6 0x16fc31586871006) (w 0x1e6c2e483ad0c72 0x16fc2f342198fd2 0x1ddc08c82e88eeb 0x46615380dd01c6))))) (q (q (q (q (w 0x165e2cc86d70b2d 0x10c236bc6bb11e5 0x13f42ae84fd0cea 0x1ff6087815e89fb) (w 0x204e104820b0c45 0x228e0f981e10ff5 0x13f202ec05d0605 0xc43cc48f38a5a)) (q (w 0x25a61dd84c291eb 0x33724bec79d18dd 0x130c311898f8b12 0x17ec5f589a8934f) (w 0x385c3ec8a1b0bfe 0x25a62998968939f 0x2422512c6511c0d 0x35cc5484a999822))) (q (q (w 0x2af63248bde9553 0x2b1e227801307a5 0x7fa564c5331b79 0x1c0a741ff8c92) (w 0x17de2fb8c1495a7 0x1a2e34585f10d19 0x2b6635b84530909 0x32ba138c50304e1)) (q (w 0xe325a4c5d9078e 0x3eaa5bbc14d028a 0x39746674b79868e 0x192429a844496fb) (w 0x1ffc04288ba888b 0x2f861a28f68975b 0x1584271850b0651 0x2fae3108dd889c7)))) (q (q (q (w 0xd7a1aac3551571 0x102255cc19f0646 0xe442614bef89da 0x17e46db4bf9871e) (w 0x189c4ff86870f3a 0x1e622c9c5930fde 0x1f340f488691b56 0x1c7c3d985ca980f)) (q (w 0x305e1848d16982b 0x305c490870f14d5 0x35dc4964c2f8562 0x30bc45e88251863) (w 0x248a617c3091246 0x19bc72f4c399aee 0x35047194c3f8ce2 0x316e35285e49887))) (q (q (w 0x356210cc56b0431 0x9441bb8d1b1aae 0x24b40ed884d1e56 0x15ac35e88951aee) (w 0x76e617882b075a 0x174419f89d10431 0x14f420b86b3125a 0x23a40ed886d06f2)) (q (w 0x28820edc3ad0d7a 0xf5c0ed88bd0b4e 0x76e2be86bd1246 0x88c45e80750f4d) (w 0xde459e8f7f15d2 0x76c087811710da 0x248c617882b0c8a 0x43461841db8d7a)))))) (q (q (q (q (q (w 0x54210ccc2f057a 0x14f456f8b3d8192 0x163c73686b31562 0x2ba432f82fb046e) (w 0x288418382b10c8a 0xde44c44a218d7a 0x225410c88bd1442 0x2494617882b095e)) (q (w 0x20aa0edc92303b6 0x2886617821983ea 0x24820edc1db1242 0xcfc2f74c318062) (w 0x14fc72945ef8c4a 0xc445e4c898a8a 0x13fc20e4c8d917e 0x333e6bd8894995f))) (q (q (w 0x2e2e10582071715 0x22cc68dcd771141 0x8241298e8c9a57 0x34aa6a0c25f040a) (w 0x20946a087dd104a 0x350600a80110016 0x19cc40984951129 0x1f743218d1b1166)) (q (w 0x2c0088d410616 0x32a45d94d41802a 0x207416b4d579cb6 0x81400882090616) (w 0x35ae19f83809ac3 0x1cbc54d8aa51141 0x22bc6b087dd1cb6 0x4400580150456)))) (q (q (q (w 0x18fc35c8f4e9ae7 0x9646b983611a56 0x22bc6b087dd0afa 0x440058015103e) (w 0x35ce6bb87929a57 0x34ac3e788f91166 0x444578d610fba 0x34ae40f80150016)) (q (w 0x1e646cbc9bf045d 0x34ac4528d1b1166 0x350444c8d610fba 0x2c00a881f115e) (w 0x12544094d1b8022 0x21846d588949027 0xd843dd87cf06d2 0x440058209002a))) (q (q (w 0x32ba695c2070c9a 0x37641d34caf8a1e 0x220440e8d419706 0x43c3e782e7054e) (w 0x5429a8b250f46 0x358624a80110016 0x1f3a6dbcf330fbd 0x14d46b087a30c6e)) (q (w 0x1f8c3998db7113a 0x54008800b0f2e 0x174469588950cba 0x82c103864d0b32) (w 0x446ee4d2b914a 0x34ac323820b040e 0x276c16c4d2b914a 0xccc19f83431102))))) (q (q (q (q (w 0x1ada6b0c2050412 0x1d1c526866d164e 0x18d431286550fc6 0x5432388f51166) (w 0x36de452800b0022 0x379e24784d11ee9 0x1042703c4271dd5 0x18d431286551ac2)) (q (w 0x5400888f51166 0x15443c24e0d8016 0x6c40eb810f096a 0x385622088a91116) (w 0x21a40db81b30969 0x381c70683611c2a 0x115c22d8db71bce 0x81c32385a10752))) (q (q (w 0x1f5c4b788a50416 0x189432a87e10ec2 0x23d44598d610c6a 0x1e5c00580150022) (w 0x6ce008800b002a 0x6cc1e886470b41 0x229410582071132 0x19cc40941b38022)) (q (w 0x227429a87a29027 0x642cd81f10f9e 0x36c08080fb0fba 0x5433c841d1bb2) (w 0x36de24a80110016 0x227429a87a319ed 0x22cc6b08db703d2 0x9646d588691026)))) (q (q (q (w 0x54005879904be 0x14d455e4cf78022 0x2e2c1e38cf69b6f 0x6ce45281b30c9a) (w 0x33de29a87071129 0x1f0c67b8e331139 0x162c2e8865d0fbe 0x1584217841c8b17)) (q (w 0x2c2c5879699ef 0x6cc0088d0b002a 0x38e22c5c8a51a56 0x1dd43c94d2b8cf2) (w 0x1744008800b002a 0x196c3ef87c31c1b 0x23d431a88b30c4a 0x540d9858b1132))) (q (q (w 0x1a1a0d9c0110016 0x28ac32b85f91ac2 0x1dd43df87c112ee 0x2c00a87930b7e) (w 0x279a2c5c6250022 0x2c3e688611492 0x22724f3c011002a 0xb740f4837d088a)) (q (w 0x23d43e6825f04b2 0x6c400880150016 0x4fc35584c49c2b 0x279c70a87cf0f76) (w 0x23d43e682070412 0xf04008800b002a 0x22cc47a87cd0c9a 0x2c00a85d10b16)))))))) (q (q (q (q (q (q (q (w 0x162e0d988a50022 0x1a2a355c3c11715 0x25dc4f3c4ad09d6 0x362c44087d9103a) (w 0x1e646b08d770b7e 0x16642d083eb0f26 0x23d445986350c8e 0x6cc2c586ab1132)) (q (w 0x541058207114a 0x39920d9c0110016 0xba4087816b00c2 0x275c18287cf0456) (w 0x6cc31982050412 0xfae00580150022 0x18141f58eaf0fb9 0x358425684eb0d12))) (q (q (w 0x1ca438987330f26 0x195c3ec89770fc6 0x22cc31281b30c66 0x2c00a801111ea) (w 0xe542df8c6e87d7 0x195c3ec879d07d6 0x18940d986330f26 0x2c00a88f51166)) (q (w 0x399a1f5c8950022 0x1e4c32b87e30e52 0x36c6b0881d0fba 0x18940d9863307d6) (w 0x2c00a88f51166 0xfae40f8d1b0022 0x162e1ca857313cd 0x18cc32b82570fc5)))) (q (q (q (w 0x2c9c3dd42578c52 0x82412b87cf0ca2 0x1f8c3a38d61040e 0x1f3431486330cae) (w 0x95e00880150016 0x22cc355c6491025 0x1f343cc81b304ae 0x228400880150016)) (q (w 0x1424285835e8367 0x367416c8c07113a 0x1e640d98881103a 0x97c102820904a6) (w 0x4400580150f9a 0x95e2878a408367 0x30ea409c5191c79 0x75c324845b08c2))) (q (q (w 0x346c1f581b288c3 0xd1c00c41b3903e 0x20760db855687d7 0xf4a4f3ccaf0ac1) (w 0x141c5ac4a41889e 0x2e2e0fa81b296b3 0x31ca603c22f1129 0x57606d815d170e)) (q (w 0x2e1e20a840f1a55 0x1c9a61dc4ed19ad 0x331c44a4c739e6e 0x7844344caf85b2) (w 0x186471c4cd786f2 0x34ae28584ac9a37 0x2e2c44e86411c01 0x19e467b8b609ac3))))) (q (q (q (q (w 0x1acc4f886ad06fa 0x97c12c86bd0a6a 0xccc1a18cae84b3 0x27c600882050412) (w 0x22746bb82591101 0x36dc45942599716 0x190468583c704b2 0x22743c98d610b46)) (q (w 0x4400580151716 0x10742868efa84b3 0x17645c982f317a6 0x1afc47984450a6a) (w 0x19042d0825f199e 0x1582479c2070416 0x27c43464b618a6a 0x2e2c44e8b6109d6))) (q (q (w 0x35dc440862b0b7e 0x17443ba87bf12ee 0x168447988b30d7a 0x82c103879304b2) (w 0x2c00a8b8b113a 0x1dd212cc6410022 0x2272346c8f71342 0x2102479cb8b0d7a)) (q (w 0x7ac2ec851f13ce 0x31fc08e863d037e 0x1c4c3ce896f0f9e 0x1efc3de8797060e) (w 0x37a433488810f92 0x22a44458d770eea 0x96444c86410366 0x22743c988f30ba2)))) (q (q (q (w 0x4400580151716 0x22cc7bc8c0691e7 0x22645c5889d11e6 0x41c1af48f384b2) (w 0x8241298c2b05ae 0x279e440825f040a 0x1e644f386630ac9 0x301c22b88b31aee)) (q (w 0x168c1e8844f0f26 0x226447985990b42 0x82c103864104b2 0x2c00a8b8b113a) (w 0x7ac00c42598022 0x3b1c2b348f38a16 0x37e45c385a711e6 0x2e2c44e863f0d7a))) (q (q (w 0x2c00a82590366 0x158212cc8950022 0x16fc2c948f389f6 0x640f581b28b27) (w 0x279e00580150022 0x81c104814b0e09 0x2d862858c4893e3 0x279c5c5889d112a)) (q (w 0x37ec1cf8d1a970f 0x16825e9c4ad094e 0x22961d488a51c1a 0x82c103889f1942) (w 0x1e5c44c87cf023a 0x301e00a80110016 0x39742e2876f09ed 0x17f41738ab30d0e)))))) (q (q (q (q (q (w 0x301c3058603091e 0x4740f0886117a6 0x1ccc28588a90f9e 0x1f5c4b787d912ee) (w 0x19543f187df0f86 0xccc0c786350c4a 0x8243cc810705b2 0x226447a88b3040a)) (q (w 0x6cc12c8907170e 0x2274008800b002a 0x123b7c9e71716 0x123424884ab1ece) (w 0x328445284b89153 0x1d40af89551152 0x21840878bd30f2e 0xe041b081e10606))) (q (q (w 0x222c10582070ede 0x1c4c37b850b057a 0x1f843b087d712de 0x1f8c3a387df0f86) (w 0x63c31a86250caa 0x1e6408382d90666 0x23d445982050412 0x9644838b871132)) (q (w 0x4400580150366 0x367c4f38b8b113a 0x279c3cc81070a16 0x540058b8b113a) (w 0x25420e42058022 0x9c428582c9035e 0x218406d87991082 0x7840e08b7906c2)))) (q (q (q (w 0x12bc3e781531c92 0x4447a88b3067e 0x8260ab800b002a 0x192c0ab83131b21) (w 0x1ca40f987e50412 0x97c129835d0e66 0x19643f18b8b113a 0x8143ee86290366)) (q (w 0x96448388f50c6a 0x82e00880150016 0x44005801519ad 0x7cc3f282090416) (w 0x19643f187330e52 0x94c1ae86350c52 0x1f7447a81b304be 0x2c12c8907040a))) (q (q (w 0x2e2c44e8011002a 0x1f3c4f888608413 0x2c00a81c103c2 0x120c0fe420b8022) (w 0x384420850b0abe 0x7cc10587e501b6 0x14d432e87e30e52 0x241c0d98b8b113a)) (q (w 0x97c129835d04b2 0x225435588b3067e 0x8143ee82090f9a 0x7f600a800b0022) (w 0x130a102c14b06dd 0xe3c62942098c86 0x82e29a81fd0722 0xe3c129c5490999))))) (q (q (q (q (w 0x292432481fd0722 0x7d40f48d8910d2 0x104c20c820b1c6a 0x96625781fd081a) (w 0x1a1212fc1f51c69 0x35dc638435d8b8a 0x82629a820886df 0x69a355c5a319b5)) (q (w 0x142c252476f8126 0x222e24187e48f2f 0xd1c76b87970f31 0xe441c6879311de) (w 0x7f420c840d0826 0x1e5c54c87b68f2f 0x10342098391071a 0x623cbc1fd0832))) (q (q (w 0x35cc3db851703e2 0xe441c68799094a 0x103420987971c6a 0x273a3cbc1fd0832) (w 0x226631485bf042a 0x31c2452c0db18e2 0x222c1fb49cf8b7e 0x318c28e806100e2)) (q (w 0x12a43e980db020e 0x31ea038cb83094a 0x1c43e7488b8562 0x1e4c591866d1116) (w 0x1f8c3ec86f712ee 0xe4c3128799114e 0x325c1c8838f071a 0x104c20c8f3f04b2)))) (q (q (q (w 0x1e5c3ee81fd081a 0x168c2ce40718cfa 0xe4c111822b0fa2 0x222e21085ec8b3b) (w 0x15d41088c9b0d4a 0x1e745fa87ad0f86 0x16fc1c1872d0e5e 0x85c26a472f8c56)) (q (w 0xb941b389fd0422 0x18f41c187891a8a 0x1f442ce8259192e 0x3cfc16e863f0d56) (w 0xe3c20684130832 0x19c4397839303fa 0x16fc30286010cde 0x1aac3e887930c56))) (q (q (w 0x1c445c82dd0c7e 0x103420984191e7e 0x1cbe1c981fd071e 0xab472184b105d1) (w 0x85c6a286cf0e3a 0x16142bb83b50422 0x1ccc517879f0baa 0x1fcc3f487ef19d6)) (q (w 0x1f44397856b1646 0x1e2431f859d0d56 0x18ac2df838f0706 0x3cfc03888b90f26) (w 0x325c31e82dd0726 0x1064206841304b2 0x1a8c6a1438383fa 0x5421dac71b0b46))))))) (q (q (q (w 0xd7c042819903aa 0x1194128829307ee 0x281417d8d530fca 0x1a7c3508d2f0bda) (w 0x345c71a82590cd2 0x188c1c68b3f076a 0x1e5c3ee83070562 0x104c20c8f3f0c8a)) (q (w 0x7f41c78391081a 0x8345468ae70726 0x1f0c1da87d11aca 0x2c8c3f787f10f3e) (w 0xc1c15886230cda 0x18ac1c187cf0c8a 0x1c445c87930b7e 0x3cfc1c8838f0726))) (w 0x7f420684130832 0x1c633e87970fba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1040449724912705683),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,8117526773515532419205),(24,139102516093015),(25,1351821),(36,99143871148963304418385990),(37,103374594981762691779411975),(38,19865591816),(46,74356280566225577106915463),(49,1261055726097432583),(51,990909029164490905),(56,5387052824449413513288),(68,109961364504713),(69,1450128),(75,6936754980772325261445),(77,118211795869897),(78,1396220899052937238),(83,8191286701271551254663),(85,139104060407996),(99,124824616366432827151122451),(106,11437661434118532382758),(116,13208400238163494363143),(134,1139537711398584407),(136,11437512784544503373843),(138,51509734987502575441508606129532452868),(140,540419908648873741938555603450339256377365),(141,12028610257628657418311),(144,8052963399303364416785811996139524),(147,13577929673411902554220),(150,16321605477540953281576964),(173,557121078272726585324201902213),(174,812155164624347527339535704085),(179,139102516740183),(186,10404391531424638009371),(191,9224371956933029240979),(194,1013428127148531847),(195,1153060607123661005),(209,1035950524204638342),(217,1335320),(223,484618917385822984173483014387267425976324),(224,11363739317949035880468),(225,8191286718314182787217),(226,9224444015624163000482),(230,1697910391671545887),(236,1121523314164293729),(237,1121512867729432649),(253,1139534415213011092),(254,163),(255,123709488251078),(256,14647106643980540108804),(257,1153060607123234964),(258,549710363957796167558068674705),(260,1121520016703504582),(261,1013428123457339524),(268,14228324449),(269,10773389486384832880644),(271,139104932864213),(272,11544076420),(279,1139547609218220119),(280,13209409044479287418887),(281,446468079699696563647250176208109058965570),(286,12819161239),(287,126455515504774),(291,9261373541367915528358),(294,2515281262251871046538346673750044),(295,32038858770779428822024222),(297,9076766473646993825942),(299,1013431975708008605),(300,118207298977924),(302,13208400238163494690863),(303,1008926177124515865),(304,29058646076),(305,102266259734690),(307,74357461157846294518292615),(308,9297875169613139968124),(309,2150185509078721687468452836917285),(312,120410818732189),(313,1139537714418794655),(314,76169374120719644240347284),(317,1013430877135978650),(318,123155772080159),(319,1033125767164584837124),(331,11363757332347545362452),(333,16040902799),(336,123159329702032),(337,1071984270166769830),(347,8117526762517462917253),(349,837769598330101906),(353,1387141674136010772),(356,8301967182756440096913),(357,548888),(369,1396149973036613654),(373,13134604257418381697029),(375,3449161),(376,1121527164670107874),(379,24696840271),(380,855785096552431766),(384,554664542999747723825853546654),(391,9334863232799689334808),(394,11437512783995016241190),(395,886458764233279464572287639590),(396,12101528030948740333593),(397,1022574140041488761575365337126),(398,126035017979635242799349786),(404,981889732597473426),(406,11363865449525263376434),(407,136351858475061),(421,1044949476249731207),(423,1540295950055694403),(426,56826890376897407092906645875910033412),(429,9335174032859615469768),(430,14020088513050675216461),(434,1783483730783207455),(437,3800484190580187258933),(438,860289795288826018),(439,981897982155661365),(441,105014904504479),(442,8523220018653901873302),(451,8191286718314182819985),(452,12685025454),(453,224307217989731),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(459,4280131070491999469604),(461,1459208065542299652),(462,1459221259950268420),(467,112163609419908),(472,108203214751035349178564615),(475,12027664488512367419398),(476,12027736546106405347334),(487,126454038577249),(488,963883583378350214),(489,1035941177416278150),(490,1035945575865442438),(497,123155906756704),(501,47153494017794987226800181),(502,75264155657681749908463764),(504,136349911810073),(505,9445872504553221038281),(514,109961364119624),(516,15053020595190753755202),(518,923326993851793540),(520,25300549692),(521,932334193106534532),(523,139103321907359),(524,986377388634980484),(525,16980386005),(526,119860593524899),(536,1153060609606779089),(540,76473745605125626775904456),(542,136349911810145),(543,1153060607929000136),(545,12027736547755672788998),(546,139103322169534),(550,15436406927),(560,8191322756459131035798),(563,12101501009351378804804),(580,117111411613843),(581,139104932700348),(602,1540282755446259734),(605,140751515803838),(607,828761848849604741),(608,122608969900183),(610,122060220711062),(613,118210990170247),(618,28317910111549796496618446187082562889621564440580),(619,436889300593049608),(623,6789226077374270161046),(625,77379554490085664563093650),(626,116010960257179),(636,7261617681919395041455396650541154),(638,1153060607929073883),(667,69823768085953089964859545),(672,1139531116677685405),(678,1008928926440464542),(681,64381978300462753186365464),(694,222108194734179),(695,9187519004480523280566),(696,9445732883066818846870),(700,609138438975003871660595593416),(701,1914085373479821320),(704,1612353544966168646),(707,1612349146650951735),(709,940898810617582739228304310309),(712,576949881706115761722038304918),(713,563016480653344828),(715,74357719601440902302056622),(717,544968543952085012),(719,14021128846212858519629),(725,8486502177488483115158),(730,3800484190580657168439),(731,8486515684439812726934),(732,7859218300090709098629),(733,53803323994527478711566364),(740,13134644785966536564809),(741,13429788191944442740780),(743,13134604257418785079349),(747,1648378493358686254),(750,9076838540037728886919),(752,131407076245678),(756,13578136763118928650248),(759,4612231018857042952228),(762,136349643374689),(763,1711436585126035507),(766,563016480049487932),(771,108211479504872670568833097),(774,15906414764),(814,3080313),(815,1121500773102297223),(816,1603350193733673013),(819,136904768757944),(827,138003609215111),(837,1711436585126035516),(838,563017031013408828),(840,10470162529),(850,33551491928950896100589612),(852,9076816020390526050482),(857,140753462083774),(858,1126030763625996447),(865,1751936540138848260),(866,100067236438150),(867,103915929854108),(868,1787965337157812228),(869,124825391359385098349092908),(870,1751958533056086060),(871,1823994134176776196),(872,202317320953929),(873,7748447747163028619411),(874,126035128903311657187844116),(875,9335088452921286385870),(876,2352974937655355013879074543312916),(877,3383607),(878,59378997116988),(879,549700692219197857197899096214),(880,69823509831550354501206213),(881,3350793),(882,1769972931565568044),(884,990909030104211613),(885,3318037),(886,2629943),(890,3514649),(891,3547417),(892,3318043),(895,1301598570319036460),(896,14315123789751604518916),(897,3252517),(898,824256599485046934),(899,1108007568553976006),(902,3449129),(903,1121496924475875481),(905,3547433),(906,14352044320389790793794),(907,14020336212679850819691),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(913,162730271121413),(914,1153060609338491102),(916,3547445),(917,2548009),(921,3547447),(922,14942340130748496445506),(923,9482747951909220589620),(924,307041168527758110209454997532),(925,1108016365452378302),(926,103374078581015020780683271),(931,3547457),(932,202317387866129),(934,3252549),(935,3318085),(936,2804229396311583113222),(937,4564012633351515187798378695237767),(938,3318087),(942,4612140922126490279944),(943,3481929),(944,3514697),(946,1121518367436087446),(947,126035018231867610875183154),(948,14610298737421724516418),(949,127243944051482240049889330),(950,103669890568996971143118898),(951,6936754980772325261457),(952,1121531562716209305),(954,202318529020005),(955,262463237744594294381683556356),(959,262463237929061735117369688068),(960,3318111),(961,123153691705397),(962,262472306053458110236139733022),(963,140752589652175),(965,31133418946815949248544841),(968,3514721),(969,80273342496868),(971,80273342496821),(972,116558031536260),(974,3416421),(976,3481957),(977,999917329071923353),(979,31133566489232893890838536),(981,4353927056735005851686),(982,3481959),(983,1013430876330254481),(987,1134987379439861884),(989,74356870862035935812698265),(993,3481969),(994,101165338640517),(997,124826092412252981700476978),(998,963850593599782998),(999,819735405523927094),(1001,684627416702812184),(1002,1008886589873487968),(1005,4464643554372663975953),(1006,810728206269186100),(1011,123709488275606),(1013,64381867651527906635710611),(1014,454896551270432806),(1018,69521167673649961752739993),(1022,1261090910469521416),(1025,14020088509751603200059),(1026,1603340847750348853),(1033,9335178513916435341460),(1038,12986944727638283378719),(1042,16980582584),(1043,1878056574514593845),(1051,15089828501747556081668),(1055,9187550532977523703905),(1060,76472860084835697019748486),(1068,1387164214124322836),(1071,1153060607593504972),(1075,8120770627),(1076,711649014467035166),(1084,5608368697541545656344),(1087,557139516457713707757530652805),(1089,206716307021879),(1090,136350046027873),(1091,990910129816969369),(1092,138548934582325),(1093,202317387898949),(1094,419247152002633912475140212974032112369668),(1095,1121514519011123350),(1096,828761849185075337),(1097,1396163716932059167),(1099,1130504673687732372),(1100,563016480653221908),(1101,544991083940454420),(1103,12617964804669589348377),(1105,10604380185),(1106,65894058146371904346202165),(1107,206716307144791),(1108,3657621696435610020881085869590550730166673412),(1109,4462669914206844750568979921256581),(1110,1603338098971279413),(1112,139103322153170),(1124,8264573720276410548248),(1127,1108007568822427798),(1128,10957888456720655335460),(1135,67706598221985866740187232),(1139,7268841412844082880644),(1141,139102516584605),(1142,66498779207020608142491780),(1143,68726255222837),(1145,1153045214564933845),(1146,9334710100518767632471),(1147,1711436586065633340),(1148,139104932520089),(1149,12654997893409333985302),(1150,544975691784421384),(1151,14905446623357811671084),(1152,123710025072775),(1153,140754468700333),(1154,14020088509751603486811),(1155,1116972980930379896),(1156,119860996194508),(1157,1153060609606779084),(1164,76169742915970285777748092),(1172,1139511323186667673),(1179,824258248752439446),(1185,1711436585663037499),(1190,74357498236005667501957255),(1193,1035892792662614089),(1194,19864395781),(1198,9297992278594801811480),(1200,169328347815956),(1202,12618036868861838114889),(1203,779213455781740692),(1204,9076811512392852299977),(1205,3023205),(1206,118211594543302),(1207,3383639),(1208,9445859000901500125390),(1209,1481735960290443286),(1210,886458764233247921232484286486),(1211,3416445),(1212,13023964333070359429180),(1213,113260906021007),(1214,15385107034411081965636),(1215,140753462083795),(1216,66498963570875804693971084),(1217,13208400238163696214095),(1218,109961364504585),(1219,138003474981012),(1220,14228373529),(1221,11437512784544503603222),(1222,11437373172956055117855),(1223,15638225095),(1224,122060220809366),(1225,118211594150041),(1226,6936791010669057171596),(1227,954847243776589854),(1228,6678505075586893078685),(1229,1013428127551529110),(1230,959382182841196677),(1231,1130520617948717189),(1232,3121521),(1233,37783433390989184003178576),(1234,93091568025196665124397081),(1235,75566940573459361916666034),(1236,1387164214124494868),(1237,139104932954332),(1238,8707854093673298853940),(1239,544757999226978798606286749726),(1240,990909030104211609),(1241,454897651251847218),(1242,139104932823228),(1243,1747451636101980164),(1244,136904701452472),(1245,1139534415548293293),(1246,123157516566553),(1247,139104932913353),(1248,262474420603587145679784525828),(1249,968372885997912094),(1250,810730402070560798),(1251,463918595274367001),(1252,633901773896041289189545140277),(1253,828762947891486870),(1254,828762948696793238),(1255,981897982155661421),(1256,15237506057473788264470),(1257,1013427028241260745),(1258,140754468831420),(1259,7859141737249454194841),(1260,139103322210492),(1261,84122639171612),(1262,1112492474403037332),(1263,990909029768831124),(1264,109959552278600),(1265,11363739315200122454036),(1266,53331213066245),(1268,819739254820618292),(1269,23958749264),(1270,262470492037476332793191841836),(1271,140754200223928),(1273,846777897163399315),(1274,118211795779732),(1275,7933005284632488460420),(1276,206716307161189),(1277,136904768676024),(1278,4280131069392286171172),(1279,114861087508179586625601596),(1280,544965795038658580),(1281,120960709206164),(1283,1153060607593455764),(1284,9445872513899069612189),(1285,86321931657268),(1286,7674561686727914750087),(1287,1139514621721690274),(1288,905324690440110215),(1289,3416373),(1290,1121518367436087431),(1291,959379434061930643),(1292,1153060607123431581),(1293,206716307161141),(1294,59847953106111429574983815),(1295,105015642783906),(1296,136903426236513),(1297,990909029164671124),(1298,968389381894627481),(1299,139104932921528),(1300,1153060607592603709),(1301,3449209),(1302,544992186539212853),(1303,3383655),(1304,563006585048588341),(1305,1139532216055480348),(1306,13171506750016075644966),(1307,905324692453400711),(1308,544757697290698826679013482630),(1309,1139534415615656142),(1310,139103322153148),(1311,140752589553823),(1312,1035942826683719814),(1313,1032535088169644190394518773796),(1314,1153045213625245893),(1315,123155772080153),(1316,689133764974657566),(1317,1153060607929000084),(1318,4612235524110300184636),(1319,86871619936280),(1320,9076816019291618558130),(1321,959379434061930644),(1322,101716906410039),(1323,77379443638467942919012514),(1324,544991083940331556),(1325,117658213949526),(1326,905307647808536721),(1327,27918172240),(1328,100066162122806),(1329,14020520860264573075516),(1330,1121498015665127448),(1331,162732620169241),(1332,1121512867863363608),(1333,14228373601),(1334,4464643523582647222292),(1335,2531625),(1336,905324690708570245),(1337,76171551124778208997392574),(1338,13208400242012121096262),(1339,905307647808536711),(1340,609136020754357694537387278470),(1341,83566440783896),(1342,15385147574505182036028),(1343,810734800855269401),(1344,85772108308504),(1345,11363716799950899028004),(1346,1108009767845666994),(1347,846826553811796067790277361686),(1348,11990861078954968186946),(1349,13134635787014290317348),(1350,1121496924677243028),(1351,968373436358566035),(1352,11437512784544503603238),(1353,1139514621251829917),(1354,74355727132375417971966087),(1355,1153045214430601361),(1357,3481897),(1358,9224412492627606724791),(1359,3121495),(1360,28412966863738020437475350),(1361,8560226109437798129797),(1362,162734499340326),(1363,616568495512473054213994610712),(1364,13909376490421583519782),(1365,100063947628598),(1366,113811198828698),(1367,963857191877664901),(1368,138000387637410),(1369,1711436586065756205),(1370,76473745582598280105418804),(1371,360328107061985288),(1372,1135028614817218715),(1373,140754200363239),(1374,1139541562709754071),(1375,900805689260318729),(1376,846777897297813668),(1377,1477234008990990361),(1378,1477234008990990404),(1379,8486484173537817460935),(1380,1153045214095073425),(1381,851279847053607069),(1382,141303955292260),(1383,1139534412930850964),(1384,75566055071195379098968221),(1385,6715326495144419672197),(1386,1391626030229389320),(1387,287234733838021518402490253380),(1388,619044376845737696195618865342),(1389,2924841),(1390,1121499673590669445),(1391,828761849185280148),(1392,6789226075725002719382),(1393,67404108413587084887031944),(1394,118211594469526),(1395,1121499673590669476),(1396,1121500773102297238),(1397,292184982321253572616745435158),(1398,1108016364915245215),(1399,1396163716931960863),(1400,1153060609338491070),(1401,633901773749012336485741346912),(1402,11437512780696078565398),(1403,999886538451083406),(1404,846844682976043694841674383382),(1405,12618104419006816870422),(1406,1121531562716225717),(1407,8117414164280441471121),(1408,8523395679379461947524),(1409,1333121018595950600),(1410,8117526762517597233299),(1411,14020088509750529458227),(1412,959367336615452819),(1413,7859137221553789517971),(1414,1108016365116547231),(1415,11363748355934951743508),(1416,554659404659050865896937603208),(1417,7674534665130284777605),(1418,69823804902881143901438114),(1419,136904768413849),(1420,138548935098465),(1421,15638249545),(1422,8117553784115361456276),(1423,11437512780696078565407),(1424,7010478906672111837326),(1425,1711436586065633372),(1426,1108007568553975958),(1427,21476401212),(1428,1711436586065240109),(1429,6494042135699504857224),(1430,7674552683927042113669),(1431,1135011022027194523),(1432,309520072655074539185241554980),(1433,140754200363223),(1434,9076811512392852299974),(1435,1040455223679312073),(1436,118210789040275),(1437,9335052420825128099997),(1438,7895918115861831000198),(1440,609126650177158998776142250116),(1441,455616643811156765432854913116),(1442,855784546461073558),(1443,215426352508498191853126098952),(1444,1044962122311327951),(1445,123709488251030),(1446,1153045213625295005),(1447,995397782700515474),(1448,101166278189191),(1449,828761849185116293),(1450,4280140080440167669796),(1451,13208422764408774385734),(1452,1153045213960839369),(1453,1153060607928934601),(1454,762648444787428043440544735285),(1455,140752589652127),(1456,1013428127954018461),(1457,609136019573626447386241278105),(1458,9076870067985173766183),(1459,117111142907997),(1460,9334881263145278742681),(1461,59378527404049),(1462,71937838568131166416920721),(1463,9445872497403911970964),(1464,11363757363134139375652),(1465,3088727),(1466,36574286151890077655572502),(1467,7932987261437885997188),(1469,86321931657350),(1470,1000291218965245883523138945046),(1471,846777897163235461),(1472,9335092956520309342367),(1473,959382182505652377),(1474,4612235521360850026576),(1476,1477220814515478536),(1478,968391031027835033),(1479,1153060609606820053),(1480,1013430327111630998),(1481,123709488152726),(1482,8523224525002509566087),(1483,8301940153461154889864),(1484,108203214782563296289038374),(1485,76473745569029751560396822),(1486,1013431976714690705),(1487,1135011021691650204),(1488,9076874545743393079471),(1489,77380587359119061139497122),(1490,9076622342514455814294),(1491,4353927053986092195878),(1492,8523251547150365376687),(1493,7932955736241568268438),(1494,6641516992599805034512),(1495,8117414159882394960005),(1496,13208413748962578186278),(1497,13208332683068834390071),(1498,11879694501),(1499,71939277553794800009076881),(1500,4989928379747692025207719558480007),(1501,486445391383289909),(1502,1139534415078768788),(1503,959382179284066437),(1504,1121496923200757908),(1505,1135007172124975158),(1506,1135017067729715261),(1507,93701196861107062708822038),(1508,100617461948569),(1509,9297978755151536250903),(1510,77380329253315318612508831),(1511,14610321265866765189166),(1512,1657393389127671825),(1514,8052963399303364416785811996065796),(1515,122407650373614628820762655),(1516,98966516506685),(1517,16912425077),(1518,7859263343234412232836),(1519,1139545961628704990),(1520,11363757363133736697901),(1521,77380587633867777950523602),(1522,9445872506751908749522),(1523,11437512807084491948054),(1524,497707513132744208684038553652),(1525,117111747141780),(1526,1108007568553951367),(1527,1010196854899879905402200621122),(1528,1747438441694011396),(1529,8117414170329366110356),(1530,15385147566807594008612),(1531,1477234008990973960),(1532,74357129229031411410845828),(1533,24698019948),(1534,1139527816062607517),(1535,1603350193733673028),(1536,15053020599039849799746),(1537,1612345298226110519),(1538,3014763),(1540,1396163717401862163),(1541,545000433882808328),(1542,1153060607257723039),(1543,9445872494655266652190),(1544,1139534415078768836),(1545,15906611372),(1546,307042076882518952194490089516),(1547,136904298651801),(1548,66498779292603296592928916),(1549,881451091441475228111125119037),(1550,112163609419941),(1551,1108003719927611551),(1552,8301958157414907936913),(1553,13208400238163696074807),(1554,9261373532570748764310),(1555,12618036865012607426579),(1556,30528992813381748808515604),(1558,990909030104211589),(1559,136903426236569),(1560,1139533859148005463),(1561,11437512798288398925831),(1562,1139547610023633044),(1563,139103322218524),(1564,14228103221),(1565,14020088509751603503195),(1566,1153043564290498719),(1567,4612240021110173220910),(1568,1711506404651393084),(1569,35667370426251869587816486),(1570,66498779337645890406359197),(1571,1711436585663029340),(1572,990910129817165981),(1573,968387732626989206),(1574,14020088509750529458235),(1575,1126030763626258622),(1576,117112082825237),(1578,9150431836806692667540),(1579,13134604257418381795333),(1580,1040453574143418569),(1581,7464194160325460987491691713216556),(1582,1603345246199783460),(1583,1711436585662906427),(1584,126035128903320456032649284),(1585,10330568524683177787400),(1586,36574359997420865170718788),(1587,544994935452770340),(1588,1135029716073283614),(1589,1459210814321369092),(1590,11437841578103627202598),(1591,13134604257418516668484),(1592,119860593524836),(1593,1391668916484759605),(1594,1477224663142154265),(1595,12101501004952929615880),(1596,108312969494662),(1598,1139534964633034930),(1599,162734499110917),(1600,5192923324204900933566749348364340),(1601,25300336648),(1602,3088713),(1603,36574359997405470128635912),(1604,1004420928095289396),(1605,76170591758968490734878868),(1606,1139528365549494324),(1607,126455515504783),(1608,65894390187793823386845316),(1609,1153058960071049279),(1610,6789090952341408063623),(1611,981902380337037398),(1612,968389382095954055),(1613,1612349146651205687),(1614,4612140935871996657717),(1615,959382182773817476),(1616,12618036865013211799574),(1617,1139547607204798626),(1618,981897982156275909),(1619,8043739798320541401236),(1620,2941239),(1621,10957888452872163065892),(1622,122609976639518),(1624,968375087236792479),(1625,139104932954300),(1626,9187437916045448609925),(1627,202318528946256),(1628,9224480044422792798398),(1629,1008921229187940551),(1630,75566940523911518000242838),(1631,33551602487808252008824862),(1632,1130504673687797908),(1633,9076798001593969074199),(1634,1153056760510529659),(1635,959366236432547868),(1636,15385107034410947723332),(1637,1612345298024710199),(1638,6936791021114417692820),(1640,9445859002550767567054),(1641,7859209291242790887558),(1642,968391031363379333),(1644,8560226109437932347527),(1645,74357498236005667501949062),(1646,1884387),(1647,959382182505652371),(1648,162734633574436),(1649,15054200542142220845125),(1650,1139528917520589001),(1651,255046176679795867854066466838),(1652,1396198901773951014),(1654,589329584920792348176835461254),(1655,8117490733720443977873),(1656,64382089111547529435299997),(1657,1387159816077869085),(1658,16980582632),(1660,136904298635417),(1661,5192923324204900911041602775326869),(1662,1396172513025081391),(1663,93696104915636158038458375),(1664,887310291930628229),(1665,936845489248256133),(1666,14698602694),(1667,1711436586065690677),(1668,1076486768202145926),(1669,1076488417469587590),(1670,557137400726875964603970633879),(1671,36574286124867380379779103),(1672,140752589545673),(1673,1153045213558153375),(1674,123157382332441),(1675,16711950520),(1676,905324692319182981),(1678,1139547610023387289),(1679,9187437916045448609949),(1680,66498779337645340180627590),(1681,633900867054688160109261545606),(1682,139104060448981),(1683,9482630857770965188758),(1684,9076798001593969991833),(1685,1013427027301343380),(1686,828761847507329157),(1687,202317388062737),(1688,1032535083778702091759777128454),(1689,609136020496080754009288392838),(1690,828749752879349895),(1691,828749752879423623),(1692,101165338624135),(1693,959377234770362533),(1694,7859141737249454104708),(1695,828761849185075332),(1696,64383048427809403110064260),(1698,1396163716931960851),(1699,6789108968389319204997),(1700,6457112614357020278920),(1701,55012286721138311180648582),(1702,1108003720128938134),(1703,14020088509751603191861),(1704,1648378493358686247),(1705,74357424264358697190703278),(1706,3813588059840100953665745196412329075820142596),(1707,31133566489232894494957621),(1708,139104932839614),(1709,968375087102369939),(1710,15385327720139007500380),(1711,126455716831366),(1713,15237542077474378661910),(1714,13134604257418516668452),(1715,67405731727066671241920652),(1716,1153058410314768537),(1717,175930249560117),(1718,554009278781251606),(1719,117659958976631),(1720,10604380257),(1722,544969643463712790),(1723,8389435445),(1724,120960574963845),(1725,1139547610023633080),(1726,1139527817807241369),(1727,127008023134415),(1728,123709487759507),(1729,11363716796102272589844),(1730,1139528917520195737),(1731,10604445793),(1732,981897982155882520),(1733,206716575621238),(1734,990909029500035205),(1735,8117526774614708363417),(1737,1013431975909367965),(1738,9445746389467654250646),(1739,1139547610426286167),(1740,1013429776953188487),(1741,1108007568822427783),(1742,990910129817165977),(1744,1044962122311262409),(1745,689133216293068933),(1746,1153052361591742654),(1747,36574286111353831040671766),(1748,544759511306613043529272934533),(1749,118211795476633),(1750,77380587633858430155210914),(1751,716156463324659847),(1752,9150404814658434416788),(1753,1040449725517054102),(1754,59243416400319521383055493),(1755,139104194666711),(1756,1126026915335233695),(1757,6789217068525815013509),(1758,1153045214564835473),(1759,9076838540037729075366),(1760,999917328065290393),(1761,1022440824767094985),(1762,8265145769249180598430),(1763,968373436022988947),(1764,1153052361591603359),(1765,9335178530960543547549),(1766,15385147558008279416877),(1767,101717040627765),(1768,1477228511432835079),(1769,139104932921559),(1770,1607818055877165076),(1771,120960574455955),(1772,117112082899092),(1773,1108003719927685270),(1774,609136625549358436973267959942),(1775,136353804632183),(1776,940942028867043206284452528164),(1777,8264857501485405077600),(1778,1139528917520588948),(1779,12618117933105643446342),(1780,140754200355017),(1781,13208945181965079560262),(1782,1040449725718405270),(1783,20871364668),(1784,206716306645045),(1785,136904298651829),(1786,84122706968597),(1787,8117526774615245389956),(1788,16712007905),(1789,1013430876330598559),(1790,9335047913926496256052),(1791,74357461301979076927676551),(1793,84122707066889),(1794,12987070831177568575568),(1795,1477231810236194886),(1796,1153060607929049247),(1797,1013428127752831126),(1799,1013428126947401881),(1800,13909408040910829879332),(1801,12618577314011262107670),(1803,1878060425019826196),(1804,9335065929424987136153),(1805,999917325045104775),(1806,1130524467044843668),(1807,36574359970396515539927062),(1808,950360688592978068),(1809,36574359938862522055434265),(1810,11363716799951167463444),(1811,1013429776952729733),(1812,76167972019532010070442038),(1813,1022438075987951764),(1814,1121523314298642585),(1815,21761550277852453192908804),(1816,139104932970718),(1817,202317522280521),(1818,1008926177124515936),(1821,9150404814658434400392),(1823,262472305979671133941301526556),(1824,119687567288493311217205314),(1825,1022576255735541137062188507191),(1826,990909029500002437),(1827,8117526774614708363397),(1828,11437373172956055117849),(1830,936857034120347781),(1831,162734499340296),(1832,76169115753697226446110844),(1833,981897982156111924),(1834,114912388489348),(1835,497707513021960159250187599924),(1836,6678424000340991131676),(1837,1396172513494884405),(1838,1819512527802261548),(1839,37782953658532082238308398),(1840,70126184003803232857030790),(1841,609136019573626447386241253510),(1842,162734633574408),(1844,12101528030949210136644),(1845,454896551404675080),(1847,1135026966690889852),(1848,12618104422856248451091),(1849,100067236438167),(1850,9298172442926567202940),(1851,7342691439533838475398),(1852,60150036978056947540492422),(1853,959367338091815044),(1854,9445746397715535364253),(1855,1139534415213011140),(1856,120960709206149),(1857,1139534415213011077),(1858,262470492037476332793527459884),(1860,175930249560109),(1861,1842030525804879918),(1863,262474420603564631530274086916),(1864,1139531664151781529),(1865,1153056760510832862),(1867,162732620152857),(1868,1711436585126035509),(1869,15237474527328594370598),(1870,1819512527668027438),(1871,33551602663459632861003820),(1872,1035941177416278183),(1873,75566350228091812975992982),(1875,162734499274760),(1876,9150521923095374626952),(1877,117107921231941),(1878,119989097659022580941733892),(1879,1387164214594281522),(1881,1477224663142137881),(1882,1013431976714641553),(1884,13909408048608418054221),(1885,990909025943101573),(1886,716156463324733575),(1887,85771570872345),(1888,101167217795220),(1889,9224407986827143930009),(1893,76473782453557432727797905),(1894,140752388079727),(1895,1603350193599184932),(1896,83572547641368),(1897,626464157218677831915835392145),(1899,981897982155915292),(1900,6678405983748827086872),(1901,7047507516003296993437),(1902,1008928925768999008),(1903,1387164214124494893),(1904,906265804861850052021618925621),(1905,7674633752018869649544),(1906,202317052379183),(1907,8264965591174996852832),(1908,98966650126361),(1910,9150409306713055330424),(1911,1126035159524434015),(1912,57732997103667068974366868),(1913,8818579617206003556506),(1914,98964436000820),(1915,9150598490336890331256),(1916,139102516387987),(1918,1117015316825890936),(1919,103370499912668569754288150),(1920,9224480053219892256927),(1921,5645383803774993989662),(1922,55617266207344130883035289),(1923,139104932561068),(1924,9076843046387410321519),(1925,6641544022998964535348),(1926,1013431426018943123),(1927,24696946767),(1928,1126035160665809055),(1929,139103724904655),(1930,1117016417612955768),(1931,1044962114592628775),(1932,75566940559948561356415126),(1933,7674777890300112265352),(1934,1139547053220429896),(1935,126456051982423),(1936,8117553768172308562060),(1937,3468379744108645072903),(1938,10470228065),(1939,7637857357461762179208),(1940,1153060608331341983),(1941,1139534412461129885),(1943,180324806459409),(1944,1153060609338237118),(1946,126039962567322489535766548),(1948,1477236209624883205),(1949,74357498236005667501695111),(1950,162731277746181),(1951,981897982156275784),(1952,12618104422856517148694),(1953,79792683087188193097859076),(1954,140754199961753),(1955,65894058146376852752597022),(1956,77380587548272994267971741),(1957,495455339417083924),(1959,9445872511700381974702),(1960,1153060609606820060),(1961,64381941429492603098791988),(1962,936843290224984200),(1963,136354475212825),(1964,1121496923200757896),(1965,262463237855265752722788368388),(1966,69822882498108619129757831),(1967,990909029164556421),(1969,17614035677212176345102210519787421700),(1970,860291444757594268),(1973,1153048513099751631),(1974,238049166671897),(1975,162732620169223),(1976,74959046177398833338679416),(1977,1139547610023649464),(1979,14020088513051010834524),(1980,1139547610426384585),(1981,10330568534580795744276),(1982,8744288180023170228262),(1983,1130507972356915350),(1984,8523328117690885988497),(1985,8191340761509711290518),(1986,11363716796102272516101),(1987,1139547611433074913),(1990,1033125766064871882756),(1991,1387164214594297909),(1992,1387212595857367090),(1993,16020148803903340054364164),(1994,1603389776487817269),(1995,15237474527328594370615),(1997,819740898182479925),(1998,139104932905160),(1999,105015575683230),(2001,76473745429461599123652764),(2002,77380587633858431631900872),(2007,65894242622850078675615876),(2008,6641530511650326749316),(2009,74960780054225078624641049),(2010,66498779297092601092710548),(2011,7859128210505706209304),(2013,76472417308913291784069273),(2015,8117526774615043907717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c427584a50f31 0x1c60fe8391071a 0x331c3e981ed1c69 0x24242548b831822) (w 0xe441c680710f6e 0x7f420684130832 0x1a2a038c7970fba 0x1e4c4bb85bf0686)) (q (w 0x37cc3e78f7b0de2 0x13ac3db80db198e 0x1f4c2528c110952 0x1c41c683911706) (w 0x10342098259192e 0x14721afc1fd0832 0x59c25284a9020e 0x1c41c6839107ae))) (q (q (w 0x104c1af8259192e 0x1e640fe8419081a 0x1f4c3858e9686bf 0x1e6406d80fb1c2e) (w 0xd7c3ee821500e2 0x23bc1a38ed70952 0x104c3cc8391071a 0x1f740fe8419081a)) (q (w 0x103463885bf06be 0xd7e0fe84190826 0x1e641af81670f6d 0x10342098259192e) (w 0x1c41eb81fd0832 0x1034209825e86bf 0x97e3e981fd0832 0xe0e53686051499)))) (q (q (q (w 0x142c00c834701c2 0x142c255439389d6 0x57c0f580db1dae 0x88c1bc8303021e) (w 0xe340f08a6710d2 0x1c4c37b87990722 0x23d43db8d8b0fc6 0x104c12c8c970c6a)) (q (w 0x241c0fe8419081a 0x192c038807506be 0xed63e9825f0562 0x12c63cc8c511ef5) (w 0x1f741c988a50955 0xe3425887cf076a 0x1f8c37b87990722 0x18d447a87b71b16))) (q (q (w 0x10342098259192e 0xd7c48381fd0832 0x97e12f87d300e2 0xe4e24789050965) (w 0xed623885210aad 0x1f644bb8f7718e1 0x18d447a87b71b16 0x10342098259192e)) (q (w 0xd7c48381fd0832 0x3b5c5bd84aa8963 0xe3425884eb09e6 0x23d43db87990722) (w 0x10342098259192e 0xd7c48381fd0832 0xd1c47b44b184be 0x12b407d87930032))))) (q (q (q (q (w 0x1edc6c587d912ee 0x2e0c3ee863511ea 0x241c3cc825f0722 0x104c12c8c9706be) (w 0x7f41c68419081a 0x142c1f586888b0b 0x2e0c3ee858509d6 0xe441c684b11c6a)) (q (w 0x1f644bb87990c4a 0x18d447a87b71b16 0x10342098259192e 0xd7c48381fd0832) (w 0x273c34543eb84be 0x25dc00c83470963 0x23d43db8d8b0fb2 0x104c12c8c970c6a))) (q (q (w 0x241c0fe8419081a 0x25dc258458586be 0x23d43db8d8b0fb2 0x325c1af89070c6a) (w 0x1064206841304b2 0x19fc2f644b183fa 0x1f7c3e184710962 0xfac03886351b16)) (q (w 0xd7c48388f50f6e 0x10342098259192e 0x38d2258c1fd0832 0x16145bd84b11a56) (w 0x10342098799071a 0x12c612f81fd0832 0xe342588b830fb9 0x7f412f87990722)))) (q (q (q (w 0xe343cc8b670963 0x363c3ee832d03fa 0x181425884eb0d02 0x1f8c394825f07d6) (w 0x1edc3128d8b0f32 0xd7c483863511ea 0x10341c88259192e 0x7f420c838d0826)) (q (w 0x29e29d80a684bf 0x2fb2196c53317d9 0x180c25c43eb8a5a 0x1aec27e44198bf2) (w 0x13f631b8d8a8963 0x1f32299c0ff0951 0x1f322c2c0ed01fa 0xb522cec1310276))) (q (q (w 0x3924002467f8202 0x1a0616e80011812 0xd7a34fc6bd16bd 0x11f46cc8017001a) (w 0x15843c385670a5e 0x1ec506435f8d7a 0x1a8e4bb868a8d43 0x1aae6ec8c1d0951)) (q (w 0x2c1c757471b85b6 0x27f2397ca1312ee 0x2bd23c4c22b0ad6 0xa9c36c47978456) (w 0x1e7e01d8f5e8db3 0x18f411583ad15d5 0x1f463a6839a8f9b 0x125401d80370951)))))) (q (q (q (q (q (w 0x116422e84c4806f 0x229679d8cda8fcb 0x22e628a85030019 0x23d632683c71669) (w 0x69a4e7c56b1851 0xb0a4f3c0c901a2 0x6324f8c0e1068e 0x126466f418d89ba)) (q (w 0x38c19c8776940b 0x278c5418be101ba 0x1894399872905d2 0x1ec1fc4a6d854e) (w 0x171c34543f9878a 0xa9c2f743498692 0x2bae64186569533 0x2c1e0d48b2f035d))) (q (q (w 0x18412080d502d5 0x1086210839c81ab 0x233a4e7c215139d 0xe8c2994b2f8a5a) (w 0x2cd628184a68a67 0x15ac456822b1469 0xa9c6398eae946b 0x2d9e3008c1a967f)) (q (w 0x5b25bcc0fb1a55 0x142c2af4b838612 0x126407a84a6970f 0x26361b4898c9717) (w 0x2f4e4128d17128d 0x5cc253802f17b9 0x2f762858b791a72 0x1ab4179858d1725)))) (q (q (q (w 0x1aca603c5350d62 0x2d2c1048d0b05e6 0x37a460386190cee 0x345c29a86bd0c8a) (w 0x2d2c0a58ee88413 0x345c16e8a650c32 0xbcc3f285e0980f 0x1ac43568c1186ee)) (q (w 0x191468b8209180e 0x301e6fc85350d7a 0x306e20584150a39 0x307664883bb0019) (w 0x1364228842f1ca5 0xe544ed84a89857 0x1efc3ce857503e2 0x18742df862b0bda))) (q (q (w 0x276c2534c538ad2 0x314a63dc4eb09e6 0x38246404c5388e2 0x2ad635f8509156a) (w 0x1a8e5ec86a30f7d 0x1584232850b0bda 0x230c2df853d147e 0x394a55acab5119a)) (q (w 0x36a2640c48108f6 0x5aa641c40f0a1e 0x39140b34c9181ee 0x3daa657c8bf117a) (w 0x32042b34cc78d7a 0x333c0f287fe999f 0x141c45e4ccf8d7a 0x14e44318e53199e))))) (q (q (q (q (w 0x218a667c53d0a5e 0x142c55a884303ba 0x22f4667856109d6 0x4f409987dc956b) (w 0x2ad635e8ab4999f 0x218a39bc5030e6d 0x23047858cd783d2 0x7dc3ff4cdf956a)) (q (w 0x113c67bcb1319d7 0x17641514d0b88b6 0x23040aa8ceb1a96 0xd47298d0b12da) (w 0x35e42548dd90e6e 0x1c0048ab51182 0x5943328b1719be 0xffa39bc6410cd6))) (q (q (w 0xf441d28e45085e 0x229441f84591ca6 0x1cdc30e8495092e 0x23043358b1702ca) (w 0x337c0038641156a 0x1cde5968cea87ff 0xf4422d844f1836 0x2ad446085a3000e)) (q (w 0x1adc22f87369a17 0x2ad446085a1047a 0x30ac56c445f8c82 0x17642d0845f047a) (w 0x190455a840b1836 0x15340e48cf688bf 0x23042d0823d0d6e 0x179239bc641156a)))) (q (q (q (w 0x10bc39b85d10d46 0x117c72985150876 0x8bc46685bf1a16 0x22fc30c861d092e) (w 0x230c66f89f50952 0xffc2d188bb08e2 0x10ee2758ab51182 0x268c3df86011991)) (q (w 0x117e2df862b0bca 0x1adc11e8c530b41 0x190465384db09b2 0x233422f85d10942) (w 0x13ac21d8395045e 0x23042d188bb08e2 0x1a8e1ff88c3156a 0x152c39bce930b41))) (q (q (w 0xc2433181551a96 0x2432086a302e6 0x337c01a802f000e 0x17442df8b6b0ffe) (w 0x22fc11788cd08be 0x11c4275843b072a 0x2ad446085a31176 0x306a0aac3ff1186)) (q (w 0x32ec22fc45b165a 0x2dac3ff815507a2 0x22fc11788cd0b7e 0x22ec4618007156a) (w 0xe941ca83ff0b46 0x1ada0aaccdf0876 0x136c31182bb064e 0xf1c2c684c1194e))))))) (q (q (q (q (q (q (w 0x25b465342bb8b12 0x4fc15d84c309b2 0x190421d84a102aa 0xffc2d18cdf0012) (w 0x1adc2a58cd682ab 0x1d642fd8d628577 0x16841d483e115ae 0x16fc2ec82bb047a)) (q (w 0xe944668e530c56 0x187424b88bf072a 0x12b46578619091a 0x11c40aa84a71406) (w 0xffc2d188c31176 0x2ad4460864119be 0x117c1ea4155821e 0x119423a83f70ffe))) (q (q (w 0x8f604180071182 0x20c23c8f1b1659 0x5cc5f38a648577 0x2e143e486050e66) (w 0x16fc31581570bda 0x2ad411e808309d6 0x19f446288bf0c72 0x11e40f387fe847b)) (q (w 0x13c1fb842f1ca6 0x3c2c038886300b6 0x55408784a1047a 0x125c24c8ab51182) (w 0x1ccc57740719176 0x22d443187a50456 0xe544738f0b18de 0x22ec03884ad1c8a)))) (q (q (q (w 0x231445f88811636 0x79e2df862b02aa 0x3c2c532889310c5 0x22ec5d683a302e6) (w 0x1fc469785f71636 0x1e743d087330f7e 0x31ec1ca8c6f0f4a 0x22fc0ab81e70952)) (q (w 0x23043158155118a 0xba20f3c5bf156a 0x1e8439987f10bee 0x31ec1ca8c6f0f4a) (w 0x2994115862b0952 0x2ecc4d7423d82ae 0x1e6c3998a2f15de 0xe542508c6f0f4a))) (q (q (w 0x11c42da43278456 0x8f419384ad00e2 0x18fc0f3866b14ca 0x22fc31c810f02ae) (w 0x23043158155118a 0x210a038c5bf156a 0x1ae410181e783e2 0x80e4668ab51182)) (q (w 0x80c11ec1f113b5 0x80e55a88c1117a 0x233441282dd061a 0x36ac6c28fa2864f) (w 0x233435c89ef0612 0x1ae418689ee87ab 0x13221eac3d5119a 0xbb41798623131e))))) (q (q (q (q (w 0x2ccc339863f07aa 0x125446686b913de 0x33942898fa485db 0x3564798853f1ca6) (w 0x19cc31f849505da 0x26b2176c8cd0d72 0x233435c865317ca 0x2d140a3830087ab)) (q (w 0x41445a83f30fba 0x178414a86c7064e 0x19cc34b8d590b46 0x281c1ea84990c42) (w 0x3cc46fe8cf515e2 0x8bc46686b90c7e 0x8be46682ed117e 0x80c5cd811d1041))) (q (q (w 0xde453f4301919a 0x231418088b514ca 0xbb445f845d0bb2 0x37f4412822f1186) (w 0xbb646685091182 0x218c0f182031041 0x23041768e310a96 0x78e46685091bfa)) (q (w 0x240c50f83271169 0x1ae4440822f03c6 0x53a0f1c8bd119a 0x50c5fc42038a8e) (w 0x42a0a1cb010292 0x7d4410422f800e 0x15d456d824885db 0xc9e35f843e8603)))) (q (q (q (w 0x15842b3852d1901 0x2b242878e5287ab 0x22f21eac3d509fe 0x25e42ab43f389f6) (w 0x10ee156877687ff 0x117610b88d118fd 0x210a22fc0270d9d 0x138431144c183be)) (q (w 0x138606480cd098e 0xf4a2c4cc891321 0x1b222c6cd051b36 0x2902032c06d00ca) (w 0x2458084c507de 0x5dc28e406d801e 0xfbe78581d10306 0x23022dacef50bd9))) (q (q (w 0xfbc3ee45fb83d2 0x30ac056807f00f2 0x17ec43140ad885e 0x78c33e82a1015a) (w 0x333c03642a19196 0xa843128d0f117e 0x1e405687dd10c6 0x13ac232888100fe)) (q (w 0x1b646688c11856 0x218c4108dab1179 0x2b646081e903ea 0x114c6468c2b1579) (w 0x34a2056cc8d015a 0x37f445e42a18ca2 0x33ac46040ad815a 0x10bc729847708f2)))))) (q (q (q (q (q (w 0x140c0f388c087df 0xfbe45e83ef09f6 0xfce21783f31ca5 0x2e242f685731185) (w 0x1c4c3b087c30496 0x19743f187e10fbe 0xfcc23d87ff00e6 0xfce1f788bb08ca)) (q (w 0x18c431a8707117d 0x1f0c23285b48bf7 0x146c2fd86550fbe 0xfcc65d8485082a) (w 0x1894615842f07de 0x1ada056c0ad119a 0x140c45e43ef9de6 0x25fc4b643f39ca6))) (q (q (w 0x16d655a88ca890b 0x232c2fdcab51181 0x113c2424623815a 0x4e4467463188a6) (w 0x1c446146a38c86 0x190c383407182d6 0x23460428be89103 0xfca4bcc37303a9)) (q (w 0xfce31181e7085e 0x11e407d806d00e1 0x7dc0fa87ff1042 0xfcc20a8c1b0a36) (w 0x78c33e842f095e 0x188c2a780ad1196 0x113c440851a80db 0x218a038c42f082a)))) (q (q (q (w 0x7d40f488210d46 0x22fc0388e531196 0x19f4311854f00da 0x10bc05688cb03c6) (w 0x3a467f406d9856 0x1aec2418a3e80e3 0x1ffc35d83d4815b 0x7740f288c11086)) (q (w 0x78c4658c8d03d2 0x323409c88630cfa 0x3a633e81e31196 0x23041eac4951161) (w 0x2b43ff43f3917a 0x7840f988c110c6 0x2b6074882103ea 0x323424a8ce50b11))) (q (q (w 0x3a633e81e31196 0x22f2241c5350dad 0x2832056c0ad01d2 0x1b42b040e980f2) (w 0xf346d946238aca 0x1b5e07f8bbe8d47 0x22c666781611d75 0x210a4c7c0ff1d75)) (q (w 0x22c4431850b03ba 0x22c624a8b4b1b56 0x333c0b0802f13e9 0x162428a84c082c3) (w 0x5844e144c1892a 0x3bc50181610982 0x14c57244c18fba 0x1b5c26049a3892a))))) (q (q (q (q (w 0x2302260c4951346 0x5860b084c11162 0x2f442df897d0f7d 0x2cb43ff84c18c56) (w 0x4f41e98c1b08b6 0x55446283950cfa 0x78c24a8d7900da 0xe8c45d88c3156a)) (q (w 0x333c07f88cb13ea 0x1b464484c280db 0x125446586431bb2 0x38ea036cccf01fe) (w 0x4fc036865301fe 0x276a036c161199e 0x230425789c503be 0x376403684951696))) (q (q (w 0x1b603684950b12 0x5aa0b0c0fb02d5 0x4147a941df93b6 0x1d94064838e8b13) (w 0x2b42458c881142a 0x3c117497d8a06 0x129473b84e8845f 0x26b62818f209347)) (q (w 0x34524b8c67912e1 0x26be03688210a6a 0x1ac46d682990e49 0x1b417647258ce6) (w 0x32410549c39182 0x2d2c5f68d79094e 0x280a105c649092a 0x271624a8d791162)))) (q (q (q (w 0x13ac4d7820b1385 0x1e744bb89fe8417 0x4ec0988798935f 0xc7c137836c8f33) (w 0x2acc3028be0863f 0x1f8c394836d8c5a 0x1a824e1c7d912ee 0x88c78446a188fe)) (q (w 0x213a4ffc2490bce 0x30ea50ac82d01c2 0x841cd4a418c56 0xf4422b8cb88737) (w 0x25445d9895894ff 0x16a400382dd19b6 0x19743eb8a2f14fe 0x187c310899d123a))) (q (q (w 0x12bc32986150c36 0x16a255ec0070062 0xf144a64ac98ca6 0x127c528494d8c9e) (w 0x23f603a88fc893f 0x2c52528c4810171 0x144c34c4ad18cf6 0x99e32782668d33)) (q (w 0x4a56bc1e11079 0x2e52542c5d9150a 0x2b7c5704ad98276 0x40c12f4ae18562) (w 0x7944384ae581e2 0x25dc5314b1b901a 0x3bc07f841294c7 0x154e07a85528827)))))))) (q (q (q (q (q (q (q (w 0x5b22dcc5b904bd 0x28dc2dc4b3381de 0x7bc3ff45b99666 0xc0c15282c713b6) (w 0x1d1c394838106c2 0x193c7ae86570fc6 0x5ac06d86250476 0x21644394a3780fa)) (q (w 0x20f432b87e30e52 0x36c07d8a3710c6 0x189431a807d02d6 0xd0c19f81de946f) (w 0x2e266bb894e9667 0x2ccc51b8b959196 0x97a51bce2d00fa 0x3ec585816b0106))) (q (q (w 0x210c10a8aea9617 0x2eb2599c1ef10a6 0x214599880f1aee 0x18d418283d700c2) (w 0x3fc12f4b338c4a 0x2ccc0b58b9b81de 0x16e45e48a371616 0x24c22dcc1370362)) (q (w 0x16e445f8a379aee 0x2e5409b8bc91bda 0x2be22dccbc91c5a 0x1ccc31e80450086) (w 0x2be63eb896f0fc6 0x76c48f82091bf1 0x82609a8c9483b7 0x2c2e4368b6110c5)))) (q (q (q (w 0x19b43008deb0d6d 0x28ee2848a3a9667 0x16725cac53d1db9 0x14bc258459d827e) (w 0x162608385888963 0x39c22a9c1010aa5 0x18b46a74bbf8c7a 0x1606319858097cb)) (q (w 0xfaa3ddc6510f75 0x14e466343eb8936 0x18c62a286308937 0x388a4bec49712f9) (w 0x18f46194be78c7a 0x260e31c898297d3 0x1182615c6330cb5 0x16b460a44618a96))) (q (q (w 0x2f863168be0982b 0x2d9a619c0091905 0x19340a145f18be2 0x193631d8a348287) (w 0x2b42242c5450909 0x19cc4094a358c2e 0x2b460808d409027 0x2b8254cc6371531)) (q (w 0xd3c5ea4ae19d82 0x2f5631d8e1e96cf 0x48243fce4510fd 0x51c3a94121869e) (w 0x1cbe315872e8ea7 0x22aa038c63b00e1 0x41c60c48ab8072 0x30ee5098d309833))))) (q (q (q (q (w 0x13520dfc34f037d 0x16b438b434f8c72 0x13fc298856289ab 0x1c5e0fe8a1e8ac7) (w 0x2e7a629c00d04bd 0x28943e74b9f84a2 0x1a221c7c38f0722 0x1c92268c66f09a2)) (q (w 0x26923e7c5350d76 0x1a824d2c62d068e 0x142c34f46a1812a 0x320667c88ba944b) (w 0x320e29a86bb0ac1 0x3226324853517d9 0x325627d85071e7d 0x2492657c0f31bad))) (q (q (w 0x11f41e94cb98062 0x102c2ae86770986 0xd7265dc6190c1e 0x5345d5435d884e) (w 0x69c18f81d49757 0xa7a57bcaf702ee 0x3d0a663c25504b6 0x10841f24cc983ea)) (q (w 0x150c7c1442187ce 0x335e6b481e2999f 0x21a479c53111e5 0x7440b584e30012) (w 0x11ec6ca80a70826 0x15642178e6f08aa 0x22cc4798e7516be 0x29e0ee885c810f)))) (q (q (q (w 0x2de405344138a16 0x14bc73740a7885a 0x104c05385610f0e 0x18c42b240a790fa) (w 0x1584217856489c7 0x29c28385668ab3 0x39bc0f0883b125a 0x14f429c852f10fa)) (q (w 0x1af42b04b5f8d7a 0x28fc512808699bf 0x14bc2838e6e810f 0x29c2b285670a72) (w 0x1cc7358950814f 0x2224713891d102e 0x23cc51287b71cea 0x238c51f8135025e))) (q (q (w 0x335c4968f45014e 0x21c05348f38c7e 0x2542043c92d11e6 0x20c64840a79c9e) (w 0x21e35e808691e7 0x142c648c1eb10b9 0x20ec35e8b5f0ac2 0x1cac1714087810e)) (q (w 0x21c496472b94ce 0x2d7e0f0887c810f 0x25d266bc50b1b19 0x1f8c3eb8733145e) (w 0x18cc1158c2b12eb 0x5ec27f84e89857 0x29fe53f8b1489d3 0x2e9a675c0fb1259)))))) (q (q (q (q (q (w 0xd3a5d3c22b0c76 0x5ec1f7434f99fa 0x8443c443ef8cf2 0x1b2412e871d179e) (w 0x351417185830d9e 0x18f436d8a2f0636 0x246212ec56b0456 0x18845a9431b8106)) (q (w 0x2f3e13489198dae 0x24b469c84890f6d 0x2be60208af899ef 0x33e603f80790f6d) (w 0x1ede09e81330f6d 0x34f20e6c1cd0cb9 0x2b464dc8ad10c42 0x18dc5158bdb0cad))) (q (q (w 0x19746428f2e99ff 0x142c1ca8fb5123a 0x22cc0f7885d16f2 0x3216185810112c6) (w 0x205c52e848919f1 0x3216080816b190a 0x92c797857312a1 0x1f842f687130ec2)) (q (w 0x33fc32e87c10fc6 0x15ce4b1807308e6 0x13ec7378e751d51 0x22cc7da83a30a0e) (w 0x594134830b0202 0x13944bc4cff990a 0x3934663808f0952 0x14ec05180b91626)))) (q (q (q (w 0x142c27d8e6f1c4e 0x15cc40b887f0a0e 0x9a40b28cff123a 0x55c4ae88b3190a) (w 0x23b2047c30b0202 0x142c43f855f1202 0x7940ee881710ba 0x21f408088b30816)) (q (w 0x2f2c6d344e5811e 0x157c5ed893b0a3e 0x258c18285071b3a 0x23c43e83690616) (w 0x26c229dc15712ba 0x14ea2b9c49709f6 0x141c08084ad085a 0x2fac25683a51a7e))) (q (q (w 0x33da29dc1010a0e 0x275c56f879f1a76 0x26c43108101095a 0x23c0ee887c90ff) (w 0x205c23d84e492f3 0x15cc29d8e6f03ca 0x251c43f808f10fa 0x142c4bc885c811f)) (q (w 0x23a272c947011e 0x5b2047c9470826 0x13940808173179e 0x104c047887c8827) (w 0x9a40f4887c811f 0x4040b681731232 0x7a40474413811e 0xb9c1b08abc89cb))))) (q (q (q (q (w 0x40401d82d9054a 0x9a43f187330c6e 0x55c4ae81391276 0xc2c4b1865d021e) (w 0x256456488a48a77 0x187425c8ca10752 0x14ec2548613091a 0x24ec31b83050202)) (q (w 0x2574272887d0272 0x1f5c4b7810f02ae 0xc2c4b1891d0cba 0x24428e453b8826) (w 0x12b401e8497034a 0xea46df40918952 0x187424b84b91cde 0x2ab20d2c647091a))) (q (q (w 0x322c6538acb033e 0x14742818b188a3b 0x2ecc4ac81a51362 0xe9401a89511a96) (w 0xb3c0fb88170122 0x9a409c893b0a76 0x22cc087813502ca 0x18dc182854f0202)) (q (w 0x28bc4b7815712ba 0x258c047865d0fae 0x139443e84130616 0x5dc6454091923a) (w 0x147624c86d30306 0x33e429dc1f7102d 0x21f4048816b0a3a 0x23c2a7810109ca)))) (q (q (q (w 0x5ac28e831a8123 0x244047854f0202 0x39bc229897e8637 0x147c1fb842f0d82) (w 0x25bc25c84b70752 0x197424684970fae 0x4e41d1899d1276 0xc6c087816504d2)) (q (w 0x153c08088b31f6a 0xc2c4b18637011e 0x2440ab841312ba 0x7dc52e88168637) (w 0x73449d8cd50f6e 0x258c048831b10fa 0x55c209895d0616 0x1aca047c08f0202))) (q (q (w 0x3b45a040918d82 0x284218dc2b101fa 0x4cc6c04413827a 0x1476047892c89cb) (w 0x3192369c3bf07f9 0x2cc23dbc6270ad6 0xb5416b8333041a 0x3bbc2f5487f8b7e)) (q (w 0x1f0c3f087910aae 0x104c72b48a58fbe 0x232a459c8bb175a 0x1b445e495d9bf2) (w 0x1f7c2bd80751042 0x323405688bb0cba 0xfcc0f188cb119a 0x23340f188cb191a))))))) (q (q (q (q (q (q (w 0x12b41ca88fc815b 0x1c1c2c488bb0752 0x14d42858c8918b2 0x1b441084950c8e) (w 0x20840f588431a2a 0x1554591406d80da 0xa1c1cd83810be2 0x1d2c6a885d70492)) (q (w 0x11c439a87150f72 0x16fc45b88c71482 0x78e056859f088e 0x17c41cdc71517e1) (w 0x3ddc34582170cde 0x25dc3ce85bf17ea 0x31fc41b875687e7 0x208401f83b9096e))) (q (q (w 0x16242698393120a 0xd0c5ec8e3f13b6 0x16fc31588b7118e 0x15da01fc8bd015a) (w 0x1804337828704d6 0x18ac40188f70702 0x1dd422387e30e8e 0x1f7c3e185ed0b3e)) (q (w 0x1f643ce89770b7e 0x394c29c8b8684d7 0x1f5c4b7803f14a6 0x230445d8bd908ca) (w 0x9ac1a18e3f099e 0x1d1c38981e307e6 0x167c3ba84470fc6 0x25dc3ef87c30bda)))) (q (q (q (w 0x18d432b87d90f3a 0x231445e806d117e 0x231c056862b0b7e 0x134151403f916e) (w 0x922026c3a907ba 0x3ddc14285f107be 0x1341c98e3f13da 0xd0401f83d70b52)) (q (w 0x78c1358343066e 0x17b42e884470b3e 0x25dc4b787c30eea 0x1f7c3a387130f3a) (w 0x195c3f187d90fae 0x22f403688bf0c6a 0x16fc31588b7118e 0xfe32980ad118a))) (q (q (w 0x188430e8a85107d 0x19044ed8c7b14a6 0x15d2026c5a309e6 0x17441ca877512d6) (w 0x18742b482a3094a 0x134186894d0476 0x26e465787dd078a 0x16fc3158d8d0b46)) (q (w 0x13cc42184eb117a 0x1845fb404d815a 0x554256839503be 0x1f0417682ef13b6) (w 0x13445d84710bda 0x13ac05685bf09e6 0x11942b3404d917a 0x1342fd406d8bda))))) (q (q (q (q (w 0x13601f88cb118a 0x294c1cf83f90b11 0x78e1e28cd883bf 0x88c03083950601) (w 0xa8c1fe83f50ad2 0x394c2ec83bd1b42 0x78c2c483ed0a06 0x22ec3ff85a303be)) (q (w 0x18ac232847108ea 0x22f446580ad0b7e 0x1ab4331883e83bf 0x394c28f85d902da) (w 0x1454281861d0aae 0x276c0aa84ad0952 0x15d41ca81f51042 0x19b4300879d0f22))) (q (q (w 0x17b45c287bf0f8e 0x23040f3818f03be 0x18ac45e804d0b6a 0x232c32080ad0b7e) (w 0x1c7a01fc8c5007e 0x19bc67187750baa 0x2de4460404d8ce2 0x167c3528a41117a)) (q (w 0xcdc1a085ed0eea 0x1e744bb87c317b2 0x1f643ef826b072a 0x231c3198d8b0f6e) (w 0x2b401f85bf116e 0x13ac03388bc82ab 0x22d453288d080cf 0x1eb40f38ccb03bf)))) (q (q (q (w 0x1ffc0ab803f0ad6 0x2eb41ca83f70752 0x11c445d84651a5e 0x230405685bf0bda) (w 0xc060aa88cb156a 0x2c8c34583410099 0xe5418087f100ce 0x11ac0f3803f118e)) (q (w 0x230405685bf0bda 0x1360aa88cb156a 0x92410b804500ed 0x15ac11587891996) (w 0x290420486e303be 0x1e843898a2f0fe2 0x13463787a50f36 0x11bc23887ff1176))) (q (q (w 0x231c2f68d2f08d6 0x55c01f862b116e 0x232c55a88c103ce 0x13605685bf02aa) (w 0x22fc087807104b9 0x23444598171116a 0x22dc46387ff175a 0x28bc3e487330ad6)) (q (w 0x17dc6b282170f7a 0x22ec0338b230c06 0x1e74637839503ce 0x23042df862b007e) (w 0x25dc0aa88cb156a 0x7dc056804d0f7e 0x5544658ab51182 0x19ac30984a880e3)))))) (q (q (q (q (q (w 0xf5c2d388bd13b6 0x79c0c7857d00e2 0x5544658ab51182 0x1efc3ce8c6f072a) (w 0x16fc315803f009a 0x324c1724071815a 0x2c8c2fb86630cda 0xf6c45d806707f6)) (q (w 0x9242e883a900c2 0x8ac64d8ccb0c7e 0xe540388a650c76 0x1e744bb8a2f18de) (w 0x1efc3de87330e26 0x23040f3804d0f92 0x55c0aa88cb156a 0x15ac05685bf0c56))) (q (q (w 0x1d3c635404d807e 0x13417640678e3a 0x188c29e886280e3 0x89c2c1407783c2) (w 0x1dc46041558baa 0x1c6026882100e2 0x208403886bd1a29 0x29046004071809a)) (q (w 0x1c418940778b7e 0x19c2f64071809a 0x9ac3e183370682 0x18cc6c587b70fbe) (w 0x232a033c5d50b7e 0x22dc46380671a2e 0x134410845d00e2 0x18ac2df803f0ad6)))) (q (q (q (w 0x1c468b4067815a 0x232c3198d8a83bf 0x1dd43e08a2b03be 0x3454056803f00ce) (w 0x1722033c04d1042 0x77e2df846d13d6 0x1dac06280c102bd 0x2dd446540c18ad6)) (q (w 0x82c45f8ab50226 0x1fbc4828b23117a 0x15fc4e084930182 0x231c37b871314ce) (w 0x19bc17688c100ea 0x19c0ef88b70d4a 0x134410856b08ba 0x2b431585bf007e))) (q (q (w 0x1f8c32e895c8183 0x197433388ca818b 0x1c445b88c704d6 0xf5c2d382ed1182) (w 0x19c02680ad0afa 0x301c4654071807e 0x28ac613865d117e 0x1dd43de87c112de)) (q (w 0x1c419b80c11382 0x299c753822b116a 0x169c46080c50e26 0x19c1eb807505da) (w 0x15ac026882108ba 0x18ac2df803f0afa 0xfe45b88c7015a 0x230a026c3ab18ed))))) (q (q (q (q (w 0x2bec173403f807e 0x19e31e86db12de 0x354a038c3a50959 0x198c69140ad9742) (w 0x12544588c9e8183 0xf0c0428e78818b 0x105428d41e7898a 0x180c53e420b8816)) (q (w 0x97630f8704844f 0x9ae1318ab11539 0xbb626685950d6d 0x368a180c6730d81) (w 0x2dcc65043c581ee 0x3dfa1edc6330caa 0x25405b43df889a 0xfce1b386cc87db))) (q (q (w 0xfd6010802715d5 0x2e1a1fcc5c70bd9 0x10544b844098a7a 0x107620e8c1c889b) (w 0x325a22ecaa91be1 0x4a249c52f0a72 0x1ac2196c3eb065a 0x2b821f5c6470cf2)) (q (w 0xc449144cf860a 0x29746d78f0289a7 0x146e07d81b11b1a 0x2c1c18586c10975) (w 0x2c4c059826f02ce 0x31c40ad81bb037a 0xadc1d289ad0352 0x4e47818931011a)))) (q (q (q (w 0x5ac0b98daf095a 0x146e28d80fb0362 0x15d60d881351e05 0x1e4c24b832101b1) (w 0x28404f8c7104c6 0x36645081cf0146 0x25f4190c32504c5 0x28c0e480a118e2)) (q (w 0x72604a80931142 0x9c4192c54b18e1 0x7242bfc1d50af7 0x24c04681a101b2) (w 0x22841b980950336 0x2bc23140d98126 0x6745568c70815f 0x2c4231419b8a06))) (q (q (w 0x16c02c85df053a 0x2c143c98013037a 0x23406c80a10336 0x146a0d0c17b012a) (w 0x14c05741c980f2 0x17c22780b880a7 0xa4414c828b00a6 0x5ec00981a103ae)) (q (w 0x66c58281ab0f26 0x28406c808d012a 0x17e2818b1c80a7 0x14e04a857b00a5) (w 0x5e41b9854b03a9 0x24c450805304c6 0x36402f8c710146 0x2542bf4053812a))))))))) (q (q (q (q (q (q (q (q (w 0x3cc3c9809f032e 0x22841b9808d00a6 0x248a029c9230126 0x145449140af81e6) (w 0x31c4138892281b3 0x2bc0d480d9032f 0x66e0bb80530146 0x2dc217845118e1)) (q (w 0x69c0d4831f09b2 0x66c0e880af1142 0x3c320cdc17700a6 0x7d449e41a188f6) (w 0x6a405b81a10517 0x72c064883115ee 0x22840cd8575038e 0xc920cdc17700a6))) (q (q (w 0x28c0cb41a189b2 0x6a406c81a103aa 0x66c0bb80530192 0x136406c8c70832f) (w 0x5dc0e780a303a6 0x36405781a881b3 0x66c0bb8053032e 0x366351825e815f)) (q (w 0x2ef474180ef04bd 0x141c0384197892a 0x68609e86a28337 0x275a0e3c2af0875) (w 0x34d20e5c2b1060a 0x4bc12f41cf80fa 0x34fc076825e863f 0x10be29884e8864b)))) (q (q (q (w 0x19e429f817f13ed 0x18dc10a8a6c82ff 0x1a0c7ca84ac8877 0x91c35b44d989d6) (w 0x5ac03e825e848f 0x14fc46744e991e6 0x141c4ef45318c92 0x1fd22bdc1010aeb)) (q (w 0x97c15c8003093a 0x104e09f84130f8a 0x12760a6814504bd 0x51459c8b2f1839) (w 0xfd44e0457f8ca2 0x162628e883a8b07 0x24ca2dac4f31099 0x30c449745c99972))) (q (q (w 0x134e26989308baf 0x251a2f8cc2f1055 0x14bc1f545fb810e 0xadc582825e87d7) (w 0x78434f88648c47 0x142c0f588448ca3 0x19460fa88d90ca2 0x2fd470b80db09b1)) (q (w 0x97a26cc2150f3a 0x238a333cd8d195e 0x1a7e46d8d771b2e 0x5941fd83a304bd) (w 0x37b41e08003027a 0x33d447140038b46 0x23620b2c8db1aee 0x1254351819703e2))))) (q (q (q (q (w 0x35dc4718d85108a 0xf1c24243fb91b6 0x140465284858bb2 0x58c5018de513ea) (w 0xc0b2866307f6 0x35dc471869f11ae 0x236c328882314ca 0x596288869a8007)) (q (w 0x5ca001c00311a9 0x4cc1c786d701fe 0x125400181fd027a 0x3bc1c743fb91aa) (w 0x27d21c7c495193e 0x1a8c1c78d0101fe 0xfec1c7c4951372 0xfee00188d503fa))) (q (q (w 0x144664f86d702e5 0x2b42328cd7713d1 0x18846bb803f16a6 0x59c47186510a22) (w 0x26e446d83fb11ae 0x208a1fdc00311aa 0x23641fd851183ea 0x37cc001c0031a2e)) (q (w 0x194607d8bdc87f7 0xfec34fcd77007d 0x1b361a0871e8d4b 0x1a944188c170005) (w 0x1dae2d18df88d4b 0x28943cdc1e110e5 0x1eb63528d771246 0x1eb43eecdf3007d)))) (q (q (q (w 0x35dc42947ad8006 0x1eb435281eb0fdf 0x24321fdc3fb007e 0x21c0018f7903b6) (w 0x3de419341db87f6 0x76e1fd808703b6 0xc9e10a8a131485 0xfee19384eb0e5d)) (q (w 0x59a352c3771751 0x127406c47ad9372 0x7f409f838e81b3 0x35e406c438f8006) (w 0x16423fac5171df2 0x36624e80d90572 0x20b46bb810d1075 0xfc18481f51062))) (q (q (w 0x1fd22c8c003060e 0x3c942f887f5892a 0xc244188d771076 0x16440018307007e) (w 0x1ffe2ec86ac8b23 0xccc401c5bd1965 0x16460fa85909043 0x210e4898d771239)) (q (w 0x1d9426481d91a4d 0x17c4320849513de 0x2a320ecc5910006 0x17c401b869f0aa6) (w 0x209441d45539062 0x4fc0a6849d0aa6 0x7d42c8800303b2 0x154e01b8cb483b3)))))) (q (q (q (q (q (w 0x243c42181670be1 0x218e6bb893a9087 0x1c3a450c06102e5 0x7a4254887d0c42) (w 0x3ec45084d7072a 0x8546bb883b1632 0x16440ec8843104a 0x210e00181f50be2)) (q (w 0x97a450c1e910e5 0x5cc69c813100fe 0x22d607d8b831167 0x22d445bc1f7101d) (w 0x210c41881f110a6 0xc2c881f50be2 0x22ce459816c9087 0x210e2c889b91085))) (q (q (w 0x1ada45dc1f110a5 0xbec60d8dc50b1e 0x2c5c77888970f3e 0x72c0808e7b1792) (w 0x19045108cf11e4a 0x7f465182b10d4a 0x16440ec8843007e 0x37820e5c1db0006)) (q (w 0x16fc315879d12ee 0x17441ee8a8683b3 0x1efc12287750bda 0x88c0ec870b0ee6) (w 0x2ac454682fb041a 0x36ec07e8333143e 0x237c192810f15ba 0x7f4320857d15b2)))) (q (q (q (w 0xac4352893d0b7e 0x24846788850848b 0x3a5c38581d90686 0x2b2c523458f8562) (w 0x20bc2c7820d1582 0x1a9449e81fd048a 0x26e448842458562 0x2482122c92f048a)) (q (w 0x24bc12289470f5a 0x27ec2a980d8848b 0x3661228921092a 0x24bc0b38d770bf5) (w 0x24f406c803f071e 0x76c00189211372 0x6340d342458396 0xc06c869e871f))) (q (q (w 0x154e0ed81cb127a 0x43449787f5148d 0x9144178553128e 0x72c00180d91242) (w 0x1fd449040d983b6 0x24bc41781eb10a2 0x251c1848307021a 0x364183803f1aee)) (q (w 0xc0ed81cb127a 0x3660428f588007 0x78c3ea83a31545 0x143c27f800c8397) (w 0x78e315892283b7 0x2422122cacb035d 0x35e22a9c5050a32 0x3d416c458f9172))))) (q (q (q (q (w 0x8546144591856a 0x424186469f854e 0xe423d6ce45095a 0xe460b583c500f2) (w 0x329a3fac5211e81 0x3182421c4fb11ea 0x129244bc5bf0c56 0x163c64f48bd892a)) (q (w 0x3445c8070917f 0x13b433783fe80e3 0x50e2a4814287ff 0xc32460c13d04bd) (w 0x142461a8d7b19f6 0xc16e86bf1ef2 0x1b741b4881a9187 0x159c2b084650a7a))) (q (q (w 0xc08388190686 0x20c46bb803f0b7e 0x159c2168d88918b 0x129c25684970f0e) (w 0x14e46de48c5918a 0x20646c481ef0fee 0x231427d850b0a0e 0x2316461883b0d7a)) (q (w 0x1ac42e8866d0d19 0xd9c74f468d8d66 0x20bc462882a918f 0xb9c0e382e2918b) (w 0x36220e3c2dd0002 0x17646d248cb88f6 0x23460b3886c919b 0x21bc6bb85fb1ef2)))) (q (q (q (w 0x237e29a853d10e6 0x35642fd855906dd 0xda46b4803f11be 0x190435e83eb119a) (w 0x24821b7c3610006 0x37a449783eb82ce 0xfc6bb85fb181a 0x237e3208d69127a)) (q (w 0xc1b4887106c2 0x17ea4a6c8c506de 0xc924aec6b90f06 0x29fa192c7d5056a) (w 0x12fc30d861f0566 0xc9409c88910446 0x34e40b681730492 0x21443e480f90e26))) (q (q (w 0x24f403981ef17a2 0x34dc192496b9222 0x25ac40683259a5a 0xfc18589b912d7) (w 0x253435c85fb12ba 0xd841b7836910e2 0x23140d980030c82 0x27cc69c87d486df)) (q (w 0x214419980f9097e 0x203423981ef0dba 0x16fc4b58373064a 0x244449e8d77007e) (w 0x34b45688920864b 0xc9443881e5101a 0x35dc01f89b90c82 0xc9641285fb127a))))))) (q (q (q (q (q (q (w 0x2bca4a6c2a71365 0x122c78385051f3e 0x21444a683330d2e 0xb7432081b103ba) (w 0x17ec35c86730006 0x38d24a6c93d1aee 0x2e542828e310bb2 0xccc19e848b10a2)) (q (w 0x237c7948dad1366 0x19cc35c894d10e2 0xa9c49e8d770bf6 0xc192830b007e) (w 0xc961b788c50366 0x242246fc0611be9 0x1afc7a8850d0a12 0x143625886731e26))) (q (q (w 0x1cde2ec844f0e6d 0x1dda460c8c11601 0x19c454882e7017e 0xa9c16e80010bf2) (w 0x1b9c0c880e6929b 0x2fc3bb86c3063a 0x454882e70452 0xb14109894d05ba)) (q (w 0x2f84316833f058e 0x64636d82a71426 0x24c429a89c51245 0x1a2427581910c7a) (w 0xb141638213129a 0x1b6c509897717c2 0x23bc39f87411296 0xa9c19f862d1ad6)))) (q (q (q (w 0x17ec35e8d69007e 0x6cc00186410a1a 0x646462832506de 0x35e407781a10719) (w 0xc7624a8a03117a 0xc9646081331601 0x129a1b7c1391895 0x125427584f31f6e)) (q (w 0x151c440450d905a 0x8344fe4547878e 0x187c2b4822305b2 0xef46d085d90546) (w 0x230624b8b349103 0x185c5658f111b0d 0x23046c48da11102 0x6cc415810714a6))) (q (q (w 0x35dc01f85bf0c56 0x23161de8f809103 0x20c40c886411101 0x22060c88f250b46) (w 0x16fc4d7858b03b1 0x176445f458b92ee 0x253630f862105e2 0x8345fa84eb1831)) (q (w 0xccc4a682d912bb 0xfc41581070b16 0x17b43df8f251aee 0x16fc0c8882908e2) (w 0x257416d496b9062 0x147c3ff495d820e 0x2e142ab8d890cda 0x306433184eb0a2a))))) (q (q (q (q (w 0xfc315864112ba 0x1f1c3c887bf1aee 0x9c42df84710bda 0x20c4414882b1e4a) (w 0x162a3ffc96b0322 0x1efc40d87ff0666 0x20ac2f681e9020e 0x3c94440882908e2)) (q (w 0x20c46bb85bf007e 0x24640b947ff8322 0xfc185810115a2 0x220649187ff0c5a) (w 0x1c2057c0af04bd 0x2bc4608b2d0146 0x6440f8885301f6 0x3a63ff80e91246))) (q (q (w 0x64407480531175 0x642074c191116e 0x1fc05748b783ee 0x86a0e4c1c90a36) (w 0x924121870300de 0x17141128e411522 0x38cc2f68e9f118e 0x25dc38687c318be)) (q (w 0x1d043a187450db6 0x18f416e80010e7e 0x34b4568421b8aae 0x19b45c2451b8616) (w 0xd8c35b8e5f0e07 0x86c6b5836106ce 0x19042be85570a42 0xc4a582dd0002)))) (q (q (q (w 0x231c719421b8322 0x1e3c13087c306c6 0x6442be821b0f2a 0x86e19f894b0006) (w 0x86c2e38dcd14bd 0x244c28d803f054e 0x1104229847908a2 0x26b4275851518e2)) (q (w 0xc23280fb0392 0x6440f8885300a6 0x1dfa0e4c8b7101e 0x4399826117d2) (w 0x248a10dc2a705ba 0x1ffc44080e90392 0x3a649881911142 0x20220e4c1e90321))) (q (q (w 0x97c36b8d2d03ee 0x34e4448812f0c42 0x35dc01f817302da 0x4be07487ff0322) (w 0x6440978d770479 0x3a2097c0e90ffe 0x4bc185803f1aee 0x2a2c683412f8ffe)) (q (w 0x146c436423d8c56 0x35dc01f81e91ae2 0x1ffc0c880e9025e 0x34b469c825881d3) (w 0x4be1858d5b01f2 0xfc228cd7710e5 0x206c41e8d71025e 0x4be0c881f101d2)))))) (q (q (q (q (q (w 0x146e07481b30285 0x6440f883c50fdd 0x1c346bb880e8e1b 0x7dc07481390a36) (w 0x35dc418451b8322 0x146e01f851b0e1b 0x15bc1e0861d183d 0x3a400182dd0c82)) (q (w 0x1efc1ca88968adf 0x143408384950952 0x20a4238882b0bda 0x64479288310b7e) (w 0x146c2b780e9095e 0xc2c3e281428a1b 0x6cc28d850d0272 0x3e32074c12f01d2))) (q (q (w 0x7a4074412f89e6 0x144c49140e98322 0xccc36e85bd0d26 0x302286c6730916) (w 0x146e682853f1b36 0x14341b08369181d 0x11c428d848518e2 0x33d43398de91226)) (q (w 0x19044a88acd104a 0x143607480030322 0x37a42b7c1671245 0x14344a88931159a) (w 0xe4429d450d81d2 0x6921c8c1f110ba 0x1adc739836111f6 0x102c2ec854b1e22)))) (q (q (q (w 0xe44087826900e2 0x217416e86190932 0x21f431e82a703e2 0x198c15141a583d2) (w 0x39346a5844f0e6e 0x135c03988170146 0x1b5c1ca803502e6 0x12a42ec854b000e)) (q (w 0x21f40d288bf193e 0x24b449d88c103d2 0x24740d982dd0c82 0x7c442e8ceb042a) (w 0x3a4286851d007e 0x22fa01ac1910006 0x217467584951afe 0xd40c880e903e2))) (q (q (w 0x5b201ac0e9125a 0x8e458a41a58616 0x2a4c1ac83510473 0x1a8c009861d0916) (w 0x21b2134c531079a 0x1ae439241c98392 0x1f2440185ec86a3 0x393c73587130666)) (q (w 0x14340c884710006 0xfc030890d0723 0x72409c81a502d6 0x7c442641a5806a) (w 0x379428086e08393 0x69424a89f5063a 0x9620d2c0350366 0x6cc07580f704d2))))) (q (q (q (q (w 0x1ae4242882502c6 0x69401a81f1109a 0x68412f41638322 0x125407f825981de) (w 0x296a0b1c1a502c6 0x6420d2c16701f6 0x154c4d5426983e2 0x20242de8a1d0796)) (q (w 0x265c23880730bda 0x247c4c6890d11a2 0x2a94125822300c2 0x1c9c36d8a9b0f86) (w 0xa9c10a89a90e42 0x3ac07b803f04be 0x36c134884d01f2 0x58c0018191034a))) (q (q (w 0x3cc207cc0350a1a 0x3b4c0d38553037a 0x23435c8f291526 0x1cc0b58809132e) (w 0x6cc320839100c2 0x265a0d2c19103d2 0x2da40b68173005a 0x21340d2803f14d2)) (q (w 0x24340f4826911a2 0x247c01a80f90322 0x145c42741a582c6 0x1ae40c88a0703e2) (w 0x58c07c81a502ce 0x3e64158035806a 0x344d382031bb5 0x327c280868f000e)))) (q (q (q (w 0x12241668de51406 0x2aec334830d05a2 0x125400182dd0c82 0x3a441d8167105a) (w 0x20ec35c80f9006a 0x36220b1c03501d2 0x1ae424584850a36 0x58c4128dd30ce6)) (q (w 0x20ec07c8167105a 0xd60748641006a 0x32ac55240f9937e 0xa8c2548223072a) (w 0xef42ec861d0ad2 0x23045298e6f1b42 0x8540f8885d01f6 0x20ec28e803f0c5e))) (q (q (w 0x1434074819101f2 0x24b207cc0350b46 0x168c67a80f901d2 0xdec0ea4035806a) (w 0x2b2c3b740e98142 0x5dc07480f99332 0x36e407c40f181e2 0x266207cc67902f6)) (q (w 0x58e07481a70126 0x24820c8c1f50069 0x6966f481910d7a 0x3eba101c1e110e1) (w 0x6445234269801a 0xd42818a46859b 0x21c4462880c863b 0x5c01a81e103e6)))))))) (q (q (q (q (q (q (w 0x644502839f063a 0x72c23c8e34863b 0x203408388c10a2a 0x6440f581f310a2) (w 0xfc2d18035063a 0x1eb218ec76b034a 0x230400943918746 0x294c0e584790797)) (q (w 0x7cc428880d020e 0x2e2c01a87d503d6 0x19042d1866b0722 0xc740c8800305ba) (w 0x69601f81a50ed6 0x24444978075168d 0x72c060883e8397 0xf441ca845708b2))) (q (q (w 0x187424a84ad1c42 0x4243cf8619091a 0x19041d4825f185a 0x3065c580350006) (w 0x1abc2d082910d89 0xe94331800d0bb2 0x125c2568e2119b6 0x4243cf86190c3a)) (q (w 0xc16e8641185a 0x3065c5825f0182 0x327c08381f5148d 0x304003831d806a) (w 0x5e41378b148723 0x6a405b8c1900a2 0x1d74406809f141a 0xe541d3842d086e)))) (q (q (q (w 0x21444388107095a 0xfac2fd81eb03c2 0x2444497893d00ea 0x3040038011006a) (w 0x8e205bc391092a 0x445658353069a 0xe9c21b81af0023 0x5e60038107095a)) (q (w 0x2de01a81f5016d 0x8e664f86211a7d 0x41c166c2cd0069 0x2dc30e831c869b) (w 0x72a05bc0c1000e 0x3041e6839503ea 0xc24680b70752 0xd3425640b7806a))) (q (q (w 0x37da05bc391016e 0x2dc205849b1af2 0x72e0f0886e8183 0xc7601a85350a7a) (w 0x12b408381eb109d 0xc74062855d1caa 0x2dc35e81fd006a 0x187477f8178818b)) (q (w 0x2b5c0838c9f091a 0x18f43de896f03d6 0x16fc0364179823a 0x1e6c28f853d02f2) (w 0x337c05b406d8a7a 0x31435e806c82f3 0xc01a854f0bf6 0x5e405b8b8b04be))))) (q (q (q (q (w 0x2dc01a81571186 0x12b40cd8ca480db 0x1b46168109092e 0xfc0d280b70182) (w 0x2de1a1884e80db 0x30625084a30e35 0x177402c81d106f9 0xca430b873708aa)) (q (w 0x233435685650656 0xc16e86411202 0x29142d040c58bb2 0xb645cf86c50e6e) (w 0x12a435586170c36 0xb74320849b0d5a 0x97c08485d90006 0x13ec06285390912))) (q (q (w 0x1224284850b0a0e 0x4c62940c58d7a 0x13ec24480c502f3 0x7d448840c58a0e) (w 0x1b406282cc8337 0x80a166c03f034a 0x2b2c18ecf1103ea 0x12a401d82d90653)) (q (w 0xbc430b861d193e 0xd4320894d0bb2 0xca2178c1fd020e 0x190401d80c11982) (w 0x198c11c81fd006a 0x1454244817905e2 0x30606281070a06 0x1864310831d19e1)))) (q (q (q (w 0x190433180c10952 0x5e417881fd006a 0x41c28185150912 0x1aac16c40c1818a) (w 0x3b6c356897f0c36 0x644101854b0d66 0x7f401a86410bb2 0x140c28a848902f2)) (q (w 0xb3406080c5020e 0x1b60d2803f00da 0xd4060c1f51241 0x2f1c55940c580da) (w 0x299c3bb86bd0a7a 0x432087310e22 0xc01a811d05ba 0x8a47b687628473))) (q (q (w 0x14f434642cd9ba2 0xbc61b0837f0d7a 0xd432087330d02 0x24143c2431d8006) (w 0x1fcc7598bbf0b3e 0xc743b187790f4a 0x142488b470756 0x7ac2a782dd0002)) (q (w 0xb3403a81e10b7e 0x31fa166c003006a 0xd41668c5715b6 0x11a446342cd8b7e) (w 0x31fc7598775038e 0x1d7c3e189430682 0x25dc4d786db1536 0x3dec37886ef0de6)))))) (q (q (q (w 0x47431e857d059a 0xb362df80350006 0x1dd408882f7118d 0x250c11c81bf1d4e) (w 0x1b6c4b78a9b0f86 0x1bcc37a879d12ee 0x18f42be86f10dde 0xd403a8003023a)) (q (w 0xf642f641118b7e 0x12443bc87c9113e 0xb740008005063a 0x16fc001803503d6) (w 0xbc439540058732 0x4447bd80050452 0x78443682cd0732 0xc08e864103c6))) (q (q (w 0x164918927006a 0x36c0f58acf1099 0x71c1b08d588223 0x47431e81bf0a3e) (w 0x3a9c63f80350006 0x1e7436d896f1536 0x3dec37886ef0de6 0x248c00285fb0222)) (q (w 0xd40368075124e 0x3142a78003007e 0x1603681a5121a 0x143c088c1eb1099) (w 0x136c28d41e39212 0xd4320856103c6 0x14d435e84851a2e 0x473)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,16711999542),(2,136904700518452),(6,119860593524869),(8,69823804902882793772785799),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,8117526773515532419205),(24,139102516093015),(25,1351821),(26,16711999512),(27,118211795525765),(31,1474612),(36,99143871148963304418385990),(37,103374594981762691779411975),(38,12101501009351378804744),(41,716158662146629732),(46,74356280566225577106915463),(47,8080633274370178130068),(49,1261055726097432583),(50,14647043593583743614985),(51,15237402456538739040278),(54,136904701550644),(56,8043739796118229385349),(59,1010273924621897149609019056194),(67,138555177050236),(68,109961364504713),(69,1450128),(71,1135024216233681020),(72,9298276036714119807166),(75,6936754980772325261445),(77,118211795869897),(78,1396220899052937238),(83,1333204036488699912),(85,139104060407996),(86,74357756485899307659485362),(87,5866771760304721264740),(91,963856090553565245),(96,15034122265),(98,136904701640756),(99,124824616366432827151122451),(106,767569071230303730817372037129),(108,9187383872848443678865),(116,999895335215251601),(120,67102061439637163399602321),(124,4685786330016345651700061776806033),(134,1139537711398584407),(136,14228357145),(138,51509734987502575441508606129532452868),(140,540419908648873741938555603450339256377365),(141,12028610257628657418311),(144,983027758704023976658424029188),(147,13577929673411902554220),(150,16321605477540953281576964),(151,309514329703673219129381273604),(161,1040449722295509124),(170,1612353544697692207),(173,557121078272726585324201902213),(174,812155164624347527339535704085),(176,959353042561581192),(177,4503160452175312935900166657048721),(178,9445872506202488275101),(179,139102516740183),(186,10404391531424638009371),(188,119860593524882),(191,544759813907196506535418372228),(194,1013428127148531847),(195,1153060607123661005),(198,995397782834733202),(200,16711999585),(203,9335065929424986906758),(205,123158724673561),(208,1040449725516685447),(209,1035950524204638342),(210,136904701452340),(217,1335320),(223,59157582688699094747739625779695370244),(224,11363739317949035880468),(225,8191286718314182787217),(226,9224444015624163000482),(227,767558491579603399040955498500),(228,14228357217),(229,117658348077081),(230,544988887064698911),(231,905324690842787975),(236,1878069770868719652),(237,1013431426018943109),(239,563005485335814217),(241,8302030248547943301145),(243,549710364621833915466157047953),(253,1139534415213011092),(254,163),(255,123709488251078),(256,14647106643980540108804),(257,123155906297881),(258,549710363957796167558068674705),(260,6789117975588439728263),(261,1135030266232471759),(268,14228324449),(269,8782545827965852227821587633684484),(271,139104932864213),(272,11544076420),(275,15385147571205036466236),(279,810733705035423879),(280,13209409044479287418887),(281,446468079699696563647250176208109058965570),(284,75264229494204238187364552),(286,114861087508179586625478692),(287,126455515504774),(290,66497598583874693608145036),(291,74357719596932352993378470),(294,2515281262251871046538346673750044),(295,32038858770779428822024222),(297,9076766473646993825942),(299,1013431975708008605),(300,69823399142078709566185604),(302,1022417731868418198),(303,9798992004),(304,29058646076),(305,102266259734690),(307,8523251546600273862791),(308,8043730788922128744582),(309,69823804956922690296709282),(312,120410818732189),(313,1139537714418794655),(314,76169374120719644240347284),(317,1013430877135978650),(318,123155772080159),(319,1033125767164584837124),(325,15033204761),(331,11363757332347545362452),(333,16040902799),(336,999917328870596761),(337,1071984270166769830),(347,8117526762517462917253),(349,62569327638966539927036037),(353,1387141674136010772),(356,8301967182756440096913),(357,548888),(369,1396149973036613654),(373,13134604257418381697029),(374,5071211537235903418585006428446870),(375,3449161),(379,24696840271),(380,855785096552431766),(384,141304090525920),(391,9334863232799689334808),(394,11437512783995016241190),(395,886458764233279464572287639590),(396,12101528030948740333593),(397,609126650177159000425409749141),(399,716156463525970052),(400,1130507421997170850),(402,8523395679379461972100),(403,15385575466496554401845),(406,9076811512392852275335),(407,136351858475061),(420,1711436584051908637),(421,1044949476249731207),(423,421967749342211455522458759613479662010372),(424,9335174032859078557858),(426,56826890376897407092906645875910033412),(429,9335174032859615469768),(430,14020088513050675093573),(431,136904298954953),(434,1783483730783207455),(437,3800484190580187258933),(438,1711537191580508205),(439,968387732626989209),(441,105014904504479),(442,8523220018653901873302),(449,37783396506498337012621332),(451,8191286718314182819985),(452,12685025454),(453,224307217989731),(454,887298196832829572),(455,547226323740560419559297925260),(457,7708162438157791778243480163901510),(459,4280131070491999469604),(461,262470492037476336092465086468),(462,1459221259950268420),(467,112163609419908),(472,108203214751035349178564615),(474,12986944727639021772873),(475,12027664488512367419398),(476,12027736546106405347334),(482,707149264204210309),(485,7859240829084230647943),(487,126454038577249),(489,1035941177416278150),(490,139103322169557),(493,36574286151886229029330966),(495,9261301457382376915087),(497,123155906756704),(502,7674768869354344947854),(503,74357424408493127189651613),(504,136349911810073),(505,14352044305545041469484),(506,545000433883062277),(508,202318528774189),(509,15385543892920651186229),(511,37783211944483109334548540),(514,109961364119624),(516,1013427028106666141),(518,923326993851793540),(520,25300549692),(521,968384433152778393),(523,139103321907359),(524,1540298698364862486),(525,16980386005),(526,8043748803320638677191),(528,99143871148959455724503044),(535,9224385467181551575197),(536,1153060609606779089),(540,76473745605125626775904456),(541,71947000872672557847542935447664795670),(542,136349911810145),(543,1153060607929000136),(545,12027736547755672788998),(546,139103322169534),(550,1153056759973920987),(552,86869807636510),(558,4464643524682293092390),(559,14942173484365392265222),(560,968387732090118294),(563,12101501009351378804804),(577,1139537164663185614),(578,140752992264399),(580,117111411613843),(585,1013432526067826774),(590,118209782145156),(591,9076816019291618295955),(600,16980386011),(602,1540282755446259734),(605,140751515803838),(607,828761848849604741),(608,4612149944719243771921),(610,122060220711062),(613,118210990170247),(615,824258247879999636),(616,14020088509750731038780),(617,139102583201892),(618,1711466822836895851),(620,126038375570809825559814197),(623,6789226077374270161046),(624,74357276821027540949966995),(625,1153045214564901071),(626,123709487784083),(628,7416298266895443984530),(636,7261617681919395041455396650541154),(638,206716575621175),(648,100065759469622),(664,14698602646),(665,959382182840967301),(667,69823768085953089964859545),(669,138548129792097),(672,1139531116677685405),(675,9187518998433075159199),(678,1008928926440464542),(684,140752589668557),(689,9445746396065931976861),(694,222108194734179),(695,139101643505751),(696,9445732883066818846870),(697,1013430326977274009),(698,1013427027905683604),(700,609138438975003871660595593416),(701,8301994212603360354457),(703,68010010372119423368839315),(704,1612355194233610310),(705,164716274055694032269706713975612076515346),(706,7896021699202881994838),(707,1612349146650951735),(708,138550612819992),(709,15385543905566645854268),(710,74357424408493128867758280),(711,959382183176544389),(712,959370086870974611),(713,563016480653344828),(715,74357719601440902302056622),(717,544968543952085012),(718,824242854582845526),(719,14021128846212858519629),(725,8486502177488483115158),(730,954848891298914397),(731,8486515684439812726934),(732,69823325301044376195244157),(733,53803323994527478711566364),(740,1139537163924217958),(741,13429788191944442740780),(743,13134604257418785079349),(747,1139533865389334624),(752,131407076245678),(756,13578136763118928650248),(759,4612231018857042952228),(760,136903426236440),(762,136349643374689),(763,1711436585126035507),(765,138555176222816),(766,563016480049487932),(771,108211479504872670568833097),(774,15906414764),(785,66498779238544156535169158),(792,140751918473423),(806,3800484181234002878517),(808,8301994201055870820505),(814,3080313),(815,1121500773102297223),(816,1603350193733673013),(819,990909029500035206),(827,138003609215111),(831,7859159753297432559769),(837,1711436585126035516),(840,10470162529),(844,9335178530960543686844),(847,3726683693039898501140),(848,7564070381167729320071),(850,1040432681274720431),(852,9076816020390526050482),(857,140753462083774),(858,1126030763625996447),(865,1751936540138848260),(867,103915929854108),(868,1787965337157812228),(869,124825391359385098349092908),(870,15089999660526044921902),(871,1823994134176776196),(872,202317320953929),(873,8560226112736668483719),(874,126035128903311657187844116),(876,287228385944257203841720852500),(877,3383607),(878,59378997116988),(879,549700692219197857197899096214),(881,3350793),(882,1769972931565568044),(884,990909030104211613),(885,3318037),(886,2629943),(891,3547417),(892,3318043),(895,1301598570319036460),(896,14315123789751604518916),(897,9260828538734539145296),(898,824256599485046934),(899,1108007568553976006),(902,83571272753176),(903,1121496924475875481),(905,3547433),(906,14352044320389790793794),(907,12819292332),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(913,162730271121413),(914,9445872511699845349538),(916,3547445),(919,15385147562958699069493),(921,3547447),(922,14942340130748496445506),(924,307041168527758110209454997532),(925,1108016365452378302),(926,103374078581015020780683271),(931,3547457),(932,202317387866129),(934,3252549),(935,3318085),(936,2804229396311583113222),(937,557130448407167381323044233351),(938,3318087),(943,3481929),(944,3514697),(946,1121518367436087446),(947,126035018231867610875183154),(948,14610298737421724516418),(950,103669890568996971143118898),(952,1121531562716209305),(954,202318529020005),(955,262463237744594294381683556356),(960,3318111),(961,123153691705397),(962,262472306053458110236139733022),(963,140752589652175),(964,4280131070491999264804),(965,31133418946815949248544841),(968,3514721),(969,80273342496868),(971,11437512807084491972630),(972,954863736585379972),(974,3416421),(976,3481957),(977,999917329071923353),(979,31133566489232893890838536),(981,4353927056735005851686),(983,1013430876330254481),(987,4464643549974282149956),(989,7932955736241568268441),(993,3481969),(997,124826092412252981700476978),(998,3800421132487614677014),(999,9335160510515190096034),(1000,1787970838340345860),(1001,684627416702812184),(1002,1008886589873487968),(1005,4464643554372663975953),(1006,136904298651700),(1010,131406069620886),(1011,123709488275606),(1013,64381867651527906635710611),(1014,454896551270432806),(1015,85770296008732),(1018,12618104424505784590358),(1022,1261090910469521416),(1026,1603340847750348853),(1033,1139523418284335252),(1038,12986944727638283378719),(1040,139104931913789),(1042,16980582584),(1043,1878056574514593845),(1051,15089828501747556081668),(1057,571996308381628281506061942932),(1060,76472860084835697019748486),(1068,1387164214124322836),(1071,1153060607593504972),(1073,1135024760620236853),(1075,8120770627),(1076,711649014467035166),(1084,5608368697541545656344),(1087,3732411555168788437776356030062684),(1089,206716307021879),(1090,136350046027873),(1091,990910129816969369),(1092,138548934582325),(1093,202317387898949),(1094,419247152002633912475140212974032112369668),(1095,1121514519011123350),(1096,828761849185075337),(1097,1396163716932059167),(1100,563016480653221908),(1101,544991083940454420),(1105,10604380185),(1106,113950482978705622939959376),(1107,206716307144791),(1108,3657621696435610020881085869590550730166673412),(1109,544759511011577728340939915397),(1110,1603338098971279413),(1112,75263823593770421912248452),(1113,828762947018981521),(1114,75263491412749013681905809),(1116,995412629462950021),(1118,120960709206212),(1120,120410818715796),(1122,1040445326866243729),(1123,274854729019061315146927759404),(1124,8264573720276410548248),(1125,68010121075103510949928984),(1127,1108007568822427798),(1135,84122706026505),(1139,7268841412844082880644),(1141,139102516584605),(1142,66498779207020608142491780),(1143,68726255222837),(1145,905309847033135237),(1146,1040455223410835663),(1147,1711436586065633340),(1148,139104932520089),(1150,544975691784421401),(1151,14905446623357811671084),(1152,123710025072775),(1153,140754468700333),(1155,1116972980930379896),(1157,1153060609606779084),(1164,7859141737247776252037),(1172,1139511323186667673),(1179,824258248752439446),(1185,1711436585663037499),(1193,1035892792662614089),(1194,19864395781),(1200,169328347815956),(1202,12618036868861838114889),(1203,779213455781740692),(1204,9076811512392852299977),(1206,118211594543302),(1207,3383639),(1209,1481735960290443286),(1210,113945612394189443387670550),(1211,3416445),(1213,113260906021007),(1215,140753462083795),(1216,66498963570875804693971084),(1217,1612345298226176079),(1218,109961364504585),(1219,138003474981012),(1220,14228373529),(1221,11437512784544503603222),(1222,1396163716932083743),(1223,990909026278645893),(1224,122060220809366),(1225,118211594150041),(1226,6936791010669057171596),(1227,954847243776589854),(1228,6678505075586893078685),(1229,1013428127551529110),(1230,959382182841196677),(1231,1130520617948717189),(1232,3121521),(1233,41542878107970445532528149560772698246),(1234,11363757328498918924313),(1236,1387164214124494868),(1237,139104932954332),(1239,15385147566807593812028),(1240,990909030104211609),(1242,139104932823228),(1243,1747451636101980164),(1245,1139534415548293293),(1246,123157516566553),(1248,262474420603587145679784525828),(1249,207266330877997),(1250,9187478468785342161058),(1251,463918595274367001),(1252,633901773896041289189545140277),(1253,828762947891486870),(1254,828762948696793238),(1255,3800484180133484576788),(1256,15237506057473788264470),(1257,1013427028241260745),(1258,140754468831420),(1260,139103322210492),(1261,84122639171612),(1262,1112492474403037332),(1264,109959552278600),(1265,11363739315200122454036),(1266,53331213066245),(1267,846763051743076492),(1270,262470492037476332793191841836),(1271,140754200223928),(1272,11363757328497979400217),(1274,118211795779732),(1275,7933005284632488460420),(1276,206716307161189),(1279,911213338501534411272093532168),(1280,544965795038658580),(1281,120960709206164),(1283,1153060607593455764),(1284,9445872513899069612189),(1285,86321931657268),(1287,1139514621721690274),(1289,3416373),(1290,7895909108658213396501),(1291,959379434061930643),(1292,1153060607123431581),(1293,206716307161141),(1295,105015642783906),(1297,990909029164671124),(1298,1121520016568869021),(1299,139104932921528),(1300,1153060607592603709),(1301,3449209),(1302,544992186539212853),(1303,3383655),(1304,563006585048588341),(1305,1139532216055480348),(1306,9261305965379312730274),(1307,117656133484597),(1308,544757697290698826679013482630),(1309,139103322218702),(1310,139103322153148),(1311,140752589553823),(1312,14020088505353087230043),(1315,123155772080153),(1316,689133764974657566),(1317,1153060607929000084),(1318,4612235524110300184636),(1319,86871619936280),(1320,8301958167859664371848),(1321,959379434061930644),(1322,101716906410039),(1323,77379443638467942919012514),(1324,544991083940331556),(1325,117658213949526),(1326,905307647808536721),(1328,100066162122806),(1329,15385579921719079895100),(1330,1121498015665127448),(1331,162732620169241),(1332,1121512867863363608),(1333,14228373601),(1335,2531625),(1336,905324690708570245),(1337,76171551124778208997392574),(1338,13208400242012121096262),(1339,905307647808536711),(1340,609136020754357694537387278470),(1341,83566440783896),(1344,85772108308504),(1345,11363716799950899028004),(1348,11990861078954968186946),(1350,1121496924677243028),(1351,968373436358566035),(1352,11437512784544503603238),(1353,1139514621251829917),(1354,74355727132375417971966087),(1355,1153045214430601361),(1356,563016477566214180),(1357,3481897),(1359,3121495),(1360,28412966863738020437475350),(1362,162734499340326),(1363,616568495512473054213994610712),(1365,100063947628598),(1366,113811198828698),(1367,963857191877664901),(1368,138000387637410),(1369,1711436586065756205),(1371,360328107061985288),(1372,1135028614817218715),(1375,900805689260318729),(1376,846777897297813668),(1377,1477234008990990361),(1378,1477234008990990404),(1379,8486484173537817460935),(1381,851279847053607069),(1382,141303955292260),(1385,6715326495144419672197),(1386,1391626030229389320),(1387,86871887806489),(1388,8523224525002509590663),(1390,1121499673590669445),(1391,828761849185280148),(1392,828762948898046100),(1393,67404108413587084887031944),(1394,99516339626118),(1395,1121499673590669476),(1396,1121500773102297238),(1397,545000433882791944),(1398,1108016364915245215),(1399,1396163716931960863),(1400,1153060609338491070),(1402,11437512780696078565398),(1404,1697904891965546503),(1406,1121531562716225717),(1407,8117414164280441471121),(1409,1333121018595950600),(1411,76170444013856571673182348),(1412,959367336615452819),(1413,8302003193961137995806),(1414,1108016365116547231),(1415,11363748355934951743508),(1416,554659404659050865896937603208),(1419,136904768413849),(1420,138548935098465),(1421,123155906691168),(1422,8117553784115361456276),(1423,11437512780696078565407),(1424,7010478906672111837326),(1425,1711436586065633372),(1426,1108007568553975958),(1427,21476401212),(1428,1711436586065240109),(1429,6494042135699504857224),(1431,1108009218089869462),(1433,886439425257448696806143483974),(1435,1040455223679312073),(1437,9335052420825128099997),(1438,7895918115861831000198),(1439,463926290983346229),(1441,455616643811156765432854913116),(1442,855784546461073558),(1444,1044962122311327951),(1445,123709488251030),(1446,1153045213625295005),(1447,995397782700515474),(1448,101166278189191),(1450,4280140080440167669796),(1451,13208422764408774385734),(1452,1153045213960839369),(1453,1153060607928934601),(1454,762648444787428043440544735285),(1455,138549069316121),(1456,1013428127954018461),(1457,609136019573626447386241278105),(1458,9076870067985173766183),(1459,983027758704023976658423955460),(1461,59378527404049),(1462,71937838568131166416920721),(1463,9445872497403911970964),(1464,11363757363134139375652),(1466,36574286151890077655572502),(1467,7932987261437885997188),(1468,1013427027301343385),(1469,86321931657350),(1470,1000291218965245883523138945046),(1471,846777897163235461),(1472,9335092956520309342367),(1475,1013431976244936861),(1476,136347831435317),(1477,120960574726291),(1478,968391031027835033),(1479,1153060609606820053),(1480,1013430327111630998),(1481,123709488152726),(1483,8301940153461154889864),(1484,108203214782563296289038374),(1485,117108257235078),(1486,1013431976714690705),(1487,138551150108828),(1489,77380587359119061139497122),(1490,9076622342514455814294),(1491,495452590638030901),(1493,7932955736241568268423),(1495,8117414159882394960005),(1496,13208413748962578186278),(1497,13208332683068834390071),(1498,11879694501),(1499,71939277553794800009076881),(1500,4989928379747692025207719558480007),(1501,486445391383289909),(1503,1540282755446136851),(1504,1121496923200757908),(1505,1135007172124975158),(1506,1135017067729715261),(1508,100617461948569),(1510,77380329253315318612508831),(1512,1657393389127671825),(1513,136901546704992),(1514,4464607518425262374934),(1515,122407650373614628820762655),(1517,16912425077),(1519,1139545961628704990),(1520,1387177408264028205),(1521,77380587633867777950523602),(1522,1711436585125765173),(1523,4464575984431777882137),(1524,1396163716932059143),(1526,1108007568553951367),(1527,1010196854899879905402200621122),(1529,8117414170329366110356),(1530,15385147566807594008612),(1531,1477234008990973960),(1532,74357129229031411410845828),(1533,24698019948),(1534,1139527816062607517),(1535,1603350193733673028),(1537,1612345298226110519),(1538,3014763),(1540,1396163717401862163),(1541,545000433882808328),(1544,8818579613357780181175),(1545,15906611372),(1546,37480722248663321169739820),(1547,136904298651801),(1548,8117526769116613353629),(1550,8043748802220925706402),(1552,8301958157414907936913),(1553,13208400238163696074807),(1554,9261373532570748764310),(1555,12618036865012607426579),(1557,4464634540024033370134),(1559,136903426236569),(1560,1139533859148005463),(1561,8301958157964865077381),(1562,1139547610023633044),(1563,139103322218524),(1564,14228103221),(1565,126034243279441138918268934),(1566,1153043564290498719),(1567,4612240021110173220910),(1568,1711506404651393084),(1569,35667370426251869587816486),(1570,66498779337645890406359197),(1571,1711436585663029340),(1572,990910129817165981),(1574,14020088509750529458235),(1575,1126030763626258622),(1576,117112082825237),(1578,9150431836806692667540),(1579,13134604257418381795333),(1580,1040453574143418569),(1581,7464194160325460987491691713216556),(1582,1603345246199783460),(1583,1711436585662906427),(1585,10330568524683177787400),(1587,544994935452770340),(1588,1135029716073283614),(1590,11437841578103627202598),(1593,1391668916484759605),(1594,1477224663142154265),(1596,108312969494662),(1598,1139534964633034930),(1600,9187491968584946090036),(1601,139103322210519),(1603,36574359997405470128635912),(1604,123709488251015),(1605,76170591758968490734878868),(1607,126455515504783),(1608,138548935098393),(1610,8302030245798761529416),(1612,968389382095954055),(1614,4612140935871996657717),(1615,959382182773817476),(1616,12618036865013211799574),(1618,981897982156275909),(1620,2941239),(1622,122609976639518),(1623,120960574529683),(1624,968375087236792479),(1627,202318528946256),(1629,633901168695811224612172914893),(1630,75566940523911518000242838),(1631,33551602487808252008824862),(1632,1130504673687797908),(1633,9076798001593969074199),(1634,1153056760510529659),(1636,9740317759665520820228),(1637,1612345298024710199),(1638,6936791021114417692820),(1639,986392782670373014),(1640,9445859002550767567054),(1641,7859209291242790887558),(1642,968391031363379333),(1643,1013427027636887685),(1646,1884387),(1648,162734633574436),(1650,1139528917520589001),(1651,255046176679795867854066466838),(1652,1396198901773951014),(1654,589329584920792348176835461254),(1655,8117490733720443977873),(1656,64382089111547529435299997),(1657,1387159816077869085),(1660,9297848144166682435708),(1662,1396172513025081391),(1665,936845489248256133),(1666,14698602694),(1668,1076486768202145926),(1670,557137400726875964603970633879),(1672,140752589545673),(1673,1153045213558153375),(1675,16711950520),(1676,905324692319182981),(1678,1139547610023387289),(1679,9187437916045448609949),(1680,66498779337645340180627590),(1682,139104060448981),(1686,828761847507329157),(1687,202317388062737),(1689,609136020496080754009288392838),(1691,828749752879423623),(1692,101165338624135),(1698,1396163716931960851),(1699,6789108968389319204997),(1700,6457112614357020278920),(1702,1108003720128938134),(1704,1648378493358686247),(1705,74357424264358697190703278),(1706,3813588059840100953665745196412329075820142596),(1707,31133566489232894494957621),(1710,15385327720139007500380),(1711,126455716831366),(1714,13134604257418516668452),(1715,67405731727066671241920652),(1716,1153058410314768537),(1717,175930249560117),(1718,554009278781251606),(1719,117659958976631),(1720,10604380257),(1722,544969643463712790),(1723,8389435445),(1724,120960574963845),(1725,1139547610023633080),(1726,1139527817807241369),(1727,127008023134415),(1729,11363716796102272589844),(1730,1139528917520195737),(1731,10604445793),(1732,981897982155882520),(1733,206716575621238),(1734,990909029500035205),(1737,1013431975909367965),(1740,1013429776953188487),(1742,990910129817165977),(1745,689133216293068933),(1747,36574286111353831040671766),(1749,118211795476633),(1752,9150404814658434416788),(1754,59243416400319521383055493),(1755,139104194666711),(1756,1126026915335233695),(1757,6789217068525815013509),(1760,999917328065290393),(1761,1022440824767094985),(1762,8265145769249180598430),(1763,968373436022988947),(1764,1153052361591603359),(1765,9335178530960543547549),(1766,15385147558008279416877),(1767,101717040627765),(1769,139104932921559),(1770,1607818055877165076),(1772,117112082899092),(1773,1108003719927685270),(1774,609136625549358436973267959942),(1775,136353804632183),(1777,8264857501485405077600),(1779,12618117933105643446342),(1783,20871364668),(1784,206716306645045),(1788,16712007905),(1789,1013430876330598559),(1791,74357461301979076927676551),(1793,84122707066889),(1794,12987070831177568575568),(1795,1477231810236194886),(1797,1013428127752831126),(1799,1013428126947401881),(1800,13909408040910829879332),(1801,12618577314011262107670),(1803,1878060425019826196),(1804,9335065929424987136153),(1805,999917325045104775),(1806,1130524467044843668),(1808,950360688592978068),(1810,11363716799951167463444),(1811,1013429776952729733),(1812,76167972019532010070442038),(1813,1022438075987951764),(1815,21761550277852453192908804),(1816,139104932970718),(1817,202317522280521),(1818,1008926177124515936),(1823,262472305979671133941301526556),(1824,119687567288493311217205314),(1825,1022576255735541137062188507191),(1826,990909029500002437),(1827,8117526774614708363397),(1828,11437373172956055117849),(1830,936857034120347781),(1831,162734499340296),(1832,76169115753697226446110844),(1836,6678424000340991131676),(1837,1396172513494884405),(1838,1819512527802261548),(1839,37782953658532082238308398),(1840,70126184003803232857030790),(1841,609136019573626447386241253510),(1842,162734633574408),(1844,12101528030949210136644),(1854,9445746397715535364253),(1855,1139534415213011140),(1856,120960709206149),(1857,1139534415213011077),(1858,262470492037476332793527459884),(1860,175930249560109),(1861,1842030525804879918),(1863,262474420603564631530274086916),(1864,1139531664151781529),(1867,162732620152857),(1868,1711436585126035509),(1869,15237474527328594370598),(1870,1819512527668027438),(1871,33551602663459632861003820),(1872,1035941177416278183),(1873,75566350228091812975992982),(1877,117107921231941),(1878,119989097659022580941733892),(1879,1387164214594281522),(1882,1013431976714641553),(1884,13909408048608418054221),(1886,716156463324733575),(1887,85771570872345),(1889,9224407986827143930009),(1893,76473782453557432727797905),(1894,140752388079727),(1895,1603350193599184932),(1896,83572547641368),(1897,626464157218677831915835392145),(1899,981897982155915292),(1900,6678405983748827086872),(1903,1387164214124494893),(1904,906265804861850052021618925621),(1905,7674633752018869649544),(1906,202317052379183),(1907,8264965591174996852832),(1910,9150409306713055330424),(1915,9150598490336890331256),(1918,1117015316825890936),(1920,9224480053219892256927),(1922,55617266207344130883035289),(1926,1013431426018943123),(1927,24696946767),(1928,1126035160665809055),(1929,139103724904655),(1930,1117016417612955768),(1931,1044962114592628775),(1932,75566940559948561356415126),(1934,1139547053220429896),(1935,126456051982423),(1937,3468379744108645072903),(1938,10470228065),(1939,7637857357461762179208),(1941,1139534412461129885),(1943,180324806459409),(1946,126039962567322489535766548),(1948,1477236209624883205),(1950,162731277746181),(1955,65894058146376852752597022),(1956,77380587548272994267971741),(1957,495455339417083924),(1959,9445872511700381974702),(1962,936843290224984200),(1963,136354475212825),(1965,262463237855265752722788368388),(1969,17614035677212176345102210519787421700),(1970,860291444757594268),(1975,162732620169223),(1976,74959046177398833338679416),(1977,1139547610023649464),(1981,10330568534580795744276),(1982,8744288180023170228262),(1983,1130507972356915350),(1986,11363716796102272516101),(1987,1139547611433074913),(1990,1033125766064871882756),(1991,1387164214594297909),(1992,1387212595857367090),(1993,16020148803903340054364164),(1995,15237474527328594370615),(1997,819740898182479925),(1998,139104932905160),(2008,6641530511650326749316),(2009,74960780054225078624641049),(2010,66498779297092601092710548),(2013,76472417308913291784069273),(2015,8117526774615043907717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c78684ff02f1 0x5e600b8178859b 0x6940028239123d 0x312002c0c500da) (w 0x132002c0051bf2 0x13629183ab12e6 0x9a2036c3150e71 0x14640bc40c58026)) (q (w 0x56417441a58a0a 0x1c2450986db1352 0x1d41538b030e16 0x8e656a89a882b3) (w 0xb74320830d0cd1 0xaf401a81570006 0x5e2134c6b9000a 0x2952178c5010a26))) (q (q (w 0xc00282bd02ae 0x168c320866b006a 0xc5623e8178861b 0xc76071806b0471) (w 0xd2194c88b1009 0x141c652432b83d6 0x2c944e28d0d09f6 0x7f418686410e0e)) (q (w 0xd3629a849511ea 0x163c6ed8547029d 0xb743208009000e 0x125401a81570006) (w 0xe466bb800486fb 0x213211cc0750471 0xb342b0434d869a 0xd3435e8535090a)))) (q (q (q (w 0xdf40a18202869b 0xd3444e88511242 0x50e1958191006a 0x50c13488630009) (w 0x244a0a1c1431262 0x5d20c8c391061a 0x2d9c24880c70372 0x1be436c8213022a)) (q (w 0x438c871d0232 0x894724896f05ba 0x47431e86db05d2 0xeac71f40c7854e) (w 0xe74210848f17ee 0x1b0c2b6874b1c86 0x1a242e280dd0d9e 0x19c45f282970426))) (q (q (w 0x2fa4063833916e2 0x25dc36d875f17c2 0x1bc437786f31426 0x18f415382dd0002) (w 0x39220bac0750c5a 0x26da0dcc6db06c6 0x13b45fb830d8e2a 0x15b43b6404d809a)) (q (w 0x123c26886cf096e 0x1dec21084f7075e 0x922195c6890e96 0x13419586c30452) (w 0x1d645f286890b8a 0x19c40dc87e90e12 0xa9c16e80010672 0x47403a862d0c7a))))) (q (q (q (q (w 0x5d47bd80e301ba 0x1ddc3848248809b 0x1d416e8001018e 0x2f845378e96818f) (w 0x2b544d241b9841e 0x374063432b81c2 0x5d40268f7b01c6 0x1d419581b90c5a)) (q (w 0x15f44a582a7023a 0x140a180350006 0x31e2978178809b 0x5d654b85610f0e) (w 0x1fc436884f7188d 0x31743ce87a10f7e 0x1ddc3be8403080e 0xce411480dd0d92))) (q (q (w 0x6e418e82390656 0x1d410a88ef02b2 0xa9c16e8001009a 0xd40a1811d0c7a) (w 0x644002862d0006 0xc0fa85fa8007 0x1c62001c03504d2 0x45f082970232)) (q (w 0xb32002c2a705ba 0xd635e835f1a22 0x13629a84e30905 0x3afa08cc50b195d) (w 0x56675a814383d6 0x6460bc8d990da5 0xfca0dcc0031249 0xe8c730423986c6)))) (q (q (q (w 0xe2416681ae84d3 0x393405d80a10146 0xe60468039005e 0x129a051c6490899) (w 0xc7633a85011346 0x1132195c40f10bd 0xd36001863f0a5e 0xdf62df85c50091)) (q (w 0x155a195c5010655 0x294a1c4c46b0a46 0x6d44c5439181f6 0x152c65e41b5903a) (w 0x70e2a581c2874b 0x14aa1b7c3bb06dd 0x2d8401f43af89a2 0xf46083803e8777))) (q (q (w 0xfa1ecc6bd1ad1 0x18b436a43eb90fe 0x103e574803e87e7 0x105620a853f0b19) (w 0xfa15ac2b5007d 0x41c122443795ba 0x257c0188926820f 0xd7423683e8848b)) (q (w 0xd4e1a9803e87d3 0xfa10ec21d007d 0xb4c01f430b8616 0xb5e16b803e85a7) (w 0xfa226c4bf007d 0xc1c01f42d585aa 0x406080803e860f 0xfa16cc2d9007d)))))) (q (q (q (q (q (w 0x265401f42db85b6 0x42e15e810a88ab 0xfa081c103007d 0x3d401f40ed81da) (w 0x3f607e803e81eb 0xfa168c2d1007d 0xc1401f41098212 0xac6158803e860b)) (q (w 0xfa159c2b3007d 0xaf41894457933e 0xb3e167803e8627 0xfa1abc357007d) (w 0x26ec01f446b9362 0x11f6560803e88f3 0xfa242cae7007d 0x2a3401f448b9596))) (q (q (w 0x12863b8803e8937 0xfa251cb7f007d 0x2e3401f44a99792 0x135e56f803e897f) (w 0xfa13ac275007d 0x2e8c01f44db941e 0x137e26f803e89ff 0xfa280ca8f007d)) (q (w 0x224401f450591da 0x143e62a803e8a1b 0xfa28ccc45007d 0x267401f44898912) (w 0x1476678803e8a37 0xfa295ca09007d 0x2fcc01f45478cbe 0x15a6666803e8aa7)))) (q (q (q (w 0xfa2b6cd19007d 0x371c01f458d9892 0x168e70c803e8b1f 0xfa2eecdbb007d) (w 0x367401f462f99aa 0x197e68f803e8c83 0xfa331cd21007d 0x286401f46759a5a)) (q (w 0x1a36669803e8d03 0xfa347ce47007d 0xaf436346a3974a 0x1b0e494803e8d57) (w 0xfa362c937007d 0x3b6401f46c79686 0x1b564cc803e8da7 0xfa36bce91007d))) (q (q (w 0x277401f46d99cb2 0x1bbe782803e8dc3 0x3d92378cbfd007d 0xaf418746f3857a) (w 0x1bd6475803e861f 0x43237ccc19007d 0xaf47d8410d857a 0x19fe33f803e8e23)) (q (w 0x2c1a38dcb8b007d 0xaf426a472b857a 0x1cc6570803e89ab 0x8ba39bcae5007d) (w 0x15cc01f422f857a 0x23e047803e8ae7 0xfa39cccc1007d 0xc6c01f47439c42))))) (q (q (q (q (w 0x1d1657e803e8637 0xfa2c4c589007d 0x133c01f45858b0a 0xaf615e8db0899f) (w 0xfa2c8c591007d 0x246401f475d9f7e 0x15ee2bd803e8ebf 0xfa3b5cd69007d)) (q (w 0x3e401f40f181e2 0x58e0b1803e81f3 0xfa008c011007d 0xf6401f46e98dd2) (w 0xfe083803e87b3 0x1612083c1b91255 0x5c60b6817100fa 0x6e61248b6507cd))) (q (q (w 0xb0a2c2c0f71b69 0x14540bc476d841e 0x1984498476f8a06 0x1de60718f848ee3) (w 0x1aca3bdcba71261 0xc0632386b70602 0x1dfe009800d1e8d 0x20c23c7c03110d9)) (q (w 0x34446c445938b26 0x20ac35e834d0aea 0xbcc4cd47959072 0x132241c4450906) (w 0x7ac3ca404d8d76 0x7cc40a479b90b6 0x15d478a850b1d6a 0x5e23cdc7950f36)))) (q (q (q (w 0x1e6c35e834d1a22 0x11dc18a479b8aea 0x159429c81e2862b 0xc543cd879506be) (w 0x35720f1c6bd069a 0xd7e2a982db09d6 0x16fc1af833303b1 0x111c2cf89ec86bf)) (q (w 0x16fc3ba85ed050e 0x122c57f86d4888f 0x78c3cd892a88ef 0xa2414980b883c7) (w 0x13740c4459f8916 0xc5459b80a28313 0x253a051c5350aca 0x78c2d444dd8c56))) (q (q (w 0x165e35685970d82 0x17443ba835f0f7d 0x1e244ab8db90b2e 0x186c30f82b111c2) (w 0x216c33e82d50dc2 0xcfc287820d0686 0x253c2df862b0666 0x88c776870486bf)) (q (w 0x176c1358243043a 0x2d543e489570e26 0x18ac45785d10eea 0x834158894f0b7e) (w 0x13ac5fa870a84d7 0x78c48d81af1d2e 0xcc13586b30d82 0x185c30c850f041a))))))) (q (q (q (q (q (q (w 0x216c19f83330cfa 0x253c2df88390686 0x834287426b86f2 0x1f2448d87131d2e) (w 0x1744360877503c6 0xde413586b50d62 0xcfc199867d0c96 0xd7a135c94f1072)) (q (w 0x1b32135c26b0622 0x3a4245435f866e 0x3dbc367416382c6 0x36c0af45978eee) (w 0x1b3624a89d28c3f 0x125464c8d7904bd 0x54366857e8dc3 0x3a0412f457f8dc2))) (q (q (w 0x544d180168dc3 0x1c44085899b098a 0x1b3424a860f1af2 0x2cbc20e84c88e17) (w 0x53e4b4832d029e 0xf0c4cd8b910025 0x1254324814e883b 0x233a0a7c6cd0afe)) (q (w 0x266c00b852d0e16 0x1b34007871b0192 0x53c0c286e08a5b 0xcb412f414f8a5a) (w 0xe3409e841c830b 0x391407781b3094a 0x3be366849502ae 0x363407986490309)))) (q (q (q (w 0x1b3424a80ef029e 0x1f62077c495094e 0x3841a3865707e6 0x13ec04d817881e7) (w 0x3d8a077c0ef0a0e 0x2cfc020806f06ce 0x8ac3d38d5719ce 0x18246654041854e)) (q (w 0x1ccc0a7ca2f05ca 0x21b20c2c7e30fae 0x9ce1b0836904e6 0xcb67898a3b13b1) (w 0x133a1c6ca3b0f9d 0x185416b43f3827e 0x133e29a84e2883b 0x616115863b0309))) (q (q (w 0x28bc1b08ecd0b0d 0x6ba0c2c7d7030a 0x494174438f871e 0x3ac20641258452) (w 0x1afc43140eb81ee 0x213c0b2893a81ef 0x3e3c199833d067e 0x5965dd8c730b7a)) (q (w 0x218a206c33d109d 0x3dc0b288d71a3a 0x24e449880031266 0x3dc1858d1681ef) (w 0x218c49840f79272 0x138e47c893882cb 0x235c001877b1265 0x24c2296c93909c6))))) (q (q (q (q (w 0x174457883611392 0x235c00189330a5a 0x1ae4339863f09c6 0x2922271c1651272) (w 0x243c0b8856d03d2 0x24bc49c84e30616 0x169c335417181ee 0x138c185863f0a5b)) (q (w 0x24e4001817107ae 0xa14143845c82e3 0x1faa143c5eb0c6e 0x55444644e3856a) (w 0xb1c10782130c12 0x125c06241558586 0x16c02e40c58932 0x125e308873a80bb))) (q (q (w 0x1aba24cc6250d09 0x178c5ab457f943e 0x12ca308c68b0d12 0xecc4b78a2f14ea) (w 0x143a1d9c5230ba6 0xf42259c48b043a 0x186c6ec89cd0626 0x168c04746158c32)) (q (w 0xb62047c6290c4a 0x1a161a985a3843a 0x360a366c51519dd 0x18fc1a846e18c52) (w 0x1c2e322874486a3 0x49a38dc3351c49 0x2acc2e383730cda 0x40c0d7412784ca)))) (q (q (q (w 0x32ec563473b811a 0x1d1630c84c30aba 0x11e54880471315 0x19923bdc00915a5) (w 0x165c38e46658b4e 0x10e22cbc2dd0002 0x14240b389390006 0x247c4e381068873)) (q (w 0x10e61eb84391056 0x1042d3830b144d 0x249c083892b0afa 0x10e407b81670ade) (w 0x1061eb82dd0002 0x1d1c1c083330659 0x18dc32d87e304e6 0x28bc5d985c90c4e))) (q (q (w 0x189c31b865b0fae 0x165a020c04109a6 0x247a07bc36706c6 0x1aec21f40418082) (w 0x24aa020c3d70082 0x1a5a0b3c3d702ce 0x9ce3398f4f0d56 0xcb634a8c130d2d)) (q (w 0x59e09c81671271 0x59c4958fbb1235 0xc44154167915e 0xfc285882e8873) (w 0x122c28780331b0e 0x35dc329881f07a2 0x77440c83771056 0x10fe1bc881b1062)))))) (q (q (q (q (q (w 0x84c0aa89c10761 0x17fc30482a90556 0x26420aac2c70586 0x345c29a82f312fe) (w 0xc68b8c110d7a 0xa9c07086e08553 0x15be2da892c8763 0x7fa2cbc5d11c65)) (q (w 0x7bc40445b58782 0x5c40fa882c8bff 0x2e3c48f46958ca6 0x19cc34a892f0d7e) (w 0x11dc3608c3c8d2b 0x16fc7088d8a8d2f 0x3b415a82d68d57 0x1e7e6548cca8f2b))) (q (q (w 0xcc2169c62105a5 0x342435b42b38566 0xb5630d82d48663 0x34e40b9802d04bd) (w 0x1e961158bd48f43 0x2ada3d3c5f11255 0x2f8c34947ad8456 0x1f161ee8c0a8d27)) (q (w 0x307211ec2150479 0xf0c24a8ce5063a 0x9fe011827e863b 0x11e31b8d75008e) (w 0x18ec6ef80031265 0x12a443a43c385ba 0x1fc05947cf9066 0x4c41498869011a)))) (q (q (q (w 0x137c5b182fb0276 0xac41a9848b0e2e 0x137e18284a90c96 0xac426f867f10d9) (w 0x1b6425487fb060a 0x352226fc1b305ba 0x1f4c36a808d005a 0x1b4c0a0849b09ae)) (q (w 0xc1c2a3840f05f6 0x126e1bc864b0562 0x75c128809f047d 0x27e1bc8549040a) (w 0xfc14a86c10d5d 0xc42a3c5150c2a 0x25404f882d1056 0xc0c66781c31b12))) (q (q (w 0xde40d9864b0562 0x177c03846159072 0x359a38bc27116da 0x2d23f4c54b1172) (w 0x67c25d82d9005a 0x6ec03886970d82 0xc413887e902c6 0x1b4c3e9808d1056)) (q (w 0x52c0a38141105a 0xde424d88390c2a 0x137c6c387f71e4a 0x153c0f881e903ee) (w 0x1a3a0ddc1b30562 0x20ac1ed850b091a 0x20401786251052 0x58c24d815b1072))))) (q (q (q (q (w 0x105c2c4853d0366 0x63c0a5882d021e 0x5040a387d30206 0xf941ca868e8937) (w 0x26141ed83ad091a 0x1f843b08cd71052 0x289441c86250cae 0x43c20b85890a16)) (q (w 0x18e40a081470fa6 0x126c415814b105a 0x162c418449b9066 0x20e431286570fb2) (w 0xd0c41581090fba 0x1f4c31c849b1032 0x52c0a38141105a 0x20bc20b85891066))) (q (q (w 0x16ac181449b8376 0xac429e83790936 0x126e0dd882f0c96 0x143c52888cb0b3d) (w 0x90c124820d00c2 0x88c0d981c50cf2 0xfb624083ec8977 0x12ec29785391b12)) (q (w 0x189432b87e30e26 0x94414a82930c66 0x2a9c6af823f1072 0x192c15882dd0606) (w 0xc1c17f44bb9066 0xddc21f823f1072 0x192c15886d30976 0x9b45dc44bb9032)))) (q (q (q (w 0x24c41c8485060e 0xac450f843f06a6 0x139c35b426d8c96 0x17840098901035a) (w 0x2d423d8481059a 0x6b602b80510126 0x294405c847b0025 0x98c1598181053e)) (q (w 0x8d424581ad1562 0x9b4181805100ae 0x6cc32582b10976 0x11ec1e541819032) (w 0x71205cca510172 0x2404128828f09ce 0x120401f81a91302 0xf44285800f0162))) (q (q (w 0x71433c8012801f 0x240414f828f08c6 0x3c05a8093012a 0x20ac007c3d10172) (w 0x6cc02a805b009e 0x7943fb81811032 0x126c40d81dd10f2 0xe3a009c1bb105e)) (q (w 0x9541a9809313ce 0x19e429781c48163 0xa3c23d84811b12 0x2cc14f80b3016a) (w 0x46441540b98366 0x20aa0d6c82f0fa6 0x20bc0d68aaf0776 0x21e441781810026)))))))) (q (q (q (q (q (q (q (w 0x1fdc0ee88190376 0x4e24d881b03ca 0x1a8c3628b51047d 0x21a20c0c3050c96) (w 0x60409d81310cea 0x12a40f781dd0ff6 0x302a0d6c013060a 0x1f740b9887b00c2)) (q (w 0x287c31582fb0446 0x21a431c844d10e6 0x4ec098858910de 0x6043618a0b027e) (w 0xac443887cf107a 0xc1425481b30c96 0x239c5bc87988303 0x8d6098813b0032))) (q (q (w 0x8d433a875f1011 0x94618289db02e6 0x6b40c081e50366 0x354a136c0130376) (w 0x287c5b182fb1656 0x282c04680b100fe 0x9b4428880d0faa 0x192c158813b0262)) (q (w 0x79418284a90366 0x6ec00981ad0302 0x1444ed81688303 0x60435186c5047e) (w 0x192c0098305035a 0x6060508c8e8027 0x16ec29e837903ae 0xac416e8143107a)))) (q (q (q (w 0x6b600981eb03c2 0x9244358061172d 0x195c3f1871314ce 0x6ee5ef887d0c4a) (w 0x14bc29c83ed0efd 0x103c43d86330376 0x357c1bb8293052a 0x21d43258223047e)) (q (w 0x21b20ddc2b10b6e 0x1cdc0d7426d807e 0xe3e285886c8567 0x287c1a980930566) (w 0x218445181bb168a 0x78415881ad0b6e 0xe3c13641bb8026 0x9b650f83770126))) (q (q (w 0xace15885b710c2 0x15c007c00f10d9 0xacc181805d00a2 0x16dc45188610376) (w 0x4c0f0864b0562 0x151c4904057835a 0x251471a85d7012a 0x333c20781c3013e)) (q (w 0x203443883790e0a 0xac402b8851113a 0x7d40f981570c96 0x15e00981eb03c2) (w 0x8fc050850d0165 0x51c15882f51abe 0x27e773808d0206 0x40c38b828f0121))))) (q (q (q (q (w 0x192c15882fb060e 0x122c2d1409186f2 0x1fa404880b38daa 0xc1c4a285d71242) (w 0x192c158809f05f6 0x2340818379113a 0x2034438814b1dce 0x1564006409190a2)) (q (w 0x27c2ef80b2813f 0x40c005853d1b92 0xa740ad808a813f 0xb436a85690152) (w 0x40c00582d9043a 0x22c0cf87ae8167 0x122c054829d155a 0x22e005869d0166))) (q (q (w 0x22c78884b30da9 0xfbc04f81030016 0xf2005c1570a7a 0x364c240842d0112) (w 0x2022044c0990206 0x2e1c1d0803d0102 0x6bc1678089062a 0x2c00681db0132)) (q (w 0x40c158830705ea 0x51c0a0825f07de 0x15c048853d0c96 0x7cc0fa81e103d6) (w 0x2e1bc801302ae 0x67c0ad868f1011 0xb540ea850d18f2 0x1ad414986190e72)))) (q (q (q (w 0x2c17d80ad1aa6 0x51c0a0825f0206 0x192c158853d06f2 0x7840f580570122) (w 0x2e00981f303ea 0x9ec3bf85391739 0x2cf406880d31842 0x3a006caaf10d2)) (q (w 0x3402a805b009e 0x228c585838f10c2 0x7ac02b80910016 0x55c0f981f503c2) (w 0xa7c681400b8026 0x2f34586855b0536 0x14f4420864b04c6 0x3b5c0c58386801b))) (q (q (w 0x954426850709f6 0x96c5a780e8801f 0xf4007800c807b 0x3600c83790a7a) (w 0x1d41ed88a902bd 0x1bdc3b081591096 0x362c31287e30fc2 0x213408487dd10b6)) (q (w 0x6431c801b001a 0x51c0a0885d109e 0x20f429e84170296 0x2c423814310aa) (w 0x7ac02b810f0122 0x4c0f981f503c2 0x3c3ae884a8017 0xa14131861914ce)))))) (q (q (q (q (q (w 0x3a7c58686b50502 0x250c3ba8f0f0ba2 0x1c4c4bb87c3024e 0x16fc3f187d90fbe) (w 0x213431286351b16 0x216c429885d109e 0x192c0f5814310ae 0x99c12f81fd0afa)) (q (w 0xc20b853d0562 0x1dd2006c00b06f2 0x8441c08943197e 0x7643a389770f86) (w 0xd0c3f187d90fbe 0x189431a8d8b0b7e 0x20d42c4882d1032 0xb7400688391062))) (q (q (w 0x2c00184170362 0xccc2688784801b 0x17b478781bf08da 0x25bc3e188290df2) (w 0x142c66b879d12ee 0x20ac3ec87d70fbe 0x189431a8d8b0b7e 0x20c441a8589105a)) (q (w 0x6c2a782cb1072 0xa042598262801f 0x3c3c2e88e9f161a 0x49c2df87751286) (w 0x8dc6ee40138c96 0x335c01f8e2b0b52 0x23471380390a16 0x4c407892301f2)))) (q (q (q (w 0x1f7c4bb87c3180a 0x192c31a8d8b0fb2 0x1cdc00181fd0afa 0xac41bc82670a7a) (w 0x15e6dc8476807b 0x23dc345866d09d6 0x174424b40898b7e 0x1c4c3e1877513fe)) (q (w 0x1d404487f30fe2 0x78c2df891b0b52 0xf440a826b129e 0x1cdc00181fd0c96) (w 0xac41bc82670a7a 0xfc70e8db8807b 0x2f6c26e403f8a16 0xf620b8003007a))) (q (q (w 0x389c01c8e1d00ad 0x24b440b850b04e2 0x1cdc01e81fd0a7a 0x105c1bc82b104ce) (w 0xe401f891e807b 0x202c07c808d1c4e 0x1cdc00781f3007a 0x5040fe825f001a)) (q (w 0xde413384170296 0xac40d881370a7a 0x3e087800b0006 0x16844808dc30b51) (w 0x28d42e881c50546 0xf443e180b10eea 0x196443e886d0fbe 0x21bc3c78bdb0c6a))))) (q (q (q (q (w 0x784451887b10e6 0x3c00580030c96 0xe602d805903fa 0x2e404a89010389) (w 0x15402c80b1146a 0x1744768804f00b6 0xf443ef87c30eea 0x206c31a882b1b16)) (q (w 0x20e4418882d10f2 0x2c00181510072 0x7f40c7800f0a9e 0x1a943d086ee8073) (w 0x7f401c83051416 0xb6a01cc00b0562 0xddc50f848b12ce 0xcc16d403d85e6))) (q (q (w 0xac4352848b13ce 0x5a01fc0150192 0x16642d483bd04ae 0x1adc24b8679146a) (w 0x206a027c0150006 0x308445180559da2 0x13c2978539002e 0x15a41a9848b0bb6)) (q (w 0x34401e803f05ea 0xe400a80c90262 0x3c005864b0562 0x7ac0ee881a8073) (w 0xf456b8818807b 0x7740f28250807f 0x13e0078039007e 0x21a40f786750ff5)))) (q (q (q (w 0x13a02bc03f0db2 0x2b64098805703fa 0xb7401c803f060a 0xe6007800b0562) (w 0x154c251855b1ea9 0xac43528a570916 0x19ec35b404f811a 0x69c0ed818d0bb2)) (q (w 0x5e202bc08d0e76 0x1adc33c8a35078e 0xbd402b848b0bb6 0x10fc058804f809e) (w 0x21e436987f71866 0x7940d988390fa6 0x2c001864b03c2 0x5340a285350a9e))) (q (q (w 0xe409f803f007a 0x287c027403d801e 0x228c0818c330162 0xf440d886110d2) (w 0x14d40a2814d007e 0x192c0078039027e 0x361c1f1400f8016 0xf609f814b0073)) (q (w 0x25dc3e187e90025 0x196c3ec87df1242 0x18d43138103128e 0x24bc773808d0bae) (w 0x22744a08945127a 0xc0f981f5101a 0x3c01c803d0afa 0x4c2c4404f8016))))))) (q (q (q (q (q (q (w 0x25dc3e180310fd2 0x1f643ef882b011a 0x189c0fb865d0fee 0x20b43e986d31192) (w 0x6cc41c8831106a 0xde41338141009e 0xac416e80390362 0xf4005857d0006)) (q (w 0x632009c18f001e 0x37140d38a7306e2 0xb542a9820b0066 0x1a94245851d0dde) (w 0x7f409886c31416 0xac400984a9060a 0x3c01e800b0006 0x7c40f4883c8027))) (q (q (w 0xcc13e88c88067 0x3c16e81570952 0x291c417404f8026 0x4c02780579e4a) (w 0x1f9c415400f801e 0x20ac28384aa8027 0x60c06b80cb002e 0x164c1ca8013001a)) (q (w 0x16243fb83430592 0x74c0f581ef1072 0x105c29e800f06f2 0x2c001803f00ae) (w 0x15d455f8c0a8027 0x60c06580170c6a 0x88c006884f109a 0x2f6c0e982b10e0a)))) (q (q (q (w 0x14f420b800310b6 0x20640a182c90016 0xfc1bc80570026 0x1f9c426400d801e) (w 0x3c02b8013001a 0x5dc2d1825e801b 0x74c36f848b0e6e 0xdd4382853d040e)) (q (w 0x4e158837904ce 0x98c39d817d10d1 0xe3c0d581af0126 0x8ec11b87370916) (w 0x9b45a2401790c2 0x218445182b1002e 0x2c0f0800f0026 0xadc08c87d2802f))) (q (q (w 0x8dc245882b0a16 0x10fc3fb83030476 0x20e440d887903ca 0x153c00980170366) (w 0x3c001864b0562 0x4e006818f0016 0x11dc6c485151055 0x1b4c0fb87f70386)) (q (w 0xe4667818f105e 0x40c3668920802f 0x24c71a84550faa 0x7cc0fa880d0386) (w 0x81c36a848b002e 0x99c1ba8705199e 0x34009803906f2 0x36005800f0562))))) (q (q (q (q (w 0x4e1828a0b02d9 0x3b400c81dd10d1 0x2b64009873101fa 0x3c00684a9060a) (w 0x2c6a005c2b10016 0x7d4406400d9ae2 0x7dc417400f8fee 0x35ec426401383e6)) (q (w 0x6613c847c802f 0x2fe418e8e831221 0xfe24a8bed0986 0x2352027c86711c9) (w 0x5e202cc8d70062 0x94a044c53f0a8a 0xf0a045c6490272 0x14d424940918c7a))) (q (q (w 0x26635e834c8127 0x3a04fc5c9020d 0x16cc26a400f8026 0x2a631b898a8027) (w 0x1052038c10500e1 0x1fc2c240ad8c92 0x2ce31b8af48163 0x1eda05cc00319a1)) (q (w 0xc1418d40c98c66 0x34618488b48197 0x3a7a069c1fd0649 0x192c2bf40d78b5e) (w 0x49e0018a7281f3 0x25d20a0c0cf09c1 0xe141cd41438c76 0x53631b845c828f)))) (q (q (q (w 0x3c20a8c5af118d 0x18e41d94015802a 0x566001830081e3 0x22aa0adc1050fd1) (w 0x18d464340098012 0x60e2fc8b3282fb 0x4520c6c64705d9 0x3bc42141158426)) (q (w 0x69e2e08328833f 0x2df20d5c60f0e89 0x18ac1f541ad854e 0x6ce26c83fa8363) (w 0x186c26b832105a9 0x30c09785fc8377 0xac4182867e825f 0x30ec305873c837f))) (q (q (w 0x16546e041c5858a 0x1a120eac64f0d6e 0x5620edc61b0206 0x25a0f1c37b0bb6) (w 0x40c1b981bd06a6 0x81e19f8296812f 0xb62003c00704d1 0x1840b0420b854a)) (q (w 0x8de21c883a843b 0x12bc0868031013d 0x4840378f3c821b 0x8ee018890c8243) (w 0x94627d85071b11 0x20c40d9c5bf0365 0x95e19d838084a7 0x5fa131c8b91b19)))))) (q (q (q (q (q (w 0x26c1318d050a06 0x9a60d987d882ff 0xc7a135c6270cae 0xda40544135826a) (w 0x9e6115814284db 0xea408788d91b16 0x15144b68ddb0542 0x24fc05686331c6a)) (q (w 0x19244908495105e 0x18dc135427b925e 0x1a9c334427d91b2 0xc242648ea105f2) (w 0x18fc001813f0542 0xa3e00186648503 0xda458f86ed1ad5 0xa6e18488d88527))) (q (q (w 0xa9446c86a91755 0x24f466e89cf0c9a 0x36c1e884a5072a 0xf4c71a8dd90a2a) (w 0x1d9444783a91d42 0x2b449f863f1a9a 0x1a7a14ec4950006 0x2ddc49e88d90ad6)) (q (w 0x145406d84a5072a 0x151471a80711bb2 0x1254001893f113a 0x41608288b080e3) (w 0xc49f856b1939 0x22744e284eb127a 0x1c408289f5072a 0xa7400180ad113a)))) (q (q (q (w 0x2ae4074880c80e3 0x76c26082d90daa 0x25c01b8c4f0c36 0x24fc44e8c9f0ef6) (w 0xe5433e829d1222 0x11642a283d113ea 0x1ba428a8e3512da 0xc056849500e2)) (q (w 0xde4a282dd127a 0x4160a28c790cbd 0xf24082803711b1 0x14544fa8e3512da) (w 0x2b403886e907a2 0x251414e84950006 0x3d2c2e880f8806f 0x16f46e7893d01b6))) (q (q (w 0x240c4d58681140e 0x2f4c33986b90a2e 0x13e2038c89d0bf6 0x169a056c7a908ca) (w 0x8040d640f98006 0x19bc2e287690e6a 0xcfc31686890d16 0x6b61b18114820b)) (q (w 0x8ac1b48def15dd 0x33f40d68ce083b7 0x1b6c54d82e51a8a 0xa9c31d87210e4e) (w 0x2e7c73141ad8456 0xac40df8a9504ea 0x9d6080864b060a 0x21446d581dd10e1))))) (q (q (q (q (w 0x18246368c4e853b 0x28bc2c38ccb0ba2 0xa7e115863b0db6 0x23dc06d8b0f0201) (w 0x3532151c9770b16 0x1e7c72d42b39a66 0x47e08f8f5a8593 0xaca167ca0b10a1)) (q (w 0xa4411f42b3892a 0x4c415c82ff05fa 0xc03e80830faa 0x1e12148c3090c8a) (w 0x15b46f142b98846 0xd0c16782da85db 0xbb443881db0666 0x35dc2df8789041a))) (q (q (w 0x24f441289470c56 0xe5a167c003127e 0xec0ec82fb015a 0xb5c1998a1f041a) (w 0xac407e84370bba 0x251c3158d770b7e 0x24fc2b5889d104a 0x4c43ea86450006)) (q (w 0x18e416788d90276 0xee49e8003127e 0x35dc056c1011241 0xec0b78825128e) (w 0x8343ca403b927a 0x18ac6bb85bf0f12 0x24fc4128947127a 0x20c46c825f0006)))) (q (q (q (w 0xee01d807d0522 0x19cc35c81ad16b9 0x236449e8d77128e 0x250401d83090616) (w 0x2c5a01dc003127e 0xdac46c80030b4e 0xc49f803b1222 0x20c185852c8107)) (q (w 0xee31f803b0006 0x24f2041c1830d11 0x82c172403b8076 0xec4a28635044a) (w 0x89452c893c82df 0x1f8c399816f041a 0x189431a83670cb2 0xec4a285d7128e))) (q (q (w 0x6fc490416f895e 0x60c0b788d88307 0xd9c208865882df 0x5bc199800b11b2) (w 0x251c3128635015a 0x12bc01d89450bae 0xa0c552893c815b 0x1f8c3a387130702)) (q (w 0x18d40568a1b067e 0x251425785d7128e 0xa1455240ad8076 0x944f1416f8eea) (w 0xce47124025804e 0x82e06b8eb8837f 0xa161fc80d70bc9 0xa462e28e070931))))))))) (q (q (q (q (q (q (q (q (w 0x7e2167ce031815 0xbb61a183370dfe 0x19bc1c08211088d 0x250447888f703b2) (w 0x16fc4bb89430f3a 0x117c63342f38c4a 0x3c3c06b82310192 0xdfc38e8c090bce)) (q (w 0x25bc3f187330682 0x1f7c3e187d7145e 0x19543ec89771286 0xbd631285bf0c6a) (w 0x1f8c3a382f30fb1 0x24f432a87df0f86 0x175c4a386250c6a 0xbce01d8945095e))) (q (q (w 0x2b44a088f105ea 0x12bc2eb8947127a 0x60a056c03b128a 0x2b446c82f30666) (w 0x175c4a3893d1aee 0xee01d8945095e 0x1f8c399822b062d 0xfca056c7d7145e)) (q (w 0x322453c40cb8196 0x238a0c1c6490a6a 0x1272179c959138e 0xbe624a87e71af2) (w 0x182c24787791aa9 0x13ec18a42fb92ca 0x14e40bc42fd8ac2 0xbf617e856485ff)))) (q (q (q (w 0x2d6417e8539018d 0xbf62a48ec2818f 0x192c2a483791e31 0xc1e36889168603) (w 0x15c218bc03b125d 0xc6e2a483790296 0x1e443f187330369 0x6d631b8df10fc2)) (q (w 0x2ac2a483571079 0x17442de84eb0d6e 0xd8471985ed114a 0x19cc32487df0f86) (w 0x130a18fc1f108e2 0x1acc30c86771a12 0x257a190c6490d62 0x6d42ab43258026))) (q (q (w 0xca6648883a836b 0x664052814903a1 0x2960fe848b0e6e 0x313a0a4ca3b0e49) (w 0x7450041998ba2 0x960128bf7003e 0x13b4278868318b5 0x14c4075817883a3)) (q (w 0xdbc2658139057a 0x14c40bc42bd83fa 0x28a19dc36f0272 0x70c0bc434d8d76) (w 0x32c7074353999e 0x14aa065c1fd0c92 0x28bc041436b8ce6 0x18dc46e408392ee))))) (q (q (q (q (w 0x187404543718c66 0x20ba045cb49078e 0xc542b34375862e 0x1aec7898148870b) (w 0x21320a4c5350c8e 0xe1e06d8b7b0dc2 0x39c02382390dcd 0x8c6f887e30e66)) (q (w 0x34dc1c38172808f 0xea461286b0870f 0x1e5c0c28361021e 0x19243f187331cb6) (w 0x3dfc0c0897a830b 0x52c180846103ae 0x18641d4829e8303 0xc0632484c7098a))) (q (q (w 0x8fa0c0c3790301 0x17435b8b45052a 0x8fe5af883a80bb 0xa563cb810f0601) (w 0x17442f385bd0155 0x3ac769438f82b2 0x692075c1a506a6 0xe3e0ac838f0bb2)) (q (w 0xd842b8439b86f2 0xe8633e8d6b0d82 0x6364e586210319 0x894054811f04c1) (w 0x1ccc0928b1f06d2 0x1eea08fc637054e 0x28a42f3412583aa 0x186c0c641d58702)))) (q (q (q (w 0x3c620a5ccb10296 0x22a0c6c38106c2 0x150440981790b52 0xd840cc408b9416) (w 0x1f8c39982e30f4a 0x22a0ccc22b0cba 0x2ebc16c408b89b6 0x2742d041038206)) (q (w 0x187430c8649189e 0xea430c81fe813b 0x66629a8c2b0332 0x7fe1158ce90601) (w 0xda46028e89038d 0x43c0cc43b38c6e 0x195c3eb85350602 0x7fc42a41998c6e))) (q (q (w 0x122a0ffc36903ba 0xb3416c89811b72 0x18841e3802d0052 0x14c4262816b0c32) (w 0x282c70d825f1696 0x208a014c4e50a6a 0x1ce46dc402d8016 0x382a052c48b014a)) (q (w 0x187c1e6810f05a6 0x3c5a166c2db0e6e 0x299c63a85eb0b52 0x1f8c389865308e6) (w 0x1f7c3e187e10ec2 0x1aec1b542d38cae 0x2e4c30c805c86d7 0x17629a86491696)))))) (q (q (q (q (q (w 0x368a0c0c5350301 0x29416643c38272 0x2c740bc42cd8a6a 0x275400c832c8793) (w 0x6635d867309fe 0x2d6c18a80930ac9 0x17aa049c6bb0962 0x11a41f3832d8896)) (q (w 0xd641c743cb80ea 0x21b465682051e32 0x7c40f48361109a 0x22540fb83811012) (w 0x1d1c33989210c92 0x19743ef87c30fc6 0x7a417e886c840b 0xe6a17ec92d0ce6))) (q (q (w 0xbf40f4886d195a 0x814199833d109a 0x1f0c4968921027e 0x235410c865d0fbe) (w 0x81646a800b1242 0x19f4360831b14d5 0x248446a8653040a 0x36dc3f2838c840b)) (q (w 0x49402e42fd8c92 0xbf44968d6b06c2 0x4fc15086190c42 0x17629a88950196) (w 0x602065c4171311 0xd840f0886d0296 0x14d432983131ad6 0x17441580cb125a)))) (q (q (q (w 0x1d1c00588d5040a 0x17646a865d0fc6 0x2fc200889b0b95 0x3a2c3bb80d70f66) (w 0x35d40a68257066a 0x313c1b08e5b04c2 0x38cc14385ed0ba2 0xaf44868471004a)) (q (w 0x249c32981f1109a 0x24b433982dd11d2 0x1f843b087290e66 0x32b443687df0f86) (w 0x195c3f1874703d2 0x49602e86370c52 0x24941158ee500d9 0xdcc1c0808b04ca))) (q (q (w 0xd4c238831f06f6 0xd5c0f38813121a 0x4e40f8884d13b6 0x7dc4368cad1012) (w 0x1d1c39987c303d2 0x194c32e87e30fbe 0x17431b8927112a 0x1b64908125125a)) (q (w 0x862045c13914d5 0x1f2a036c92100da 0x39c336838b0186 0x7c437586b10e3e) (w 0xd841b1836712aa 0x35ac10381851cba 0x19246bb82a71386 0x1ca438987470fae))))) (q (q (q (q (w 0x32dc49140c38fc6 0x13a448640e788e2 0x30c505850101ce 0x189449381570116) (w 0x32b443687df0f86 0x18dc6c581c903d2 0x19f4360821900ba 0x1b6490865300da)) (q (w 0x6c29b811f10d9 0xa5449280d3065e 0x23a449388950ca6 0x1f5c036853505ba) (w 0x18a432b87e30e66 0x752045c05d0c6e 0xec42e88361186e 0x1b435d8db7088a))) (q (q (w 0x1f0c3f187290e8e 0x18dc31486570fbe 0x496045882b00ba 0x35ac10380dd01ed) (w 0x3de1538be1124e 0x2e4c087843b1245 0x24340cc89250782 0x1b4474892701ee)) (q (w 0x20ac3bc87130e8e 0x195c3f187290116 0x18a402e82a70c6e 0x2752045c125125a) (w 0x136c11586571efa 0xd8414c8925015a 0x36dc22281490ba2 0x18dc44a892d0d76)))) (q (q (q (w 0x2b6045806d00ba 0x3f41e185ff1099 0xc0449280d30052 0xa629a88950272) (w 0x6c1e2810f0765 0x21344ed8e1b04be 0x21b40f2880903ba 0x1b429a84e50052)) (q (w 0x1ccc3a387d70116 0x362c3ef87c30fc6 0xa602e8637015a 0x3de01481e11055) (w 0x213410682cd1249 0x7ac1888e971cca 0x1b416e88950ca6 0x1f8c38986f70116))) (q (q (w 0x17431b80ad1b16 0xa6014882b00ea 0x248c04e85bf17f5 0xf042da8b93021e) (w 0xa44868199124a 0x1b429a80f710da 0x1f0c3f187330c4a 0x18dc0568d8b0fbe)) (q (w 0x7a4490402980ba 0x2594078824c80bb 0x88c12e406d92de 0x248c2d48aa50af2) (w 0x152c0f8806d124a 0x174421586b50a3e 0x11c471985ed114a 0x23a44938653121a))))))) (q (q (q (q (q (q (w 0x1f8c38987d71242 0x18d450d87df0f86 0xde43258029123e 0x1b64968673026e) (w 0x25423f8ee301d5 0x70c04283530d42 0x1b40fb88090392 0x4dc1bc8921112a)) (q (w 0x24b446a805d10da 0x17a4142405d9872 0x248402e821880db 0x1fc4cb816c80bb) (w 0x202469b838716f6 0x1f8c394892103ee 0x213448f86351436 0x7a40f8832f10da))) (q (q (w 0xb7401489210ca6 0x39a02ec05d054e 0x862045c7df0f86 0x2c02ec92100ba) (w 0x17b42148e40813b 0x1b242388f971cd2 0x39946a2801f1c5e 0x1ccc115823119c2)) (q (w 0x28bc4b787e30e26 0x1f0c3f087610fae 0xf12056c65d0fbe 0x540b1825f037a) (w 0x13ac0d288a50a96 0x22542388ebd1472 0x276c0f4886d1012 0x191c0f8884d06ae)))) (q (q (q (w 0x27446a80ad124a 0x24b4339865d03ee 0x247c490815700ba 0x39e49388e90052) (w 0x243446281a50791 0x204c056892501ce 0x21b442689db06ae 0x27446a81e903e2)) (q (w 0x249c49681f71012 0x55c490891f11d2 0x1974045802900ba 0x7dc056408b9242) (w 0x10cc058825e815b 0xa34245847708aa 0x25435080bb016a 0x58a058c0851416))) (q (q (w 0x2ed2073c54302f6 0x2ec05a80b1051a 0x39c0bc809508fe 0x7dc4048085118a) (w 0x22c48680ad124a 0x27446a81e910da 0x22540ab81c91416 0x248448f88e9124e)) (q (w 0x20aa02ec05d0052 0x1a6a02ec05d0182 0x16f42e18e8f1f22 0x28b42b585770042) (w 0x1f643ce87e30e52 0x8610a86290cba 0x845b78f491249 0x2a9479a824b01b6))))) (q (q (q (q (w 0x213461b8923042a 0x23a4493889503ba 0x1f8c38987d90d76 0x17420b886d0cba) (w 0x8418280188043 0x213200cc05d112a 0x21b44c6836b03ba 0x24342588315147e)) (q (w 0x247c00c88d50082 0x1f8c39986bb0052 0x235200cc05d0cba 0x247c0868be70196) (w 0x64415805d0052 0x841b581108043 0x17449680191056 0x75c1ef8ec28033))) (q (q (w 0x30e400c4021826e 0x179a04ec00b0117 0x112429380d71cbe 0x369c15682250456) (w 0x224c5778e8900ce 0x1f5c31283690252 0x1f0c3f187330e8e 0x2c631a8d8b0fbe)) (q (w 0xb7c60580d50485 0x3c3c0a840bb85c2 0x8ac49185bf0eea 0x1a436740cb86c6) (w 0x32c6a28c0b15f2 0x1f0c39986251cba 0x362c3f189270fbe 0x6404e88d50c6a)))) (q (q (q (w 0x1a64748029123e 0x3c3c34582b9096d 0x171c301866f0bda 0x1a4065c3411566) (w 0x18942a789270176 0x1f644bb87130e66 0x1f7c3e187d712de 0x23a404e88d50162)) (q (w 0x362c3f181ef13b6 0x247c31a805d0032 0x1a6415808b0052 0x97c7978a771219) (w 0xb3a05dc01b07ea 0x74c0bb80bb0eee 0x71a05dc8e9124e 0x2ec08789970036))) (q (q (w 0x3a241c08c09066e 0x1ccc312892700d2 0x21b429e87e10ec2 0x23a404e88d50162) (w 0x1d1c0f789db109a 0x17400c8d8b0fc6 0x22c014891f0c6a 0xbd4491401b9056)) (q (w 0xb3c4748927044a 0x18d40f789db0c4a 0x1a404b899680d3 0x213400d83610702) (w 0x1f8c3a3889503de 0x2c443686351b16 0x22c415809d11aa 0x23a4014891f0032)))))) (q (q (q (q (q (w 0x8043918c0a8037 0x2ee31a82e100d3 0xeba06ac54f03f1 0xeac48640e785ee) (w 0x1a1c2758e5f1d6a 0x12d4301848f0bfa 0x3541a180e7096e 0x1c6437d87810176)) (q (w 0x153c49382391cba 0x25dc3f187130c4a 0x1f0c3eb896f0fb2 0x14f431a8d8b0fbe) (w 0x247c00c80b110da 0x202402e88e90052 0x23541b383630036 0x108c3b440d5813a))) (q (q (w 0x17b4787868b0176 0x2acc2e380cb0cde 0x153c49380d50682 0x25dc3f187130c4a) (w 0x1f0c3eb896f0fb2 0x2c431a8d8b0fbe 0x17400c809d11aa 0x2ee4748029123e)) (q (w 0x89437e806905c5 0xe041a182ed03f2 0x2c400d80bb1d12 0x23a4493809d11aa) (w 0x1ccc3a386250a9e 0x646c587e30e26 0xa448f863500ba 0x22c00588d48037)))) (q (q (q (w 0x1ac4aa8c6280d3 0x2efc1bf80e680d7 0x39743c083630eee 0x1b3a045c11d0196) (w 0x22c6a28c0b15f2 0x78406587331cba 0x25bc3ef87c3023a 0x18943ec89770fae)) (q (w 0x1f8c37b871300d6 0x1ac0e386351b16 0x1ccc31281e10196 0x25dc3f187130dee) (w 0x1f0c3eb896f0fb2 0x47431a8d8b0fbe 0x6400d806900d7 0x23a4014891f0a9e))) (q (q (w 0xee200cc05d124e 0x2f5a00dc443065a 0x6c25e85290416 0x8a41af871d0eae) (w 0x181430582250456 0x1ccc094889315de 0x1f0c3eb896f0fc6 0x1c0200dc3370fbe)) (q (w 0x2fc17440298472 0xa84419405d855e 0xa9c5f0406991ba 0x27619c8c4c8117) (w 0x1205dc5f705c9 0xd8c3948733067e 0x4dc1a9400586ce 0x32e10a81c4817f))))) (q (q (q (q (w 0xcc206ac33f04c1 0x1254324870717da 0x704199869881cf 0x376425280db086a) (w 0xd8405440eb8a26 0x131c07380f7821e 0x125432480eb0112 0x131a075c6730032)) (q (w 0x1254324832101ee 0xc7438340f78032 0x7f43248ce50112 0x43628888d881fb) (w 0x44600c86f500ad 0xd8408ec5970d65 0x238c136887c824b 0x2f0c30883e08253))) (q (q (w 0x20ea0a4c8dd11a6 0x35e20a5c85d03da 0x195c33687d914c6 0x10fc19f8633189e) (w 0x18a424a883b1066 0x35e20a6c0190f46 0x12540698d7f05e2 0xccc311881882ef)) (q (w 0x5ee15381c10dc2 0x5ec06d8ed300ad 0x7f432e87e30e52 0x606549862282f7) (w 0x2cc1b08223048d 0xf1c266810f0152 0x6424a86490bb2 0x38fc6e689ec8333)))) (q (q (q (w 0x19603283e4834b 0x30720deca4f105d 0x98c0bf89f7142e 0x33b20bfc1fd0136) (w 0x2cc1b08223092e 0x684263810f05ce 0x6462c84950c92 0x6860cc82a70c6e)) (q (w 0x251a0e0c49f1915 0x3e6c593414b8296 0x19cc6c280eb01ce 0x131c0878dab0252) (w 0x1f8c39487330e8e 0x192400c84950cae 0x3da073c3710c52 0x36ac3298a610d82))) (q (q (w 0x6432b87e30e66 0x39c33e83710c52 0xf4c20580e704f6 0x2fb43838157095e) (w 0x14cc00c84950c92 0x131c5f6813304be 0x39e00c84950c92 0x19243cb8cc3053d)) (q (w 0x3de0fa883a81d7 0x19cc08680eb079d 0x39c00c849501ee 0x195c3f187330fae) (w 0x3aa086c3710c52 0x251c46c893f0ce6 0x1f5c00c8495021a 0x18a432b87e30e66)))))))) (q (q (q (q (q (q (w 0x30c41140eb86e2 0x7d43ec89770026 0xdc431486570187 0x23640c2893e821b) (w 0x39c32986c1021a 0x19f41b886290cae 0x3aac0da40e781d6 0x1f843b08791158a)) (q (w 0x238c43e865d08e2 0x9a432e40eb923a 0x38cc489410d91b6 0x1f0c0d085d104d6) (w 0x195c3f187df0e66 0x18a4075810d0c6e 0x1c1c1d481771b56 0x34c07f85a90c92))) (q (q (w 0x640738c590ca6 0x24f413e894681a7 0x39c00c817701a6 0x78c6ff817a81a7) (w 0x47c0fb881b0fee 0xc1c00084950c92 0x66417887df0f86 0x1f843b080250e66)) (q (w 0x34c32e87e30e52 0x9600c80e718b2 0xea40ae87fd0999 0x11c40128ac300ea) (w 0x1d8437b84950c92 0x1ccc0cc82f10fc2 0x39c00c865d0fc6 0x34c28880f7080a)))) (q (q (q (w 0x96073801918b2 0x21440f18dff0301 0xec410181991466 0x1f8c40687330e52) (w 0x20bc32e863705a6 0x94488894711b2 0x316431484950c92 0x7f4069801901ce)) (q (w 0x39e0698510804b 0x18a432986c10185 0x39c31b80250cfa 0x352061c0d30cba) (w 0x18dc3f18005800a 0x250446c882f0cba 0x9606980250186 0x17ac2e886b50071))) (q (q (w 0x20ec414867308e2 0x1e8c32e87df0f86 0x30e01281f50032 0x3f4261817f0295) (w 0x943d184950c92 0x272c01c40d38032 0x1c4c5338223007a 0x20bc32e87e30626)) (q (w 0x194c06980c31222 0x30e00c80250f46 0xe82069c6611061 0x30c0128653007a) (w 0x9632e87e30e8e 0x2b1201ec74b0841 0x1c1c25f83a9072a 0x1f843b086490032))))) (q (q (q (q (w 0x162408880c38cba 0xca073c1f5004a 0x4366d580eb9b0a 0x64073891d080a) (w 0xc740fa858881cf 0x125432480e70986 0x39e0fe80250032 0x1acc356837b0375)) (q (w 0x17ac40c85d107a2 0xc4423881bd03e2 0x19743ef87c30186 0x1b0401286490032) (w 0x7f432980e70cfa 0x36ac0f4886a8187 0x7d400c80c31052 0xad466e81c08187))) (q (q (w 0x27dc0bf868d0cc6 0x31643178bed0986 0x4460fe84950c92 0x1f0c32986c10239) (w 0x1e8c21f865d0fbe 0x9433e81110186 0x10140fa80e70032 0x19f408880c30f46)) (q (w 0x30e012801901ce 0x15a073cd850539 0x39c32983110de2 0x39e06180250032) (w 0x30ac0bc8d7f127d 0xa741d48503021e 0x190408084c71bb2 0x9424a86490e0e)))) (q (q (q (w 0x251c31288d90032 0xb6a08ec0c301ce 0x83449f83d1014a 0x7ac74b8e6510a2) (w 0x44448880750e26 0x194c1888019004a 0x1f8c08e882f0406 0x2364073894709fa)) (q (w 0x9400581fd0186 0x238c0cb8822804b 0x4a2052c4951912 0xd84222883b1b56) (w 0x1f9c08780a50152 0x1f8c3998019004a 0x30e0d988da814b 0x8e410982410079))) (q (q (w 0x4c31b826b1532 0x25dc32487070752 0x1ca404587e10ec2 0x29406180a90166) (w 0x643f3810f0fb2 0x9432e87e30e66 0x142c3f7885c807b 0x57c06d80e1095a)) (q (w 0x197473f87e30dee 0xf447e8075072a 0x1c1c1d487e7021e 0xf600c8649004a) (w 0x97a052c1490b11 0x20cc40884e51c9a 0xf9403980a51856 0xeec3f3810f01de)))))) (q (q (q (w 0x25dc227845b09d6 0x1d843eb8a2f0fb2 0x162431286570fc2 0xea44fa839511fa) (w 0x5e447a837103f6 0x1a3425384fb1bb2 0x19243838c89007a 0x7f40128019092a)) (q (w 0xfc135891c807b 0x1394489854f0c92 0x3bc01e88d30c6e 0xfe0fe80250032) (w 0xeec235819f03fd 0x1f8c3eb8733007e 0x21ac12f80ff0cae 0x32240478dab09ca))) (q (q (w 0xf44698637092a 0xfe00c802501de 0x2452002c9170009 0x129c64a88f504f2) (w 0x195c3f180050d1a 0xfc414891d0c4a 0x3bc01e88d30c6e 0x1f9c08784951912)) (w 0xf5432487070752 0x160fe8019004a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,2040039),(2,122060220579961),(3,70126184003809830262341765),(4,66498963746530484416618629),(5,1499188),(6,15033680016),(7,15033630864),(8,69823804902882792161992756),(9,208915598762037),(10,8191070527389321797684),(11,9335174021311655804956),(12,1736825),(13,4203860630714948891222332422503918239809372191),(16,8486502177489556856985),(18,123160202240121),(20,262473513798528463865146286084),(21,8117526773515532419205),(22,83566508015640),(24,139102516093015),(25,10604478561),(26,136904298799261),(27,4543792129817546187739591055704160),(28,15033680024),(29,123155570753623),(32,1139534415144755255),(35,20106723507854263866716871338271875090),(36,99143871148963304418385990),(37,103374594981762691779411975),(38,139103657795799),(39,13422764099),(41,716158662146629732),(42,86871620321304),(43,15033663640),(44,1139528365683712054),(46,11437512780695071793171),(47,8080633274370178130068),(49,1261055726097432583),(50,983023525803340261985565745170),(51,15237402456538739040278),(52,69521425950599280037642264),(53,309521583738530548281153871897),(54,7464659632429988480223559419379720),(56,75263897371708730498842720),(59,1010273924621897149609019056194),(65,567659614409430218643189777556256361857084),(67,138555177050236),(68,14967038156),(69,1387177408398270509),(72,14362271799),(73,139103322054742),(75,57732185347837087536160820),(76,16711950555),(77,118211795869897),(78,14020088509750529450037),(79,1139537163924963430),(81,140752589611209),(83,1333204036488699912),(84,11437526295343385714710),(85,139104060407996),(86,299613529841747990379925790744),(87,5866771760304721264740),(88,4612231001815485177887),(89,11437526291494960676886),(91,963856090553565245),(92,1153058960272244942),(93,7708083209995277477868291561545766),(95,61662227387340251060183185),(96,15034122265),(98,117112150016204),(99,140752589594825),(100,544994935452770372),(101,4650170931352864491979069004304937205528756277),(104,9187437916043837907089),(105,13134766396350950449176),(106,238052656529461),(107,4095636594410358423596),(108,9187383872848443678865),(116,999895335215251601),(117,9335020892325510586465),(118,84122639949876),(119,123709488275657),(120,1860043277463117903),(121,309521584181342480790636961817),(122,117107988783156),(123,138548666663009),(124,16712016072),(126,139102651064521),(128,117108257234996),(129,8117414167029220417588),(130,4237311748512541967176278604578929198225522692),(131,14228062310),(132,117107988668468),(133,5756068780064155664437),(134,1139528917520162913),(138,6287809446716622978699781021671442),(140,123709353599123),(141,12028610257628657418311),(144,8052963453101448864885242771972127),(146,13577956681807137677375),(147,9298285040065083850942),(150,16321605477540953281576964),(151,2535600811265479420420098462105604),(154,87421443301508),(160,9076816018191837995155),(161,13909308940825219350550),(163,32039854985043498058162180),(166,41875509650230040481218543769990111256),(167,1022632168554639751471857852454),(168,33551454981412405790564396),(170,487335527061643587385114881192299791220756),(172,1071983719941390526),(173,67405473472649639308132485),(176,959353042561581192),(177,549694344805174999790249975860),(178,138552827101237),(179,76473708391844517921349752),(183,13578136772466186821679),(184,117658012811350),(186,140752589652113),(188,14631420108),(190,36574286079824786096685064),(193,8486515702034146640072),(195,1153060607123661005),(196,995397782834741403),(198,792357192083203324494715469884),(200,70125999554378543873982599),(205,123158724673561),(209,1035950524204638342),(210,38091780363807241605667215380810507569909612265500),(211,1657520382720712757),(213,5192918373956085552022920720212168),(214,11400565275743691923509),(216,455615737116792044564228309044),(217,1878118150991290421),(220,6653363284858724441111982800183304),(222,123155906756632),(223,11363757363134139375636),(225,932349587141869713),(227,767558491579603399040955498500),(229,117658348077081),(230,544988887064698911),(231,905324690842787975),(232,61147023362351554587746831534156890156),(236,1878069770868719652),(237,463918594401951775),(239,563005485335814217),(254,163),(256,14647106643980540108804),(259,1387177408398270484),(260,6789117975588439728263),(269,8782545827965852227821587633684484),(270,959353042561581065),(271,139104932864213),(272,11544076420),(275,15385147571205036466236),(279,702645114753835061),(281,446468079699696563647250176208109058965570),(282,68008829591321131181178908),(283,684615321202122776),(285,1139520665008398408),(286,14021128846213328445493),(287,138549069545596),(290,68177841971287),(295,32038858770779428822024222),(296,8302030245798761136152),(297,15385543907765668716568),(300,69823399142078709566185604),(303,9798992004),(304,29058646076),(305,959379983817744517),(307,8523251546600273862791),(309,7858875991882063454261),(312,120410818732189),(313,633901773749039359182077394997),(314,76170813097362880814325812),(319,1365185175439756402694),(320,75263565316831546101391513),(323,13577348617789298352175),(325,15033204761),(327,140754200477896),(328,940933566386332932623208882246),(329,4612217473423544467487),(331,11363757332347545362452),(333,9187487456738981707830),(337,1032535087911119570582840844348),(340,1121520016703348919),(344,12282388532),(345,74357424376964631934189702),(346,12013690932),(347,8117526762517462917253),(349,62569327638966539927036037),(353,1387141674136010772),(356,3800470670434718113845),(357,548888),(359,46246947290080952022106150),(360,103916265185332),(362,1130506872912248884),(363,828760198978109492),(364,846774597487591476),(365,846777896022474804),(369,1396149973036613654),(373,13134604257418381697029),(374,2535563672761257684329551911649296),(375,3449161),(377,76170812957718852141654041),(380,1013430876867567799),(381,255942917925610919816231795776972032517671646166163481),(383,123710025187532),(384,15238010522208933044279),(386,101717107744820),(387,202323562160225),(389,136901614051380),(390,262473514794756239832709087236),(391,9334737104521325355032),(394,123709689569481),(395,123159664861280),(396,12101528030948740333593),(400,9445768915713806368958),(402,208924121587765),(403,15385575466496554401845),(404,138548935327868),(405,140754468692181),(407,136351858475061),(413,968386083560874137),(420,1711436584051908637),(421,1044949476249731207),(422,139103322169545),(423,421967749342211455522458759613479662010372),(424,1139547609822363810),(425,7527127353424409182353),(426,56826890376897407092906645875910033412),(427,139100905775156),(429,9335174032859615469768),(430,14020088513050675093573),(434,1783483730783207455),(438,1711537191580508205),(439,968387732828315801),(442,123159664394264),(446,99143871261569238289686598),(449,37783396506498337012621332),(450,1153045214430707913),(452,1585320401323089999),(453,224307217989731),(456,959379434061930649),(457,7708162438157791778243480163901510),(459,4280131070491999469604),(462,1459221259950268420),(466,9224480036175314411670),(467,112163609419908),(474,12986944727639021772873),(475,12027664488512367419398),(477,1013428127953821748),(482,707149264204210309),(485,1657504988081496089),(488,117108525670452),(490,139103322169557),(492,1121531562246217780),(493,36574286151886229029330966),(500,940933566386332929874429812744),(504,136349911810073),(506,545000433883062277),(508,202318528774189),(509,15385543892920651186229),(511,37783211944483109334548540),(516,1013427028106666141),(518,963856087936114741),(521,968384433152778393),(523,139103321907359),(524,1540298698364862486),(525,16980386005),(526,1112490274037334068),(535,9224385467181551575197),(536,1153060609606779089),(542,136349911810145),(552,86869807636510),(555,1130520617948323892),(563,12101501009351378804804),(571,544746211536181795868957089844),(572,1139534415548227636),(577,76473044606327328842653879),(580,117111411335220),(581,851275997957562420),(587,130857119236286),(592,1121531562715979828),(600,16980386011),(602,1540282755446259734),(615,140752589611215),(616,14020088509750731038780),(617,139102583201892),(619,828760199582089268),(625,64381166666242057993084980),(638,206716575621175),(642,66498779121447266145042484),(652,66498779337645890406162484),(653,959382182840803380),(654,64382089098034530724585524),(669,138548129792097),(678,1008928926440464542),(684,140752589668557),(689,9445746396065931976861),(694,905324690439970868),(695,1135023664799686749),(697,1013430326977044532),(698,1013427027905683604),(701,8301994212603360124980),(704,1612355194233610310),(705,164716274055694032269706713975612076515346),(708,138546787024920),(709,15385543905566645854268),(710,990910129816969268),(711,968358592548855860),(712,959370085729984564),(717,544968543952085012),(718,824242854582845526),(732,69823325301044376195244157),(740,1139537163924217958),(743,13134604257418785079349),(747,1139533865389334624),(759,4612231018857042952228),(760,136903426236440),(762,136349643374689),(765,138555176222816),(766,563016480049487932),(771,108211479504872670568833097),(774,15906414764),(791,968391031362986036),(792,140751918473423),(800,990910129816936500),(808,8301994201055870820505),(814,3080313),(815,9187437916044307701812),(816,1603350193733673013),(818,1153058410315169992),(819,990909029500035206),(837,1711436585126035516),(840,10470162529),(841,9445872513898734330066),(842,139104932773974),(848,7564070381167729320071),(853,4612231018860264521764),(857,140753462083774),(867,455606669324576701302606364724),(868,1787965337157812228),(869,124825391359385098349092908),(870,7859236316688510255249),(871,1823994134176776196),(875,1139531662541135924),(877,3383607),(878,59378997116988),(880,11363739314100409442324),(881,3350793),(882,1769972931565568044),(884,990909030104014900),(889,860291444220592181),(890,139102516387892),(891,3547417),(897,9260828538734539145296),(898,824256599485046934),(899,1108007568553976006),(901,136904768413748),(902,83571272753176),(903,1121496924475875481),(904,5756068781163868618805),(905,3547433),(906,14352044320389790793794),(908,1783483730447679532),(909,1387172460864380948),(911,1842030525603495980),(916,3547445),(917,76170443977819527712964661),(919,15385147562958699069493),(921,3547447),(922,14942340130748496445506),(924,1130504672546816052),(926,103374078581015020780683271),(929,950360687451996212),(931,3547457),(932,202317387866129),(934,3252549),(935,3318085),(936,2804229396311583113222),(937,557130448407167381323044233351),(938,3318087),(944,3514697),(947,126035018231867610875183154),(948,14610298737421724516418),(949,1153058410314539060),(950,1387141674136084500),(951,121510330744989),(952,13135045619527847690293),(954,202318529020005),(955,262463237744594294381683556356),(961,123153691705397),(962,262472306053458110236139733022),(963,140752589652175),(964,4280131070491999264804),(965,31133418946815949248544841),(968,3514721),(969,80273342496868),(971,11437512807084491972630),(973,8301994210401048494200),(974,3416421),(977,999917329071923353),(979,116560514449432),(981,4353927056735005851686),(982,3800389607291229757448),(993,3481969),(994,36574359997406019884474406),(998,3800421132487614677014),(1000,1787970838340345860),(1005,4464643554372663975953),(1011,123709488275606),(1014,454896551270432806),(1015,85770296008732),(1018,12618104424505784590358),(1040,139104931913789),(1042,16980582584),(1043,1878056574514593845),(1051,15089828501747556081668),(1060,76472860084835697019748486),(1068,1387164214124322836),(1089,206716307021879),(1090,136350046027873),(1091,990910129816969369),(1092,138548934582325),(1094,419247152002633912475140212974032112369668),(1095,1121514519011123350),(1097,1396163716932059167),(1100,563016480653221908),(1107,206716307144791),(1110,1603338098971279413),(1113,828762947018981521),(1118,120960709206212),(1120,120410818715796),(1122,1040445326866243729),(1135,84122706026505),(1143,68726255222837),(1145,905309847033135237),(1146,1040455223410835663),(1147,1711436586065633340),(1150,544975691784421401),(1151,14905446623357811671084),(1152,123710025072775),(1155,1116972980930379896),(1157,1153060609606779084),(1185,1711436585663037499),(1193,1035892792662614089),(1194,19864395781),(1200,169328347815956),(1207,3383639),(1211,3416445),(1217,1612345298226176079),(1219,138003474981012),(1223,990909026278645893),(1225,118211594150041),(1232,3121521),(1234,11363757328498918924313),(1237,139104932954332),(1239,15385147566807593812028),(1242,139104932823228),(1246,123157516566553),(1249,207266330877997),(1250,9187478468785342161058),(1251,463918595274367001),(1256,15237506057473788264470),(1264,109959552278600),(1266,53331213066245),(1270,262470492037476332793191841836),(1271,140754200223928),(1272,11363757328497979400217),(1275,7933005284632488460420),(1276,206716307161189),(1281,120960709206164),(1283,1153060607593455764),(1285,86321931657268),(1290,7895909108658213396501),(1297,990909029164671124),(1298,1121520016568869021),(1301,3449209),(1303,3383655),(1304,563006585048588341),(1307,117656133484597),(1310,139103322153148),(1311,140752589553823),(1312,14020088505353087230043),(1315,123155772080153),(1317,1153060607929000084),(1318,4612235524110300184636),(1321,959379434061930644),(1325,117658213949526),(1326,905307647808536721),(1328,100066162122806),(1330,1121498015665127448),(1331,162732620169241),(1332,1121512867863363608),(1336,905324690708570245),(1341,83566440783896),(1344,85772108308504),(1345,11363716799950899028004),(1348,11990861078954968186946),(1359,3121495),(1360,28412966863738020437475350),(1362,162734499340326),(1365,100063947628598),(1368,138000387637410),(1382,141303955292260),(1393,67404108413587084887031944),(1397,545000433882791944),(1398,1108016364915245215),(1400,1153060609338491070),(1404,1697904891965546503),(1412,959367336615452819),(1416,554659404659050865896937603208),(1419,136904768413849),(1420,138548935098465),(1424,7010478906672111837326),(1425,1711436586065633372),(1428,1711436586065240109),(1437,9335052420825128099997),(1439,463926290983346229),(1446,1153045213625295005),(1454,762648444787428043440544735285),(1455,138549069316121),(1461,59378527404049),(1466,36574286151890077655572502),(1468,1013427027301343385),(1472,9335092956520309342367),(1475,1013431976244936861),(1476,136347831435317),(1484,108203214782563296289038374),(1485,117108257235078),(1496,13208413748962578186278),(1497,13208332683068834390071),(1499,71939277553794800009076881),(1501,486445391383289909),(1503,1540282755446136851),(1504,1121496923200757908),(1505,1135007172124975158),(1506,1135017067729715261),(1512,1657393389127671825),(1517,16912425077),(1520,1387177408264028205),(1524,1396163716932059143),(1527,1010196854899879905402200621122),(1530,15385147566807594008612),(1531,1477234008990973960),(1535,1603350193733673028),(1537,1612345298226110519),(1538,3014763),(1540,1396163717401862163),(1541,545000433882808328),(1546,37480722248663321169739820),(1547,136904298651801),(1553,13208400238163696074807),(1555,12618036865012607426579),(1557,4464634540024033370134),(1559,136903426236569),(1560,1139533859148005463),(1562,1139547610023633044),(1563,139103322218524),(1564,14228103221),(1567,4612240021110173220910),(1568,1711506404651393084),(1569,35667370426251869587816486),(1571,1711436585663029340),(1576,117112082825237),(1579,13134604257418381795333),(1583,1711436585662906427),(1588,1135029716073283614),(1594,1477224663142154265),(1598,1139534964633034930),(1600,9187491968584946090036),(1601,139103322210519),(1604,123709488251015),(1616,12618036865013211799574),(1622,122609976639518),(1627,202318528946256),(1631,33551602487808252008824862),(1634,1153056760510529659),(1636,9740317759665520820228),(1637,1612345298024710199),(1643,1013427027636887685),(1646,1884387),(1648,162734633574436),(1655,8117490733720443977873),(1657,1387159816077869085),(1660,9297848144166682435708),(1673,1153045213558153375),(1678,1139547610023387289),(1682,139104060448981),(1687,202317388062737),(1691,828749752879423623),(1692,101165338624135),(1698,1396163716931960851),(1699,6789108968389319204997),(1704,1648378493358686247),(1714,13134604257418516668452),(1717,175930249560117),(1718,554009278781251606),(1719,117659958976631),(1723,8389435445),(1724,120960574963845),(1725,1139547610023633080),(1726,1139527817807241369),(1730,1139528917520195737),(1733,206716575621238),(1745,689133216293068933),(1749,118211795476633),(1756,1126026915335233695),(1765,9335178530960543547549),(1767,101717040627765),(1769,139104932921559),(1770,1607818055877165076),(1772,117112082899092),(1773,1108003719927685270),(1775,136353804632183),(1779,12618117933105643446342),(1784,206716306645045),(1789,1013430876330598559),(1794,12987070831177568575568),(1801,12618577314011262107670),(1803,1878060425019826196),(1812,76167972019532010070442038),(1815,21761550277852453192908804),(1816,139104932970718),(1817,202317522280521),(1823,262472305979671133941301526556),(1826,990909029500002437),(1831,162734499340296),(1832,76169115753697226446110844),(1838,1819512527802261548),(1842,162734633574408),(1844,12101528030949210136644),(1854,9445746397715535364253),(1858,262470492037476332793527459884),(1860,175930249560109),(1867,162732620152857),(1868,1711436585126035509),(1869,15237474527328594370598),(1870,1819512527668027438),(1873,75566350228091812975992982),(1878,119989097659022580941733892),(1879,1387164214594281522),(1886,716156463324733575),(1893,76473782453557432727797905),(1895,1603350193599184932),(1897,626464157218677831915835392145),(1903,1387164214124494893),(1904,906265804861850052021618925621),(1915,9150598490336890331256),(1918,1117015316825890936),(1920,9224480053219892256927),(1927,24696946767),(1934,1139547053220429896),(1935,126456051982423),(1937,3468379744108645072903),(1939,7637857357461762179208),(1941,1139534412461129885),(1943,180324806459409),(1948,1477236209624883205),(1950,162731277746181),(1963,136354475212825),(1975,162732620169223),(1976,74959046177398833338679416),(1977,1139547610023649464),(1987,1139547611433074913),(1990,1033125766064871882756),(1991,1387164214594297909),(1993,16020148803903340054364164),(1995,15237474527328594370615),(1998,139104932905160),(2009,74960780054225078624641049),(2010,66498779297092601092710548),(2013,76472417308913291784069273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a447a825105f1 0xf624a87a305ba 0x15f40c184590299 0x192438380ef007a) (w 0x1f9c0a2825f07aa 0x1401284951912 0x1e8c16e802d0032 0x57a01ec019000a)) (q (w 0x19743f186f718a2 0xf447e8075072a 0xea43f3810f092a 0x9400c86490e0e) (w 0xfe4778912807b 0xcfc07783d5123a 0x3bc1ea803d123a 0x212a034c019004a))) (q (q (w 0x20a403483bb03d6 0x3bc00287a3007a 0x33ba002c019004a 0x4046ec402581f6) (w 0x3ac634403d892a 0x142a4801903d2 0x1ce0f4845080d3 0xe4002854900d2)) (q (w 0xe600285490a6a 0xe401e81f50379 0x5e42a485350032 0xe600285450a7e) (w 0x11c41fc81d102a9 0x36144284069837e 0x23e19f833d128e 0x24f2052c1b31279)))) (q (q (q (w 0x23c428876f064e 0xf432e87d903ba 0x14fc0bc8019105e 0x14d401c88710a8a) (w 0x21c40f080050a92 0x142a485350072 0x17ac65f8d6a800b 0xf624a82588073)) (q (w 0x22413985cd0de5 0x26ac1a889b50d72 0x2260fe86430006 0x30e0bc8cdd0281) (w 0x38610a8dd51159 0x39e42a80fb1065 0x3ae41880fb10a5 0xe5406d80e701c2))) (q (q (w 0xc19f88bd1406 0x44659f892281ff 0x3fc08387a711aa 0x13cc19f8b8903ea) (w 0x3844a740ff89d6 0x361442d833d072a 0x36c01e895712c6 0x12542538d79094a)) (q (w 0x20e407f84eb1256 0x7a4656403d83ea 0x3da083c1fd06a2 0x3de4968a0301f6) (w 0x125433986b90d25 0x13ac07b8107023b 0x236a083cb1901ef 0x47e00185a7162e))))) (q (q (q (q (w 0x13ac07b8089020d 0x169a01ec03d01fe 0x3dcc7c38dcf0906 0xc321811d1242) (w 0x221c64189208113 0x22601e84eb0112 0x38649f80e11279 0xc29a8395067e)) (q (w 0x280c06d88bd138a 0x2e207bc5fb03fa 0x157418a86310356 0x3fe35e80990a6a) (w 0x2242fd80f71871 0x5e2044c03d09d6 0xa4a07bc47b0902 0x3fa083c63b0456))) (q (q (w 0xe7c06140ff8006 0x1c4408582b31bb6 0x22f45018d79045e 0x30e3218003092a) (w 0x13ac06180ff1241 0x382044c089007a 0x36c1ca808f0006 0x3fc49088bd1406)) (q (w 0x22601e84eb0112 0xf54047cb8912c5 0xf404489451256 0x2261a2876c807b) (w 0x1c62061c0270739 0x20e2070c339068a 0x7f455840ff9eae 0x4a60fe848a823b)))) (q (q (q (w 0x1472099c1fd1091 0x7f4795414183fa 0x5260fe8b80828b 0x3eea0a5c1fd1da5) (w 0x7f47da414d83fa 0x5760fe850482ab 0x19420b1c1fd02c5 0x7f423b417783fa)) (q (w 0x5fe0fe835082f7 0x8d20c0c1fd13ed 0x7f404b418383fa 0x3fc1ea892a812f) (w 0x2bb40c540ff811e 0x62e0ee887a830b 0x216c07f892b1b56 0x24ac6c2808e832f))) (q (q (w 0x241a07fc19701fe 0x3e720cbc2091a8e 0x1c3441d41998006 0x3fc0fa8199033f) (w 0x17ec01b80568343 0x3fc0d0819901fe 0x373a0d0c1a11242 0x1af419089ef0552)) (q (w 0x3fc0d080030a6a 0x4fc44782808343 0x30bc46a413f892a 0x190c35c828e8357) (w 0x25646bb8948836b 0x41c4a341bb8006 0x1cc43e41bd90e2 0x6ec0de8dab03d2)))))) (q (q (q (q (q (w 0xcfc49640739b56 0x1864180873f031a 0x21b409c89930a92 0x1cc492892103d2) (w 0x1ce0018643036a 0x4fc4718d7711b5 0x1ce03981b50356 0x1a2433684cf0171)) (q (w 0xcfc6b5874112ee 0xd8402680870c5a 0x1cc29a86bd0642 0x3fc0d0803d0006) (w 0x20ec07e882a807b 0x1ce6e78824809b 0x27ba051c6bd0145 0x28c449e413f8d7a))) (q (q (w 0x17ec09f893f11b2 0x1ce00180731b9e 0x3f441284831241 0x1ce0fa80730006) (w 0x17ec6bb80a31279 0x132039c1f500e6 0xf403988311aee 0xcd4365404d81fe)) (q (w 0x3f449240738e12 0xc4a48d7712b2 0x2a9419f8acc8147 0xc0439f8709031a) (w 0x264c2a486190172 0x190c001813906de 0x21f209cc0a30456 0x35dc5dd87ed1042)))) (q (q (q (w 0x8ac0f4813910e6 0x6aa09cc0a3054e 0x236c6bb88e301fa 0xc2420940fd8272) (w 0xd342fd40fd81fa 0x28c439893d020e 0x1fb441085fa8273 0x8ac1538d771776)) (q (w 0x1af42ac833a827f 0x4fc49e81390a6a 0x305c49e40a38146 0xd3414d413991b6) (w 0x4e46bb85fb104a 0xf402680fd0146 0x30c032403d81fe 0x1d344d289f10556))) (q (q (w 0x51a026c4f50ed2 0xc542044027804e 0x134454f8ca080cb 0x106c4a240a3891e) (w 0x30e495808f0bea 0x17ac1be85d31511 0x89c3c640fd8bda 0x3fe23885570f16)) (q (w 0x3dc2012c76f0049 0x145c0a5413980fe 0x1cac1378ae2827f 0x3ec28a80250352) (w 0x2845904025812a 0x59c09f819706f6 0x7a443d81f7102a 0x216c49580fb065e))))) (q (q (q (q (w 0x288a0a3c0c303e2 0xa2405a8705085a 0x4e405f8b11012a 0x2c241bc83a50142) (w 0x205443d8167027e 0x51c32581f703d2 0x24ac28b867301f6 0x7c442d854f0186)) (q (w 0x2d610081c6812b 0x221204ac095011d 0x4e60f8885b029a 0x30c4a78d7712c6) (w 0x121a04ac92b012a 0x159c3c381871dee 0x7bc40a40c38a12 0x51e1d687ac827f))) (q (q (w 0x23c35d84b10185 0x30e4958095128a 0x23a0a5c75304cd 0x25406183d71e3a) (w 0xa5a04ac199011f 0x6b40a3810f11be 0xc42a82a70f9a 0x206419f847110ae)) (q (w 0x186c75140c390ba 0x20f43878379026e 0x59e001851f0a4a 0xcc4598d371735) (w 0x59c07f856f0d22 0xcfc06188450612 0x217431681f51032 0xf40f8884f10aa)))) (q (q (q (w 0x25604a808f0006 0x25604a81f11095 0x30e01e8a4706e9 0x20843f64095812a) (w 0x2174429822b1776 0xa9c047800310aa 0x1a4406c88450fde 0x7c40fa80331032)) (q (w 0xce0618095011e 0x15842b381871201 0x5c441640959736 0x30d404a8dce8187) (w 0x36635f85091af6 0x28fc71884530171 0x77443686730a7a 0x23c2fd86bf01b2))) (q (q (w 0x7bc40840b98a9e 0x1af404c8a3f01ee 0x59e00181dd10ea 0x332c30081930d11) (w 0x39410d87b10fe6 0x6b45f082c701be 0x236c316833d054e 0x254c6bb8167075a)) (q (w 0x23c05c80031e3e 0xf40f580c30066 0x17ec06c890c8173 0x2e401f808f0a9e) (w 0x17ea01fc33d0066 0x19142a7800306b6 0x47c38640b9811e 0x2e46bb808f05ba))))))) (q (q (q (q (q (q (w 0xfe0f58033007e 0x1afc284832b0709 0x2354088809e8173 0x17ec001803d0172) (w 0xcf404780330a9e 0x33c63e40b9807e 0x68c015810b019a 0xcac11783150aba)) (q (w 0x347401e8509186a 0x23c00186bf19ba 0x7ac2f8402b8066 0x153c2fd80b90056) (w 0x2e601f8033011e 0x23c066c6bd018d 0x2e461c803f0066 0x35dc0018948807f))) (q (q (w 0x373c322835a8173 0x33e001801702ae 0x25661a86bf0129 0x20646e7802b019d) (w 0x213400b8c37012a 0xcc047854f0bf6 0x5e01f87ef007e 0x1c2015c6951275)) (q (w 0x5c0fa808f02ae 0xfe35c8a068067 0x63c047800301ce 0xfa04ac0170a2e) (w 0xfe28b882901f6 0x3ec2a686a1001d 0x1ae40bf8a071216 0x145c01f86670ce6)))) (q (q (q (w 0xf40478033002e 0x22342f982c8807f 0x1b3c4b08e9d1cba 0x310c03785d51f1a) (w 0x4ac0a38123035a 0xeb431c82cb0456 0x181c57840cf88e2 0x1ef41b0896f145e)) (q (w 0x147c2de85ed0dba 0x26d40bf89ab0666 0xfc238863f0d72 0xac00b8517012a) (w 0xf40198375011e 0x23c068853a807f 0x3abc76f8072812b 0x238c15381ad19c2))) (q (q (w 0x20ec4a88215012a 0xdd401f895912be 0xac00b80030066 0x304019c03d011e) (w 0x1ae45ae8922807f 0x20ac0d581ad0ce6 0x24b404f8927007e 0x23c01580030066)) (q (w 0xd4147402b807a 0xac04386bf0c7e 0xc1a015c017011e 0x1e0a019c0131342) (w 0x1f3201fc02b03ea 0x1d62039c2a7019e 0x3a62041c75b0106 0x8cc2e285ed1342))))) (q (q (q (q (w 0x18b428f85510106 0x35dc19f83ad08e2 0x1ef407887148107 0x11c402480fd0e96) (w 0x27941aa4095875a 0x3a6c3e38069045a 0x1d84394896f145e 0x13c404a87630eb2)) (q (w 0xde404183ff01fe 0x11c4165862d1036 0x208c6bb833f0c72 0x18fc0f4883500e6) (w 0x30c00b818f1052 0x1a6015808f007a 0x35dc0c78073023d 0x30c01980b900d2))) (q (q (w 0xf41ba808f0056 0x2a82019c017007e 0x244a034cf2304fe 0xce0158d770066) (w 0x203c04280531e4d 0x2304439817903ee 0x5c41880fb0722 0x1494019802b1aee)) (q (w 0xf401f80c306ea 0x124410d87f280a7 0x2a0c1098069020a 0x1104275808b040e) (w 0x252c0bc8155035a 0x3ec1c888c110e6 0xa9c083822b1062 0xb2c3168017031e)))) (q (q (q (w 0x35dc4a48639067e 0x23c00180330056 0x14c01e803f0186 0x3445e0800c8067) (w 0xcc46d870d01f6 0xac00b808f1aee 0x5d402a400d807e 0xce28586bd144a)) (q (w 0x1af451281750ff5 0x5c28581e103e6 0xa3a01ec08f001a 0x3ec25386130d7a) (w 0x23c01e850b0066 0x23c01a8017001a 0x1a2a006c017001a 0x248a00bcbf50582))) (q (q (w 0x360158d77001a 0xae17387f51d09 0x213a019c5c912b1 0x31d201ac85d0062) (w 0x6201ec3ab08d2 0x142eb8947014a 0x340fa865d0fb2 0x3cc277804c807f)) (q (w 0xed2026c00d0c52 0xeac024405389da 0x6412982368093 0x1441688a70fb2) (w 0xfe006803f0c52 0x1449d81490395 0x140b24055801a 0x3400c80550cfa)))))) (q (q (q (q (q (w 0x340028933007e 0x235c20b886e80ab 0x28f4199859b03c2 0x1dc400680051276) (w 0x19743ec879d007e 0x3402a80050032 0x2cec07b8e7c80d3 0x202c0e586bb0a7a)) (q (w 0x24ec69285bd0e92 0x1432e87df0f86 0x1e743b84083801a 0x2854041865d0fb2) (w 0x6402a8069000a 0x1b2202ac03f001a 0xa0c6b540699e7a 0xf92041c71914ce))) (q (q (w 0x23e18687691d5a 0x27e006862907d2 0x1b200bc977002d 0x23c338846d0b8a) (w 0x25dc3f18713013e 0x1d43ef87c30fb2 0x19743f08761007a 0xc44a8406d801a)) (q (w 0x393c006801900aa 0x19743f1871300ea 0x65427b408f801a 0x100c2038c471882) (w 0x1df4041800d0c52 0x18c0af811300d2 0x1d1c31481bf0112 0x1f8c39487130dee)))) (q (q (q (w 0x13c32e87d912ee 0x18e03a83d7001a 0x12dc3b388370715 0x1b4337848f09a2) (w 0x3a5c72782c1057e 0x25dc3f187130c52 0x19743eb896f0fb2 0xf5c006804f0c6a)) (q (w 0x4c06e80e300ea 0x25dc01f854f00c6 0x64018865d0fb2 0x18e047800d00aa) (w 0x17f42e982911c7d 0xf6c4e884190146 0x16044b7862916ea 0x1a60068a2f075a))) (q (q (w 0x175414883390349 0x1a4305848f0ba6 0x18a41ed89d10832 0x1d844b787d912ee) (w 0x28bc1d685810fc2 0x1a6006865d0fae 0x178c04e85831731 0x19bc1c98de71652)) (q (w 0x1a417d81170f0a 0x198463a804d08da 0x16040278319007a 0x23c03183ad184e) (w 0x28bc3b080550c6a 0x1ca43ce897712de 0x1f8c3ec87d70fc2 0x153c1eb86290cba))))) (q (q (q (q (w 0x20b201ec00d007e 0xf4006803f800a 0x12d42478784809b 0x3dbc1ee812d0972) (w 0x11a423682830492 0x25bc1658039049e 0x18d43ef87c30fae 0x25543a38d6b1386)) (q (w 0x3432e87e30e26 0x134187819e809f 0x4841b24055807a 0x8dc0264063836e) (w 0x154069803d001a 0xf432e87d90f3a 0x1446b403d801a 0x1560028932809b))) (q (q (w 0x173a034c0051275 0x3431485ad0b62 0x20e002886e80db 0x24d2044c005125d) (w 0x30c44a3408f800a 0x16602c88e2813f 0x28e00686290e35 0x192052c0051261)) (q (w 0x14006406584e2 0x33e7c789508173 0x24d2068c06516bd 0x8ec48740d3848a) (w 0x364018809281b3 0x3400280190bae 0xca2049c03d03ea 0x640fa894701a2)))) (q (q (q (w 0x3401e8093123a 0x346002890e8127 0x2fba06ec005109d 0x10bc0bc40e589e2) (w 0x15d46fd8987018a 0x19442240c58a16 0x31442940e790ca 0x109c3e840f190e6)) (q (w 0x38400b80e301e7 0x5bc2df88991d9e 0x1f8c38988ef042a 0x1f7c3e187d90f3a) (w 0x29400bc00d0cba 0x24c01e800d011e 0x1cbc21580ca811f 0x7ac42940cb847a))) (q (q (w 0x1f640d9887300ca 0x6431486350cb2 0x784049800d011e 0x245c00b891281c7) (w 0x38e049803d01c6 0x1f8c39487130195 0x25bc3ec89770f3a 0x18a431a86590fae)) (q (w 0xa2a065c33f001a 0xf404980e3002e 0x19643ec879d00da 0x3404786290c6a) (w 0x1b6006803f002f 0x38470b8c5701e5 0x16fc767816f0d56 0x8dc41a803d11de)))))))) (q (q (q (q (q (q (q (w 0x1e743f18713002e 0x195c3ef87c30fb2 0x34314806d0c6a 0x5e00b8a7b1062) (w 0x166a01ec5211c09 0x3406d80fb1112 0x2efc7c6406d802e 0x1ccc00b81570096)) (q (w 0xb1401187d712de 0x1ca431482a7058e 0x8e0068df10fc6 0x12e49780411275) (w 0x34437803110f9 0x5dc2eb408f8172 0x77449d803503d2 0x1f8c39980171126))) (q (q (w 0x3405c86290cae 0x10347c74093854e 0x2e449d8931029a 0x29c472840db802e) (w 0xc4067806d1112 0x1ca4006801701b6 0x56c0ac40cf8fc6 0x4d4054808d06c2)) (q (w 0x23600b800d021e 0x5a4053c061014d 0x7dc2e88817011a 0x24740398e330066) (w 0x1c4c39981571276 0x34c3ef87c30fc6 0xd407d80cf0a9e 0xce00b800d0172)))) (q (q (q (w 0x1ed411584011dc1 0xd8c372805d182a 0x2a0c130820f008e 0x2ac199859b1f1e) (w 0x38cc2f682870b7a 0xcc06c851708e2 0x5c0ab81f1006a 0x1f0c3f187290e66)) (q (w 0x23c06780d30fbe 0x195c02c832f0126 0x18a405c86531bbe 0x7bc01a4033801a) (w 0x263c03f850b102e 0x1b40b68173026a 0x23c05c8317001a 0x362023c0170126))) (q (q (w 0xcc02380310096 0xcbc049808f019e 0x18a43298ddf0cae 0xce00680b900b2) (w 0x2e419f8f8f1261 0x5f2023c7e30e52 0x3a64212811b0852 0x39401582410972)) (q (w 0x148c3cb80b3025e 0x9fc109871f0eaa 0xd9c1b18e5d0046 0xcfc10385ef03e2) (w 0x5c0ab82cb01aa 0x25bc3ec89770e26 0x2fa4394808b0fae 0x195c3f18733054e))))) (q (q (q (q (w 0x4c023800d0c52 0x377c32b87d912ee 0xcc31480b90ca6 0x32c46d4023801a) (w 0x3e32015c0b911ae 0x182c15583990e7a 0x85475788270586 0x1c4c3ec801702ae)) (q (w 0x1f5c4b787e30e52 0x11e00686290cae 0xcfc0f8802b11b6 0x194c6ef802311ae) (w 0x8e00680330172 0x3405c826b1261 0xbc5bc88528057 0x37c69c817304be))) (q (q (w 0xd8c5418115017a 0x81c036826b06ce 0x1ca439980d5067e 0x3431486570fc6) (w 0x5c05c83170cfa 0x25dc009832f0056 0x194c6ef86570fb2 0x8c00680330c52)) (q (w 0x9ac46d40138172 0x2e43298ddf0026 0x3c2009c033001a 0x62011c15701d6) (w 0x3e4a009c00d0026 0xb14161801d0086 0x85455283330496 0x7dc40584d31d96)))) (q (q (q (w 0x19743f187130e52 0x18a401a80fb0a2e 0x19cc00b831702ae 0x3405c893b123e) (w 0x2e400b831703e2 0xc0c1bb8144803b 0x167412f816100a2 0x230400486130c42)) (q (w 0x3ec5bc81191afa 0x24ec28480170026 0x2600e80b9123e 0x213c20b81dd011d) (w 0x4c48f801d0012 0x3c9a004c0b91276 0xaec131401d833a 0x28dc004402b8746))) (q (q (w 0x1b340bc40098172 0xac714402f80be 0xb74042816b0262 0x14ec18b403381f6) (w 0x1aca025c0170172 0xde405f81c3004a 0x2c2467c8017026e 0x38cc0f485d1011e)) (q (w 0x1b040258033123a 0x2e43298017062e 0x195c3ef87c30026 0x2401886290c6a) (w 0x874575404b801a 0x254466b82150306 0x18d400980170c52 0x2e401a80090062)))))) (q (q (q (q (q (w 0x3cbc48e4051801a 0x195c3f0876100a2 0x2401886290c6a 0xd400b8b79072a) (w 0xe9a028c00d0172 0xc9c19986cd056e 0x14440b803312a2 0x3ec0258b790a16)) (q (w 0x4c05c8017006a 0x18a431a86570fb2 0xce00680090062 0x7dc1eb80cb101d) (w 0x11c407404b8012 0xcfc0fb804b100e 0x5c05c83170066 0x12e00680090c6a))) (q (q (w 0x1e4a028c07904bd 0x5ac098813b0056 0x4c0658913010a 0xae00b80fb0012) (w 0x2431a80470195 0x2522023c33f001a 0x25403086170372 0x174420f80250d5e)) (q (w 0x49409b81c306a6 0x11c40298e330c96 0xd84429802b10e6 0x11c6b581e90d82) (w 0xb2c32983170096 0x4c05c801702ae 0x1d843f187130e8e 0x1f7c3e187e10f22)))) (q (q (q (w 0x195c3ec8977064a 0x2401886290c6a 0x244a012c033001a 0x1d840f280231e5e) (w 0x2de41ca826b0fc2 0x2431a8657002e 0x94019800d0c52 0x2140c181608057)) (q (w 0x18a023c01719ae 0xdb43eb896f0e26 0x35ac3ec89770e52 0x18d432b87e30e8e) (w 0x12e004800d0c52 0x4dc75e83c5015d 0x11c489804b10e6 0x4c07d802b101e))) (q (q (w 0xc43ec8977064a 0x195c00b802504d6 0x3431480090c6a 0x9601987ef0066) (w 0x5c05c831703e2 0x10c06f87508057 0x216441381a715d6 0x1ca4389833d154a)) (q (w 0x1f0c3ec879d0fc6 0x2431a86570fbe 0x254410a800d0c52 0x9400680090062) (w 0x842dc89128067 0xd840ee88730a7a 0xfec3a380131ad6 0xd1c3f180170056))))) (q (q (q (q (w 0x195c3ec80250066 0x3431480090c6a 0x2e6c053816a8067 0x4dc29e80210296) (w 0x205c0ee8361011e 0x4c0f7833d0702 0x195c3f187130e8e 0x2401886290c6a)) (q (w 0xac012818f001a 0x2740274021802e 0xb7400b81570706 0x12c015854f0026) (w 0x1f644bb83471882 0x2401886350cae 0x84019800d0c52 0x3dbc364402b804a))) (q (q (w 0xaac23482830ed2 0x28c3708039049e 0x13d467981930426 0x12c6b5802b09de) (w 0xb7400b81570596 0x1f0c38987470026 0x1ca41b680330fbe 0x841a38c410fc6)) (q (w 0x195c3ec8977004a 0x18a400480310c6a 0x260068019001a 0x296c00483571b95) (w 0x1f0c2f685bd0ce6 0x364238865d0fbe 0x24271400d8062 0x1bc72e80b48027)))) (q (q (q (w 0x119c5fb87690e6a 0xe0200bc2dd0002 0x41b48e890036 0x863f1874705ba) (w 0x9616e80010161 0xbb40878225059d 0x1894744838100ce 0x1f8c3a387d70c6e)) (q (w 0xeb4615402b89fa 0x12bc0f483168067 0x10e36d814e8073 0x332c119860106b9) (w 0x41d68f971cd2 0x11e2388a2f05ba 0x7bc0a1812b1c5d 0x1941fb88190752))) (q (q (w 0x399440d8061003e 0x189441a802119c2 0x1ccc6a287131052 0x8ac31b8d8b0fc6) (w 0x42025c005105a 0x75c16a815300b6 0x5ec1bd80a11b72 0x14f41e8850b002a)) (q (w 0x1d3c02440118012 0x17b472e81510b8a 0x1261b183f90bd6 0xb8c173822511fd) (w 0x2241e880c4809f 0x14e004808301ba 0xda02dc48d1c25 0x1ba201bc0090776))))))) (q (q (q (q (q (q (w 0x132202ec0090a16 0x17e12f8181027a 0x18e03d808104bd 0xb62033c00905ad) (w 0x2416d406d8012 0x1ce00483d080df 0x3d203cc00901d9 0x24168407b8012)) (q (w 0x206004810880ff 0xac2045c0090569 0x2422b408d8012 0x24e0048478811f) (w 0x299204ac00914d1 0x24094409d8012 0x28e00484a08143 0x1462053c00909ad))) (q (q (w 0x2424440a98012 0x2be004851a8157 0x15b2059c0090281 0x242c640b58012) (w 0x2f6004858e8173 0x190205fc0090c5d 0x2432f40c58012 0x33e00486c68197)) (q (w 0xeea069c0090dad 0x2437a40d58012 0x3760048c8081b7 0x1ce206fc0090361) (w 0x243a140e18012 0x396004870a81c7 0x1642075c0090b11 0x242bd40ed8012)))) (q (q (q (w 0x3ce004857281e3 0xc1207ac0090ed5 0x240ae40fb8012 0x3fe00483d881fb) (w 0x58a082c0090615 0x2450541078012 0x40600481008213 0x5ea00ac0090029)) (q (w 0x2420e410b8012 0x2e004800a8223 0x25a089c00904e9 0x2401640978012) (w 0x40e0048102805b 0x3fa004c0090051 0xf1402840298c7e 0x10a07fc10902d6))) (q (q (w 0x5b2021c22b0c76 0x2d409a825f00f2 0x344c0bc4079839e 0x4267d98938816b) (w 0x246a05ac5630169 0x258a06ec82901ba 0x6449541158bf6 0xec04489448033)) (q (w 0x614074403b905e 0x3a6323825b0bb6 0x3b205acb4d0169 0x62412a83230442) (w 0x97a05ec0c5017a 0x88203dc07b0102 0x18840718081814e 0x20e2053ce45094e))))) (q (q (q (q (w 0x16447040c5846e 0x1ee03d813281c7 0x5aa076c6210151 0x9dc11041178202) (w 0x13a036c10300da 0x1b40d7404f8e6a 0x3b4059406d80e6 0x188403640b38142)) (q (w 0x204033406d8152 0x206020890e80cf 0x8fa054c1e10105 0x640ab80a90062) (w 0x26c3b780b88153 0x260c0138d648137 0x1ba013c5bf17fe 0x162c6b28333041a))) (q (q (w 0x2e1a037c5bf0f3a 0x1fea02dc05d00b6 0x1f4042825f0026 0x4e03988f302d6) (w 0x2fc6d580bd00bd 0x19a02ec4950136 0x2e1a02fc11314e2 0x3cc078831505fe)) (q (w 0xbe050802e80cf 0xba03ec34f05c9 0x142017c5d90bb6 0x20aa028c1171b46) (w 0x28205cc0190052 0x142c03689871b72 0xdec24b40a18a7a 0x18fc35e8664817b)))) (q (q (q (w 0x1b8c66440bf8006 0x7c02283b70eae 0x33847328c231806 0x1f5c51787e30e26) (w 0xd2022c0a51106 0x20b4075814d03e2 0x23140bc40ed800a 0x34bc13883911016)) (q (w 0x3b415185bf016e 0x7a4041804500aa 0x1f643ef87290f86 0x29444186270fc6) (w 0x35bc068804d105a 0x1c09a4045800a 0x2044009808500ab 0x20cc43a85a510aa))) (q (q (w 0x11bc0a8804e8107 0xcdc0878a411e1e 0x16fc65b87750682 0x20f443982a30026) (w 0x49a027c9771036 0x4d42a5808f012e 0x35b2009c0130ede 0x2c8c087834102a2)) (q (w 0x214c52e858b0eea 0x317c1c480130ff2 0x2f6c080815509d6 0x1e443ec89770062) (w 0x19743ef87c30fc2 0x1554067408f839a 0xc4440c8cb700e6 0x20c027808f1062)))))) (q (q (q (q (q (w 0x7c43ec80051ade 0x7343f187290e66 0x3ac0568bdb03ee 0x1f7c3e18c050062) (w 0x194c01d80010cba 0x2be41758cc8809f 0x1b8c3dc8d511816 0x3c3c23780770e6a)) (q (w 0x278465b87751482 0x4056804f1226 0x2f6c07580051ade 0x1f644bb879d0062) (w 0x19743ef87c3180a 0x13e329803b008a 0x9c46e88c514c1 0xe44237880102f2))) (q (q (w 0x4046978a411182 0x208c5558845196e 0x301402788db11a6 0x1e744bb8a2f0f86) (w 0x1f643eb87df03e2 0xc432e80eb17b6 0x9e329803b008a 0x192404d805d00ad)) (q (w 0x41407c866a808b 0x114027c8291236 0x15452e40458c92 0x205202ac101010a) (w 0x7a443d805503ee 0x11d4381405d8b4a 0x176427580130d5a 0xe440bc8efd02aa)))) (q (q (q (w 0x18ac36081011182 0x21ec323894f0b7e 0x3ac02e81e9087a 0x1f2009c3750272) (w 0x1cb410882171a8a 0x37c0378789054a 0x21dc439862b0b7e 0x21d202ec22b03d2)) (q (w 0x13ac03c805d03d2 0x41435c80a701d6 0x4c001863f01ea 0x2441ba80c30202) (w 0x18c00e86668027 0x2edc0838015077e 0x230452981790a96 0x3c02b801580e6))) (q (q (w 0x8ac2df87ab0ba2 0x7a440d88310ad6 0x3ac06d8056801f 0x20e40018833001e) (w 0x3e1ba80910026 0x22c0578d3904bd 0x3ac27580df0c42 0xc41280a711ba)) (q (w 0x208c470809d0202 0x114000800f11b6 0x246c31f804e801f 0x27a007c027001e) (w 0x40fa808900d6 0x19743ef87c3180a 0x2c0074013937a 0x40407d805e801f))))) (q (q (q (q (w 0x1e4436401d811a 0x2484415809503d2 0x3e0078019121a 0x24c218860d0695) (w 0x1424692807b0ce6 0x2dc2c540278d76 0xfc052810100ce 0x8c1a48008808b)) (q (w 0x3f45d8804309d6 0x1c1fe81910752 0x33840108061003e 0x15f42d2822b1cca) (w 0x25dc3f187130ca6 0x30143eb8a2f0fb2 0x18cc6c587df0f86 0x1e079831501e2))) (q (q (w 0x1c46d8bc30b15 0x9c5ed810100ce 0x1f64329857d0b4a 0x12a003c6331b16) (w 0x2ffc2f6839508ca 0x1c41888230b7e 0x1f7c3ce87c3008a 0x9c0758d8b0fb2)) (q (w 0x194c2be85a50c66 0x3241ca8b78800f 0x1f642c589e1178a 0x3644fc810101d6) (w 0x3c00289131052 0xb7401640098c66 0x240138007003a 0x14329857d0b4a)))) (q (q (q (w 0x40401f4007801e 0x2635d80311496 0x7bc4398bb7101d 0x214c01083bd0bb2) (w 0x2ea00fc8db1292 0x35c2af822509d6 0x2f0c1a0833702a2 0x7c15185bf0eea)) (q (w 0xc540bc84410a72 0x1ccc07980f100ce 0x1f644bb87e30e52 0x54200fc7df0f86) (w 0xd0c0ec83810422 0x206c03280239032 0x1dd401089431e1e 0x7c41888230b7e))) (q (q (w 0x25dc02287c3180a 0x1f8c3ec87df0e8e 0x2f6c0758d6f1b16 0x3c002800b0012) (w 0x2844354009800e 0xd045e288d30036 0x362c3ec858b0016 0x189c080863501d6)) (q (w 0x20a406880d9122a 0x1c0048913122e 0x1e00782cb000a 0x40403f8d7b0189) (w 0x3ac35d8a3d1496 0x21ec02a813e8013 0x1694470834303b6 0xa4033801d10b6))))))))) (q (q (q (q (q (q (w 0x6e2be867d01de 0x2400d80cd1071 0x1c06e80ef0186 0x231443d4009801e) (w 0x5e40f781dd102a 0x3c4033885b12ae 0x20ca00dc0f30052 0x2400d88390006)) (q (w 0x2e4007800701ba 0x2c0094007801e 0x1a007c0070013 0x1c402b401b83ea) (w 0x3c0ab801b128a 0x7cc406401d800e 0x214443885d1002a 0x7ac31d81e10f56))) (q (q (w 0xc49f856b0456 0x24f44a288d90b7e 0x7400780070036 0x3e003819b0016) (w 0x2a403281eb0069 0x1aec063401581de 0x5600a854f022a 0x5600a821f010d)) (q (w 0x246c1ea80310101 0x5405f891d11a6 0x5600780070016 0x6e2a781e100a5) (w 0x6c03581e101cd 0x1f7c3e181eb180a 0x6e000854f1b16 0x6c3cd807307e1)))) (q (q (q (w 0x5400381571bbe 0x3c066800f01de 0x2c469401b8016 0x2fc48d80d100d6) (w 0x5400d891711ca 0x3e003800f0a9e 0x5600780c1000d 0x78442680b510d9)) (q (w 0x1af404c831503d6 0x3c00c890d002a 0x2944a74007800e 0x36002800c801f) (w 0x3441c810d1271 0x145c069400d81d6 0x3401880c5087a 0x3ac00383d70076))) (q (q (w 0x1c1eb80eb0332 0x4e0098f56801b 0x7d44978dd3128d 0x271c0fa893e802b) (w 0xc2d38015137a 0x1c1eb800d0026 0x36ac43d400d8016 0x197441c893903d2)) (q (w 0x3c65b87c11456 0xc32009c03b08e2 0xe041fa86830712 0x11c2e28049002e) (w 0xfe465b85ed11b6 0x1e443e1803d180a 0x1d1c39989770ec2 0x1f643eb87e10fbe))))) (q (q (q (q (w 0x11c432e86250fc6 0x1ddc05d4015800e 0xdfc0368c0909d6 0x331200bc3330682) (w 0x5c36e88f706c2 0x191c0fb8815005e 0x250c5d98f3912ae 0x1ccc4bb8a2f05de)) (q (w 0x1f243df87bd0f82 0x16fc3158cb710f6 0x238442d81010072 0x5441c895b129e) (w 0x4c2578ddf03e2 0x19f436082cb07ae 0x1c01d8471001a 0x29044f640138016))) (q (q (w 0x25dc2e985d51286 0x1efc0ef87ab0422 0x15ac115863b072e 0x20cc2df862b196e) (w 0xb2c41888351046 0x32c540401588e2 0x18ac2388397041a 0x20bc41980150b7e)) (q (w 0x169c31f80a31062 0x1c1eb80130006 0x247ab4013801a 0xdc42840098026) (w 0x24fc4e381eb125e 0x55c1eb81f511b2 0x169c07286530006 0x3400980090006)))) (q (q (q (w 0x20aa004c00707ae 0x248431f81f50146 0x2400c80030b4e 0x38a001c00707ae) (w 0x3ac1ea80098082 0x4e285806c801b 0x1f642c58333016e 0x146b786570202)) (q (w 0x216a00ac62b007e 0x24e406a8dab0316 0xf5c00780151072 0x1c0018019001a) (w 0x25242328e68802b 0x2de4050855f072a 0x14f408083d70a16 0x1a2c2348c3e802f))) (q (q (w 0xcc2758049149a 0x14407b810f0abe 0x7bc1c0880f06ce 0x14f400b88530686) (w 0x1d1c4bb87610f86 0x1f643f087df10e6 0x229c01280ab0fc6 0x253c08080f30c4a)) (q (w 0xf5c4a588db1062 0xc00c800d0002 0x542578ddf000e 0xac11287c4802f) (w 0x162c1a0815101ae 0x250c3ed854f0202 0x1dd460287d912ee 0x1f7c3e18f0f0bda)))))) (q (q (q (q (w 0x1f5c5178bb30b7e 0x2ca00dc62b114e 0x14f42858011017a 0x206c41980230023) (w 0x2ecc00d83110fee 0x1f6c00083d70162 0x1f8c3a384af1bbe 0x25dc4a187d7145e)) (q (w 0x17442df8f0f0fb2 0x229c3ef87c30eea 0x2f0a00dc00d0c56 0x208c15183330026) (w 0x1f8c3ec87290036 0x18ac33e83d7114e 0x43c02d4013801a 0x20543b98ef701fe))) (q (q (w 0xe541998b6b135e 0x16fc2858b7900da 0x6e1eb80ab01e6 0x191c074811d0d6d) (w 0x255c2e882650a7a 0xd841b1815110f6 0x7745d987751e1e 0x1d043d487bf0702)) (q (w 0x7bc1a188150b16 0x404055801b10b6 0x16fc009883911c2 0x542578ddf002e) (w 0xc00383d7001a 0x104034400d8032 0x24e2009c00500b2 0x4e009896307aa)))) (q (q (q (w 0x46039802f0021 0x7ac40b887d10ba 0x2417981f303c2 0xc441eb8013095e) (w 0x35c3ba400982ae 0x1d843e189430796 0x844115822512ee 0x302c3ec87e10fbe)) (q (w 0x146b7804d15d6 0x18ac2df80750cba 0x24e406a83f0800b 0x16004800f000a) (w 0x4440708f010215 0x142c29e85d11002 0x21943ba8bd100e6 0x301403588db108a))) (q (q (w 0x8343e181eb03c2 0x19743128aeb0fbe 0x603a80010a9e 0x21ec42d80111029) (w 0x7844ab81eb03e6 0x377c00088e10212 0xc440048005095e 0x1c1eb800d02ae)) (w 0x600580190006 0xc00383d7017d 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h16 h20 h28 h32 h42 h44 h52 h56 h63 h64 h96 h108 h114 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3902,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨Z180,Z3984,Z180,Z180⟩,Z1129,Z2052,Z3168⟩,⟨⟨Z501,Z4093,Z501,Z501⟩,Z1392,Z2361,Z3488⟩,⟨Z654,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R Z2615 u52 52),Z3747⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z932 u84 84) u114 114),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨Z334,(R Z4002 u114 114),Z334,Z334⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2148,(R u127 Z3241 127)⟩,⟨⟨Z525,(R Z4115 u42 42),Z525,Z525⟩,(R u85 Z1478 85),Z2383,Z3563⟩,⟨Z714,Z1751,Z2646,Z3780⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z992 20),Z1958,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z414 1),Z4041,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1305,Z2214,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z550,Z4135,Z550,Z550⟩,(R u32 Z1515 32),Z2421,Z3615⟩,⟨Z764,Z1799,(R u56 Z2765 56),Z3828⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u85 Z1073 85),(R u101 Z2000 101),Z3087⟩,⟨⟨Z471,Z4062,Z471,Z471⟩,Z1358,(R u101 Z2316 101),Z3351⟩,⟨⟨Z593,Z4159,Z593,Z593⟩,Z1553,(R (R Z2484 u80 80) u108 108),Z3658⟩,⟨(R u32 (R u16 Z783 16) 32),(R (R Z1839 u44 44) u52 52),(R Z2855 u120 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3907 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨(R Z192 u84 84),Z3990,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u85 Z1156 85),(R Z2062 u120 120),(R Z3181 u64 64)⟩,⟨⟨Z505,Z4099,Z505,Z505⟩,Z1430,Z2367,Z3508⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1677 1) 37),Z2623,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z944 20),(R u37 Z1911 37),(R u57 Z2950 57)⟩,⟨⟨Z346,Z4007,Z346,Z346⟩,(R u57 Z1242 57),(R (R Z2167 u108 108) u122 122),(R u127 Z3253 127)⟩,⟨⟨Z531,(R Z4119 u42 42),Z531,Z531⟩,(R u85 Z1487 85),Z2400,Z3570⟩,⟨(R Z719 u80 80),Z1765,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R u37 Z1969 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1312 u28 28),(R Z2220 u108 108),Z3321⟩,⟨⟨Z556,(R Z4141 u114 114),Z556,Z556⟩,Z1520,(R u127 Z2427 127),Z3620⟩,⟨Z768,Z1809,Z2770,Z3832⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3968,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u21 Z1083 21),(R u56 Z2017 56),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z484 u42 42),(R Z4081 u42 42),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1365 u28 28),Z2325,Z3417⟩,⟨(R Z612 u80 80),(R u32 Z1559 32),Z2488,Z3665⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R Z1844 u44 44) u52 52),(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z896 20),(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨Z286,Z3994,Z286,Z286⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z3200⟩,⟨⟨Z515,Z4105,Z515,Z515⟩,(R (R Z1445 u84 84) u96 96),Z2371,Z3514⟩,⟨Z678,(R u101 (R u65 Z1703 65) 101),Z2630,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3932 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,(R u101 Z1934 101),Z2999⟩,⟨⟨Z395,Z4013,Z395,Z395⟩,(R u121 Z1265 121),Z2185,(R u127 Z3260 127)⟩,⟨⟨Z541,(R Z4125 u114 114),Z541,Z541⟩,Z1496,Z2412,Z3578⟩,⟨Z724,Z1775,(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1326,(R u37 Z2278 37),Z3327⟩,⟨⟨Z560,(R Z4146 u114 114),Z560,Z560⟩,Z1536,(R u16 Z2439 16),Z3641⟩,⟨(R Z772 u80 80),Z1813,Z2806,Z3839⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3972,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1105 85),(R u56 Z2028 56),(R u57 Z3112 57)⟩,⟨⟨Z491,Z4085,Z491,Z491⟩,Z1372,Z2343,Z3433⟩,⟨(R (R Z616 u80 80) u108 108),(R u127 Z1592 127),Z2548,Z3716⟩,⟨(R u32 (R u16 Z793 16) 32),Z1854,(R u57 Z2915 57),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z901,(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R Z3209 u122 122)⟩,⟨⟨Z520,Z4109,Z520,Z520⟩,(R u21 Z1458 21),Z2375,Z3521⟩,⟨Z703,Z1728,Z2642,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3937,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨⟨(R Z404 u80 80),Z4037,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1277 121),(R Z2194 u44 44),(R u127 Z3291 127)⟩,⟨⟨Z545,Z4130,Z545,Z545⟩,Z1507,(R u127 Z2416 127),Z3602⟩,⟨Z740,Z1788,(R u101 (R u85 Z2745 85) 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3335⟩,⟨⟨(R u16 Z566 16),Z4152,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1546,Z2463,Z3652⟩,⟨Z776,Z1819,(R u127 Z2849 127),Z3859⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,(R u85 Z1109 85),Z2044,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,Z1388,(R Z2354 u42 42),Z3447⟩,⟨Z647,(R u127 Z1598 127),(R Z2565 u52 52),Z3724⟩,⟨(R u16 Z799 16),Z1867,(R u57 Z2919 57),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3904,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1876 37),(R u57 Z2924 57)⟩,⟨⟨Z182,Z3985,Z182,Z182⟩,(R u21 Z1140 21),Z2055,Z3178⟩,⟨⟨Z502,Z4094,Z502,Z502⟩,Z1393,Z2362,Z3491⟩,⟨Z657,Z1659,(R Z2616 u52 52),Z3749⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z335,Z4003,Z335,Z335⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2161,(R u127 Z3242 127)⟩,⟨⟨Z528,(R (R Z4116 u42 42) u114 114),Z528,Z528⟩,(R u85 Z1481 85),Z2387,Z3564⟩,⟨Z715,Z1753,Z2681,Z3782⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R u37 Z1959 37),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z415 1),(R Z4042 u114 114),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1309 u28 28),(R Z2217 u108 108),Z3317⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,(R u32 Z1516 32),(R u127 Z2424 127),Z3616⟩,⟨Z765,Z1800,(R u56 Z2766 56),Z3829⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3964,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,Z3096⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,(R Z1362 u28 28),(R u101 Z2317 101),Z3359⟩,⟨⟨Z594,Z4165,Z594,Z594⟩,(R u32 Z1554 32),(R Z2485 u80 80),Z3660⟩,⟨(R u16 Z784 16),(R Z1841 u52 52),(R u56 Z2862 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨(R Z193 u84 84),Z3991,(R Z193 u84 84),(R Z193 u84 84)⟩,(R u85 Z1157 85),(R Z2063 u120 120),(R Z3182 u64 64)⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,Z1436,Z2368,Z3509⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1678 1) 37),Z2625,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3929 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z945 20),(R u37 Z1913 37),(R u57 Z2951 57)⟩,⟨⟨(R Z349 u69 69),Z4008,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R Z2168 u122 122),(R u127 Z3257 127)⟩,⟨⟨Z532,(R Z4121 u42 42),Z532,Z532⟩,(R u85 Z1488 85),(R Z2406 u63 63),Z3572⟩,⟨(R Z720 u80 80),Z1770,Z2700,Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R u37 Z1970 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1314 u28 28),(R Z2221 u108 108),Z3322⟩,⟨⟨Z557,(R Z4142 u114 114),Z557,Z557⟩,Z1525,(R u127 Z2428 127),Z3632⟩,⟨Z769,Z1810,Z2778,Z3833⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3969,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1085 21),(R u56 Z2019 56),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z486,(R Z4082 u42 42),Z486,Z486⟩,(R Z1366 u28 28),Z2329,Z3418⟩,⟨(R (R Z613 u80 80) u108 108),(R u32 Z1561 32),(R u57 Z2490 57),Z3666⟩,⟨(R u32 (R u16 Z789 16) 32),Z1847,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z897 20),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨Z287,(R Z3995 u42 42),Z287,Z287⟩,(R u85 Z1167 85),(R u57 Z2083 57),(R Z3205 u122 122)⟩,⟨⟨Z516,(R Z4106 u114 114),Z516,Z516⟩,(R (R Z1446 u84 84) u96 96),Z2372,Z3515⟩,⟨(R u16 Z684 16),(R u101 (R u65 Z1704 65) 101),Z2636,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,Z962,(R u101 Z1936 101),(R u57 Z3001 57)⟩,⟨⟨(R Z400 u80 80),Z4014,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1268 121),(R Z2191 u44 44),(R u127 Z3261 127)⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,Z1500,Z2413,Z3579⟩,⟨(R u16 Z730 16),Z1782,(R u37 (R u21 Z2720 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3953 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R u101 Z1987 101),Z3052⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1336 u122 122),(R u37 Z2281 37),Z3328⟩,⟨⟨Z562,Z4148,Z562,Z562⟩,Z1543,(R u16 Z2444 16),Z3642⟩,⟨(R Z773 u80 80),Z1814,(R u56 Z2812 56),Z3840⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3973 u114 114),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1106 85),(R u56 Z2030 56),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z492,Z4086,Z492,Z492⟩,Z1373,Z2345,Z3436⟩,⟨(R (R Z617 u80 80) u108 108),(R u127 Z1595 127),Z2560,Z3718⟩,⟨(R u32 (R u16 Z794 16) 32),Z1856,(R u57 Z2916 57),Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,Z908,(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨⟨Z521,Z4111,Z521,Z521⟩,(R u21 Z1462 21),Z2376,Z3522⟩,⟨Z705,(R Z1734 u42 42),Z2643,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨⟨(R Z405 u80 80),Z4038,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1282,(R Z2195 u44 44),(R u127 Z3293 127)⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,(R u32 Z1511 32),Z2417,Z3610⟩,⟨Z761,Z1796,(R u101 (R u85 Z2746 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R (R (R Z3076 u28 28) u44 44) u52 52)⟩,⟨⟨Z459,(R Z4057 u114 114),Z459,Z459⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3337⟩,⟨⟨(R u16 Z570 16),Z4156,(R u16 Z570 16),(R u16 Z570 16)⟩,(R Z1547 u96 96),Z2475,Z3653⟩,⟨(R u16 Z778 16),Z1822,(R u127 Z2850 127),Z3860⟩⟩,⟨⟨⟨Z174,Z3978,Z174,Z174⟩,(R u85 Z1110 85),Z2046,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z498,Z4090,Z498,Z498⟩,Z1389,Z2356,Z3469⟩,⟨Z648,(R u127 Z1599 127),(R Z2567 u52 52),Z3742⟩,⟨Z830,(R Z1868 u108 108),(R u57 Z2920 57),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z185,Z3986,Z185,Z185⟩,(R u21 Z1142 21),(R Z2058 u120 120),(R Z3179 u64 64)⟩,⟨⟨Z503,Z4097,Z503,Z503⟩,Z1423,Z2365,Z3501⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z2618 u52 52),Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z941 20),(R u37 Z1908 37),(R u57 Z2947 57)⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,Z1235,(R (R Z2164 u108 108) u122 122),(R u127 Z3245 127)⟩,⟨⟨Z529,(R Z4117 u42 42),Z529,Z529⟩,(R u85 Z1482 85),Z2389,Z3566⟩,⟨Z717,Z1756,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3783⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R u20 Z1012 20) u24 24) u52 52),(R u37 Z1960 37),(R u121 Z3029 121)⟩,⟨⟨(R u1 Z420 1),Z4043,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1310 u28 28),(R Z2218 u108 108),Z3318⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,Z1518,(R u127 Z2425 127),Z3617⟩,⟨Z766,Z1801,(R u56 Z2767 56),Z3830⟩⟩,⟨⟨⟨Z150,Z3965,Z150,Z150⟩,Z1076,Z2011,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z476,Z4079,Z476,Z476⟩,(R Z1363 u28 28),(R u101 Z2320 101),Z3401⟩,⟨Z599,(R u32 Z1556 32),(R (R Z2486 u80 80) u108 108),Z3661⟩,⟨(R u32 (R u16 Z785 16) 32),(R (R Z1842 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u101 Z1890 101),(R u57 Z2929 57)⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,(R u85 Z1158 85),Z2064,(R Z3184 u64 64)⟩,⟨⟨Z509,(R Z4103 u42 42),Z509,Z509⟩,(R (R Z1441 u84 84) u96 96),Z2369,Z3510⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),Z2626,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z946 20),(R u101 Z1932 101),(R u57 Z2953 57)⟩,⟨⟨Z386,Z4011,Z386,Z386⟩,(R u57 Z1248 57),(R (R Z2169 u108 108) u122 122),(R u127 Z3258 127)⟩,⟨⟨Z533,(R Z4122 u42 42),Z533,Z533⟩,(R u85 Z1490 85),Z2409,Z3574⟩,⟨(R Z721 u80 80),Z1773,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3950 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1050 21),(R u37 Z1972 37),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1315,Z2222,Z3323⟩,⟨⟨Z558,(R Z4143 u114 114),Z558,Z558⟩,Z1532,Z2430,Z3635⟩,⟨Z770,Z1811,Z2799,Z3835⟩⟩,⟨⟨⟨Z156,(R Z3970 u42 42),Z156,Z156⟩,(R u85 Z1103 85),(R u56 Z2023 56),Z3105⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,Z1368,Z2332,Z3424⟩,⟨(R (R Z614 u80 80) u108 108),(R Z1579 u63 63),Z2511,Z3668⟩,⟨(R u16 Z790 16),Z1848,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z898 20),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨Z288,(R Z3996 u42 42),Z288,Z288⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R Z3206 u122 122)⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,(R u21 Z1449 21),Z2373,Z3517⟩,⟨(R u16 Z687 16),Z1712,Z2639,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,Z979,(R u101 Z1937 101),(R u57 Z3002 57)⟩,⟨⟨(R Z401 u80 80),Z4034,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1271 121),(R Z2192 u44 44),(R u127 Z3262 127)⟩,⟨⟨Z543,Z4127,Z543,Z543⟩,(R u32 Z1501 32),(R u127 Z2414 127),Z3591⟩,⟨(R u16 Z731 16),Z1785,(R u101 (R u85 Z2736 85) 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4054 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1337 u122 122),(R u37 Z2284 37),Z3331⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,Z1544,(R u16 Z2450 16),Z3649⟩,⟨(R Z774 u80 80),Z1817,(R u56 Z2813 56),Z3854⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3974,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1107 85),(R u56 Z2031 56),(R u121 Z3137 121)⟩,⟨⟨Z495,(R Z4087 u114 114),Z495,Z495⟩,Z1375,Z2349,Z3437⟩,⟨(R Z642 u5 5),Z1596,(R Z2562 u52 52),Z3721⟩,⟨(R u32 (R u16 Z796 16) 32),(R Z1865 u108 108),(R u57 Z2917 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,(R u121 Z2106 121),(R u127 Z3239 127)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1470,Z2379,Z3524⟩,⟨Z706,(R Z1737 u42 42),Z2644,Z3776⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,(R Z983 u84 84),(R u101 Z1941 101),(R u57 Z3015 57)⟩,⟨⟨Z406,(R Z4039 u42 42),Z406,Z406⟩,Z1288,Z2196,(R u127 Z3296 127)⟩,⟨⟨Z547,(R Z4133 u114 114),Z547,Z547⟩,(R u32 Z1512 32),(R u127 Z2418 127),Z3613⟩,⟨Z762,Z1797,Z2753,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨Z462,Z4058,Z462,Z462⟩,Z1341,(R u101 Z2311 101),Z3339⟩,⟨⟨(R u16 Z576 16),Z4157,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1548 u96 96),(R Z2482 u108 108),Z3654⟩,⟨(R u32 (R u16 Z780 16) 32),Z1825,Z2851,Z3861⟩⟩,⟨⟨⟨Z176,Z3979,Z176,Z176⟩,(R u85 Z1111 85),Z2048,Z3158⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,Z1390,Z2358,Z3471⟩,⟨Z650,(R Z1600 u96 96),Z2594,Z3745⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1869 u108 108),(R u57 Z2921 57),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨⟨(R Z190 u84 84),Z3989,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u21 Z1144 21),(R Z2060 u120 120),(R Z3180 u64 64)⟩,⟨⟨Z504,Z4098,Z504,Z504⟩,Z1424,Z2366,Z3506⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z2619 u52 52),Z3755⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z943 20),(R u37 Z1910 37),(R u57 Z2948 57)⟩,⟨⟨Z344,Z4006,Z344,Z344⟩,(R u57 Z1239 57),(R (R Z2166 u108 108) u122 122),(R u127 Z3247 127)⟩,⟨⟨Z530,(R Z4118 u42 42),Z530,Z530⟩,(R u85 Z1484 85),Z2395,Z3568⟩,⟨(R Z718 u80 80),(R Z1761 u114 114),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1961 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z429,Z4044,Z429,Z429⟩,(R Z1311 u28 28),(R Z2219 u108 108),Z3319⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,Z1519,Z2426,Z3619⟩,⟨Z767,Z1808,(R u56 Z2768 56),Z3831⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3967,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1081 21),Z2016,(R Z3100 u122 122)⟩,⟨⟨(R Z481 u42 42),Z4080,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1364 u28 28),(R u101 Z2322 101),Z3412⟩,⟨Z605,(R u32 Z1558 32),(R (R Z2487 u80 80) u108 108),Z3663⟩,⟨(R u16 Z786 16),(R (R Z1843 u44 44) u52 52),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3910 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z894 20),(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨Z285,Z3993,Z285,Z285⟩,(R u85 Z1159 85),(R u57 Z2076 57),Z3194⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1442 u84 84) u96 96),Z2370,Z3512⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),Z2627,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u101 Z1933 101),(R u57 Z2955 57)⟩,⟨⟨Z392,Z4012,Z392,Z392⟩,(R u57 Z1251 57),Z2170,(R u127 Z3259 127)⟩,⟨⟨Z539,Z4124,Z539,Z539⟩,(R u85 Z1493 85),(R u127 Z2411 127),Z3577⟩,⟨(R Z723 u80 80),Z1774,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1325,Z2276,Z3325⟩,⟨⟨Z559,(R Z4145 u114 114),Z559,Z559⟩,Z1533,Z2435,Z3639⟩,⟨(R Z771 u80 80),Z1812,(R (R Z2802 u114 114) u120 120),Z3837⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3971,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u85 Z1104 85),(R u56 Z2025 56),(R u57 Z3111 57)⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,Z1369,Z2339,Z3432⟩,⟨(R Z615 u108 108),Z1591,(R Z2537 u114 114),Z3670⟩,⟨(R u32 (R u16 Z791 16) 32),Z1851,(R u57 Z2914 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z899 20),(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨Z290,Z3997,Z290,Z290⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R Z3207 u122 122)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R u21 Z1452 21),Z2374,Z3519⟩,⟨Z702,Z1724,Z2641,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1938 101),(R u57 Z3003 57)⟩,⟨⟨(R Z403 u80 80),Z4036,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1274 121),(R Z2193 u44 44),(R u127 Z3263 127)⟩,⟨⟨Z544,Z4128,Z544,Z544⟩,(R u32 Z1504 32),Z2415,Z3598⟩,⟨(R u16 Z734 16),Z1787,(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1338 u122 122),(R u37 Z2291 37),Z3333⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,Z1545,(R (R Z2456 u44 44) u64 64),Z3651⟩,⟨(R Z775 u80 80),Z1818,(R Z2832 u63 63),Z3858⟩⟩,⟨⟨⟨Z163,Z3975,Z163,Z163⟩,(R u85 Z1108 85),Z2042,(R u121 Z3138 121)⟩,⟨⟨Z496,(R Z4088 u114 114),Z496,Z496⟩,Z1384,(R Z2351 u42 42),Z3439⟩,⟨Z645,(R u127 Z1597 127),(R Z2563 u52 52),Z3722⟩,⟨(R u32 (R u16 Z797 16) 32),(R Z1866 u108 108),(R u57 Z2918 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z931 u84 84) u114 114),Z1905,(R u121 Z2943 121)⟩,⟨⟨Z331,(R Z4001 u114 114),Z331,Z331⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u121 Z2109 121),(R u127 Z3240 127)⟩,⟨⟨Z524,(R Z4114 u42 42),Z524,Z524⟩,(R u85 Z1475 85),Z2382,Z3525⟩,⟨Z707,Z1749,Z2645,Z3778⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,(R Z985 u84 84),Z1957,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1296,Z2209,Z3302⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,(R u32 Z1513 32),(R u127 Z2420 127),Z3614⟩,⟨Z763,Z1798,(R u56 Z2764 56),Z3827⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨Z465,Z4060,Z465,Z465⟩,Z1353,(R u101 Z2313 101),Z3341⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4158,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1550 u96 96),(R (R Z2483 u80 80) u108 108),Z3656⟩,⟨(R u16 Z781 16),Z1831,(R u127 Z2852 127),Z3862⟩⟩,⟨⟨⟨Z178,Z3983,Z178,Z178⟩,(R u85 Z1112 85),Z2050,Z3167⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,Z1391,Z2359,Z3473⟩,⟨Z651,(R u32 (R u16 Z1609 16) 32),Z2612,Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1870 u108 108),(R u57 Z2922 57),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
